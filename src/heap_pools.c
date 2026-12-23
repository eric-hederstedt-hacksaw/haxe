#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <caml/address_class.h>

#if defined(__GLIBC__) && defined(__GNUC__)
#include <malloc.h>

/* Large OCaml blocks use malloc instead of the pools below. Grow the
 * heap in larger steps so Linux can back it with transparent huge pages. */
static void __attribute__((constructor)) configure_heap_growth(void) {
	if (!getenv("GLIBC_TUNABLES") && !getenv("MALLOC_TOP_PAD_"))
		mallopt(M_TOP_PAD, 32 * 1024 * 1024);
}
#endif

extern void *__real_caml_plat_mem_map(size_t size, int reserve_only);

/*
 * OCaml 5.3.0 maps one 32 KiB major heap pool at a time. Batch these
 * mappings so Linux can use transparent huge pages. Each pool remains
 * page-aligned and can be unmapped independently during compaction.
 * pool_acquire holds the runtime's freelist lock across this call.
 */
void *__wrap_caml_plat_mem_map(size_t size, int reserve_only) {
	static unsigned char *next;
	static size_t left;
	const size_t chunk = 2 * 1024 * 1024;
	if (reserve_only || size != 32 * 1024)
		return __real_caml_plat_mem_map(size, reserve_only);

	if (!left) {
		next = __real_caml_plat_mem_map(chunk, 0);
		if (!next)
			return __real_caml_plat_mem_map(size, 0);
		left = chunk;
	}
	unsigned char *pool = next;
	next += size;
	left -= size;
	return pool;
}

extern void __real_caml_modify(volatile value *fp, value v);

#ifndef __has_feature
#define __has_feature(x) 0
#endif

/* Most updates are to young objects. OCaml 5.3.0's write_barrier is a
 * no-op there, so avoid loading the previous value and saving registers.
 * Keep the ordering of caml_modify (runtime/memory.c, Note [MM]). */
void __wrap_caml_modify(volatile value *fp, value v) {
#if !defined(DEBUG) && !defined(WITH_THREAD_SANITIZER) && !defined(__SANITIZE_THREAD__) && !__has_feature(thread_sanitizer)
	if (Is_young((value)fp)) {
		atomic_thread_fence(memory_order_acquire);
		atomic_store_explicit(Op_atomic_val((value)fp), v, memory_order_release);
		return;
	}
#endif
	__real_caml_modify(fp, v);
}

extern value __real_caml_compare(value a, value b);
extern value __real_caml_hash(value count, value limit, value seed, value v);
extern value __real_caml_string_compare(value a, value b);
extern value __real_caml_string_equal(value a, value b);
extern value caml_string_compare(value a, value b);
extern value caml_string_hash(value seed, value s);

/* Most polymorphic comparisons are on integers and strings. Avoid setting
 * up the traversal stack for these. Physical equality is conclusive only
 * for the total order (caml_compare), not for structural equality. */
value __wrap_caml_compare(value a, value b) {
	if (a == b)
		return Val_int(0);
	if (Is_long(a) && Is_long(b))
		return Val_int(a < b ? -1 : 1);
	if (Is_block(a) && Is_block(b) && Tag_val(a) == String_tag && Tag_val(b) == String_tag)
		return caml_string_compare(a, b);
	return __real_caml_compare(a, b);
}

/* The hash queue always starts with the root, even for a zero limit.
 * A positive count lets us hash a string root without building the queue. */
value __wrap_caml_hash(value count, value limit, value seed, value v) {
	if (Long_val(count) > 0 && Is_block(v) && Tag_val(v) == String_tag)
		return caml_string_hash(seed, v);
	return __real_caml_hash(count, limit, seed, v);
}

/* Most names differ in the first four bytes. Even an empty OCaml string
 * occupies a full word and has a terminating NUL. A zero in both prefixes
 * before the first difference could be a terminator or an embedded NUL,
 * so let the runtime compare lengths in that case. */
value __wrap_caml_string_compare(value a, value b) {
	if (a == b)
		return Val_int(0);
	uint32_t x, y;
	memcpy(&x, String_val(a), sizeof(x));
	memcpy(&y, String_val(b), sizeof(y));
	uint32_t either = x | y;
	if (x != y && (either & 0xff) && (either & 0xff00) && (either & 0xff0000))
		return Val_int(__builtin_bswap32(x) < __builtin_bswap32(y) ? -1 : 1);
	return __real_caml_string_compare(a, b);
}

/* Unlike ordering, caml_string_equal compares entire words, including
 * padding. Most mismatches can be settled before reading either header. */
value __wrap_caml_string_equal(value a, value b) {
	if (a == b)
		return Val_true;
	if (Field(a, 0) != Field(b, 0))
		return Val_false;
	return __real_caml_string_equal(a, b);
}
