#define CAML_INTERNALS
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <caml/address_class.h>
#include <caml/gc.h>
#include <caml/shared_heap.h>
#include <caml/sizeclasses.h>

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

#if !defined(DEBUG) && !defined(WITH_THREAD_SANITIZER) && !defined(__SANITIZE_THREAD__) && !__has_feature(thread_sanitizer)
#define FAST_HEAP
#endif

/* Most updates are to young objects. OCaml 5.3.0's write_barrier is a
 * no-op there, so avoid loading the previous value and saving registers.
 * Keep the ordering of caml_modify (runtime/memory.c, Note [MM]). */
void __wrap_caml_modify(volatile value *fp, value v) {
#ifdef FAST_HEAP
	if (Is_young((value)fp)) {
		atomic_thread_fence(memory_order_acquire);
		atomic_store_explicit(Op_atomic_val((value)fp), v, memory_order_release);
		return;
	}
#endif
	__real_caml_modify(fp, v);
}

/* Private layouts from OCaml 5.3.0 runtime/shared_heap.c. Only the
 * allocating domain accesses its available pools and live statistics. */
struct pool {
	struct pool *next;
	value *next_obj;
	caml_domain_state *owner;
	unsigned int sz;
};
struct caml_heap_state {
	struct pool *avail_pools[NUM_SIZECLASSES], *full_pools[NUM_SIZECLASSES];
	struct pool *unswept_avail_pools[NUM_SIZECLASSES], *unswept_full_pools[NUM_SIZECLASSES];
	struct large_alloc *swept_large, *unswept_large;
	unsigned int next_to_sweep;
	caml_domain_state *owner;
	struct heap_stats stats;
};

extern value *__real_caml_shared_try_alloc(struct caml_heap_state *, mlsize_t, tag_t, reserved_t);

/* For payloads of 1–7 words the size class is the payload size and
 * there's no fragmentation. Only pop an existing free slot. Leave the
 * last slot to the runtime, which moves the pool onto its full list. */
value *__wrap_caml_shared_try_alloc(struct caml_heap_state *heap, mlsize_t size, tag_t tag, reserved_t reserved) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	if (size < 8) {
		struct pool *pool = heap->avail_pools[size];
		if (pool) {
			value *p = pool->next_obj;
			value *next = (value *)p[1];
			if (next) {
				pool->next_obj = next;
				heap->stats.pool_live_blocks++;
				heap->stats.pool_live_words += size + 1;
				Hd_hp(p) = Make_header_with_reserved(size, tag, caml_global_heap_state.MARKED, reserved);
				return p;
			}
		}
	}
#endif
	return __real_caml_shared_try_alloc(heap, size, tag, reserved);
}

extern value __real_caml_compare(value a, value b);
extern value __real_caml_hash(value count, value limit, value seed, value v);
extern value __real_caml_string_compare(value a, value b);
extern value __real_caml_string_equal(value a, value b);
extern value caml_string_compare(value a, value b);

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

/* OCaml 5.3.0's MurmurHash3 mixing (runtime/hash.c). */
static inline uint32_t mix_word(uint32_t h, uint32_t word) {
	word *= 0xcc9e2d51U;
	word = (word << 15 | word >> 17) * 0x1b873593U;
	h ^= word;
	return (h << 13 | h >> 19) * 5 + 0xe6546b64U;
}

static value hash_string(value seed, value s) {
	mlsize_t last = Bosize_val(s) - 1;
	mlsize_t len = last - Byte_u(s, last);
	uint32_t h = Int_val(seed);
	if (len) {
		mlsize_t i = 0;
		uint32_t word;
		for (; i + 4 < len; i += 4) {
			memcpy(&word, String_val(s) + i, sizeof(word));
			h = mix_word(h, word);
		}
		/* The final 1–4 bytes fit in a word-aligned string block.
		 * Mask out any padding, even if it is nonzero. */
		memcpy(&word, String_val(s) + i, sizeof(word));
		h = mix_word(h, word & (UINT32_MAX >> (8 * (-len & 3))));
	}
	h ^= (uint32_t)len;
	h = (h ^ (h >> 16)) * 0x85ebca6bU;
	h = (h ^ (h >> 13)) * 0xc2b2ae35U;
	return Val_int((h ^ (h >> 16)) & 0x3fffffffU);
}

/* The hash queue always starts with the root, even for a zero limit.
 * A positive count lets us hash a string root without building the queue. */
value __wrap_caml_hash(value count, value limit, value seed, value v) {
	if (Long_val(count) > 0 && Is_block(v) && Tag_val(v) == String_tag)
		return hash_string(seed, v);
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
