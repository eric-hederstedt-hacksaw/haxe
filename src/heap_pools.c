#include <stddef.h>
#include <stdlib.h>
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
