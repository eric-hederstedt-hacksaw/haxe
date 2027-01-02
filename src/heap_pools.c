#define CAML_INTERNALS
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <caml/address_class.h>
#include <caml/gc.h>
#include <caml/major_gc.h>
#include <caml/memprof.h>
#include <caml/runtime_events.h>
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

/* Track new mappings, not reused pools. Eviction or a different
 * systhread merely means more work for the regular sweeper. */
#define POOL_BATCH (2 * 1024 * 1024)
struct pool_batch { uintnat start, cycle; };
static _Thread_local struct pool_batch batches[512];

static inline struct pool_batch *batch_for(uintnat address) {
	return &batches[address / POOL_BATCH % (sizeof(batches) / sizeof(batches[0]))];
}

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
	if (reserve_only || size != 32 * 1024)
		return __real_caml_plat_mem_map(size, reserve_only);

	if (!left) {
		next = __real_caml_plat_mem_map(POOL_BATCH, 0);
		if (!next)
			return __real_caml_plat_mem_map(size, 0);
		*batch_for((uintnat)next) = (struct pool_batch){ (uintnat)next, caml_major_cycles_completed };
		left = POOL_BATCH;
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

extern intnat __real_caml_sweep(struct caml_heap_state *, intnat);

/* All allocations start MARKED. At the next rotation they become
 * UNMARKED, not GARBAGE. For a full pool wholly inside a new mapping
 * the first sweep therefore only moves it back to full_pools. */
intnat __wrap_caml_sweep(struct caml_heap_state *heap, intnat work) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	if (caml_domain_alone() && !caml_runtime_events_are_active() && !atomic_load(&caml_compactions_count)) {
		while (work > 0 && heap->next_to_sweep < NUM_SIZECLASSES) {
			unsigned int sz = heap->next_to_sweep;
			struct pool *p = heap->unswept_full_pools[sz];
			/* caml_sweep visits an available pool first, if any. */
			if (!p || heap->unswept_avail_pools[sz])
				break;
			struct pool_batch *batch = batch_for((uintnat)p);
			if (batch->cycle + 1 != caml_major_cycles_completed || !batch->start ||
					(uintnat)p - batch->start > POOL_BATCH - Bsize_wsize(POOL_WSIZE))
				break;
			heap->unswept_full_pools[sz] = p->next;
			p->next = heap->full_pools[sz];
			heap->full_pools[sz] = p;
			work -= POOL_WSIZE - POOL_HEADER_WSIZE - wastage_sizeclass[sz];
		}
		if (work <= 0)
			return work;
	}
#endif
	return __real_caml_sweep(heap, work);
}

extern value *__real_caml_shared_try_alloc(struct caml_heap_state *, mlsize_t, tag_t, reserved_t);

#if defined(FAST_HEAP) && !defined(CAML_INSTR)
/* For payloads of 1–7 words the size class is the payload size and
 * there's no fragmentation. Only pop an existing free slot. Leave the
 * last slot to the runtime, which moves the pool onto its full list. */
static inline value *try_pool_slot(struct caml_heap_state *heap, mlsize_t size) {
	if (size < 8) {
		struct pool *pool = heap->avail_pools[size];
		if (pool) {
			value *p = pool->next_obj;
			value *next = (value *)p[1];
			if (next) {
				pool->next_obj = next;
				heap->stats.pool_live_blocks++;
				heap->stats.pool_live_words += size + 1;
				return p;
			}
		}
	}
	return NULL;
}
#endif

value *__wrap_caml_shared_try_alloc(struct caml_heap_state *heap, mlsize_t size, tag_t tag, reserved_t reserved) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	value *p = try_pool_slot(heap, size);
	if (p) {
		Hd_hp(p) = Make_header_with_reserved(size, tag, caml_global_heap_state.MARKED, reserved);
		return p;
	}
#endif
	return __real_caml_shared_try_alloc(heap, size, tag, reserved);
}

#if defined(FAST_HEAP) && !defined(CAML_INSTR)
/* OCaml 5.3.0 runtime/minor_gc.c. During a single-domain minor GC we
 * can fuse oldify_mopup's field scan with promotion into an available
 * slot. Keep the runtime's scan order, forwarding pointers and counters. */
struct oldify_state {
	value todo_list;
	uintnat live_bytes;
	caml_domain_state *domain;
};

/* The domain, its heap and the minor heap reservation are fixed for the
 * duration of this stop-the-world scan, including calls to oldify_one. */
struct promotion {
	caml_domain_state *domain;
	struct caml_heap_state *heap;
	uintnat base, span;
};

static inline int young_block(const struct promotion *gc, value v) {
	/* Rotate the immediate bit to the top so a single unsigned
	 * comparison rejects both integers and out-of-range pointers. */
	uintnat delta = (uintnat)v - gc->base;
	return (delta >> 1 | delta << 63) < gc->span;
}

static inline void promote_young(struct oldify_state *st, scanning_action scan, value v, volatile value *out,
		const struct promotion *gc) {
	do {
		header_t hd = atomic_load_explicit(Hp_atomic_val(v), memory_order_acquire);
		if (CAMLunlikely(!hd)) {
			*out = Field(v, 0);
			return;
		}
		mlsize_t size = Wosize_hd(hd);
		/* Match oldify_one's ordinary blocks, including closures. */
		tag_t tag = Tag_hd(hd);
		value *slot = size > 0 && size < 8 && tag < Infix_tag && tag != Cont_tag
			? try_pool_slot(gc->heap, size) : NULL;
		if (CAMLunlikely(!slot)) {
			/* Special tags, pool transitions and allocation failure. */
			scan(st, v, out);
			return;
		}
		Hd_hp(slot) = Hd_with_color(hd, caml_global_heap_state.MARKED);
		st->live_bytes += Bhsize_hd(hd);
		gc->domain->allocated_words += Whsize_hd(hd);
		value first = Field(v, 0);
		value copy = Val_hp(slot);
		*Hp_val(v) = 0;
		Field(v, 0) = copy;
		*out = copy;
		if (CAMLlikely(size > 1)) {
			__builtin_prefetch((const void *)((uintnat)v - 128));
			__builtin_prefetch((const void *)((uintnat)v + 128));
			Field(copy, 0) = first;
			Field(copy, 1) = st->todo_list;
			st->todo_list = v;
			return;
		}
		/* One-word blocks have no space for a link. Follow them now. */
		v = first;
		out = Op_val(copy);
	} while (young_block(gc, v));
	*out = v;
}

static void promote_pending(struct oldify_state *st, scanning_action scan) {
	if (caml_minor_heaps_start >= caml_minor_heaps_end)
		return;
	/* First even address and number of even addresses strictly inside the reservation. */
	const uintnat base = (caml_minor_heaps_start | 1) + 1;
	const uintnat span = (caml_minor_heaps_end - base + 1) >> 1;
	const struct promotion gc = { st->domain, st->domain->shared_heap, base, span };
	while (st->todo_list) {
		/* The original points to its copy. The copy holds the first
		 * field and the next pending block until we scan the rest. */
		value src = st->todo_list;
		value dst = Field(src, 0);
		st->todo_list = Field(dst, 1);
		mlsize_t size = Wosize_val(dst);
		const volatile value *in = Op_val(src);
		volatile value *out = Op_val(dst);
		for (mlsize_t i = 0; i < size; ++i, ++in, ++out) {
			value v = i ? *in : *out;
			if (young_block(&gc, v))
				promote_young(st, scan, v, out, &gc);
			else if (i)
				*out = v;
		}
	}
}
#endif

extern void __real_caml_memprof_scan_roots(scanning_action, scanning_action_flags, void *, caml_domain_state *, _Bool);

void __wrap_caml_memprof_scan_roots(scanning_action scan, scanning_action_flags flags, void *data, caml_domain_state *domain, _Bool weak) {
	__real_caml_memprof_scan_roots(scan, flags, data, domain, weak);
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	/* Only the minor collector passes the young-only flag and an
	 * oldify_state. This is its last root scan before oldify_mopup,
	 * which still handles ephemerons. Retain normal event boundaries. */
	if (flags == SCANNING_ONLY_YOUNG_VALUES && !weak && caml_domain_alone() && !caml_runtime_events_are_active())
		promote_pending(data, scan);
#endif
}

#if defined(FAST_HEAP) && !defined(CAML_INSTR)
static scan_roots_hook thread_roots;

/* Finish scanning every stack before draining the second worklist.
 * If another hook has been installed above us, leave it to the runtime. */
static void scan_threads(scanning_action scan, scanning_action_flags flags, void *data, caml_domain_state *domain) {
	thread_roots(scan, flags, data, domain);
	if (flags == SCANNING_ONLY_YOUNG_VALUES && caml_domain_alone() && !caml_runtime_events_are_active()
			&& atomic_load(&caml_scan_roots_hook) == scan_threads)
		promote_pending(data, scan);
}
#endif

extern value __real_caml_thread_initialize(value);

value __wrap_caml_thread_initialize(value unit) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	int install = caml_domain_alone() && !atomic_load(&caml_scan_roots_hook);
#endif
	value result = __real_caml_thread_initialize(unit);
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	/* Only chain the initial systhreads hook, before other domains exist. */
	if (install && !thread_roots) {
		scan_roots_hook hook = atomic_load(&caml_scan_roots_hook);
		if (hook) {
			thread_roots = hook;
			atomic_compare_exchange_strong(&caml_scan_roots_hook, &hook, scan_threads);
		}
	}
#endif
	return result;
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

static inline uint32_t mix_string(uint32_t h, value s) {
	mlsize_t last = Bosize_val(s) - 1;
	mlsize_t len = last - Byte_u(s, last);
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
	return h ^ (uint32_t)len;
}

static inline value finish_hash(uint32_t h) {
	h = (h ^ (h >> 16)) * 0x85ebca6bU;
	h = (h ^ (h >> 13)) * 0xc2b2ae35U;
	return Val_int((h ^ (h >> 16)) & 0x3fffffffU);
}

/* The hash queue always starts with the root, even for a zero limit.
 * A positive count lets us hash a string root without building the queue. */
value __wrap_caml_hash(value count, value limit, value seed, value v) {
	if (Long_val(count) > 0 && Is_block(v) && Tag_val(v) == String_tag)
		return finish_hash(mix_string(Int_val(seed), v));
	return __real_caml_hash(count, limit, seed, v);
}

/* Hashtbl.seeded_hash on a string list * string. The first list
 * cell precedes the name in breadth-first order. The remaining
 * strings alternate with list cells until ten leaves are consumed. */
value __wrap_haxe_path_hash(value seed, value path) {
	const uint32_t pair = 2U << HEADER_WOSIZE_SHIFT;
	uint32_t h = mix_word(Int_val(seed), pair);
	value pack = Field(path, 0), name = Field(path, 1);
	if (pack == Val_emptylist)
		return finish_hash(mix_string(mix_word(h, Val_emptylist), name));
	h = mix_string(mix_word(h, pair), name);
	for (int left = 9; ; --left) {
		h = mix_string(h, Field(pack, 0));
		if (left == 1)
			return finish_hash(h);
		pack = Field(pack, 1);
		if (pack == Val_emptylist)
			return finish_hash(mix_word(h, Val_emptylist));
		h = mix_word(h, pair);
	}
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

#include <caml/domain.h>
#include <caml/memory.h>
#include <caml/signals.h>
extern value __real_caml_array_make(value, value);

/* OCaml 5.3.0 runtime/array.c. Initialize small uniform arrays between
 * allocation (which can move init) and the pending-action check (which
 * can move the result). Leave all other cases to the runtime. */
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
static inline void fill_array(value *dst, mlsize_t size, value x) {
	const value pair __attribute__((vector_size(16))) = { x, x };
	mlsize_t i = 0;
	for (; i + 4 <= size; i += 4) {
		memcpy(dst + i, &pair, sizeof pair);
		memcpy(dst + i + 2, &pair, sizeof pair);
	}
	if (size & 2) {
		memcpy(dst + i, &pair, sizeof pair);
		i += 2;
	}
	if (size & 1) dst[i] = x;
}
#endif

value __wrap_caml_array_make(value len, value init) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	mlsize_t size = Long_val(len);
	if (size - 1 < Max_young_wosize && (Is_long(init) || Tag_val(init) != Double_tag)) {
		/* Scan the result first, as with CAMLlocal1 after CAMLparam2. */
		value result = Val_unit;
		CAMLparam3(result, len, init);
		Alloc_small(result, size, 0, Alloc_small_enter_GC);
		fill_array(Op_val(result), size, init);
		caml_process_pending_actions();
		CAMLreturn(result);
	}
#endif
	return __real_caml_array_make(len, init);
}

extern value __real_caml_blit_bytes(value, value, value, value, value);
extern value __real_caml_blit_string(value, value, value, value, value);

#if defined(FAST_HEAP) && !defined(CAML_INSTR)
/* Short OCaml string and byte blits. The source can alias the destination,
 * so read both ends entirely before the first store, as in memmove. */
static inline int short_move(value src, value start, value dst, value pos, value count) {
	mlsize_t n = Long_val(count);
	if (n > 16 || !caml_domain_alone())
		return 0;
	const unsigned char *s = Bytes_val(src) + Long_val(start);
	unsigned char *d = Bytes_val(dst) + Long_val(pos);
	if (n >= 8) {
		uint64_t a, b;
		memcpy(&a, s, 8);
		memcpy(&b, s + n - 8, 8);
		memcpy(d, &a, 8);
		memcpy(d + n - 8, &b, 8);
	} else if (n >= 4) {
		uint32_t a, b;
		memcpy(&a, s, 4);
		memcpy(&b, s + n - 4, 4);
		memcpy(d, &a, 4);
		memcpy(d + n - 4, &b, 4);
	} else {
		if (n) {
			unsigned char a = s[0], b = s[n / 2], c = s[n - 1];
			d[0] = a;
			d[n / 2] = b;
			d[n - 1] = c;
		}
	}
	return 1;
}
#endif

value __wrap_caml_blit_bytes(value src, value start, value dst, value pos, value count) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	if (short_move(src, start, dst, pos, count))
		return Val_unit;
#endif
	return __real_caml_blit_bytes(src, start, dst, pos, count);
}

value __wrap_caml_blit_string(value src, value start, value dst, value pos, value count) {
#if defined(FAST_HEAP) && !defined(CAML_INSTR)
	if (short_move(src, start, dst, pos, count))
		return Val_unit;
#endif
	return __real_caml_blit_string(src, start, dst, pos, count);
}

/* Tagged integers have the same signed order as their payloads. PMap
 * uses polymorphic max on every balance. Avoid the runtime comparison
 * stack for two immediates; boxed values still need its full semantics. */
extern value __real_caml_greaterequal(value, value);

value __wrap_caml_greaterequal(value a, value b) {
	if (Is_long(a) && Is_long(b))
		return Val_bool(a >= b);
	return __real_caml_greaterequal(a, b);
}
