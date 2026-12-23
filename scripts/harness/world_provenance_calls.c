/* The native ABI transports values in its normal registers and stack slots.
 * This companion stack transports witnesses at logical argument/result indices.
 *
 * Aggregates that pass by value (#53): a packet's `byval` argument entry is
 * the caller's source pointer, which the copy's maker reads to copy the
 * source's units and their pointer fragments into the copy
 * (`__monk_prov_byval`). An `sret` call's packet names the slot that the
 * caller made (`__monk_prov_slot`); the callee's `ret` copies its aggregate
 * into that slot (`__monk_prov_give`), and a tail hop keeps the slot for
 * the call that began the chain (`__monk_prov_tail`).
 *
 * A packet also keeps the frame that the world answers the call in: the
 * caller's, or for a declaration with a marked signature the call's own
 * (`monk_prov_answer_in`), as koan-ref's `Func.extCallAwait` says. A
 * callback's `sret` slot is a stack object of that frame. */
#include "world_region_table.h"
#include "world_observer.h"
#include <stdlib.h>
#include <inttypes.h>

struct slots { size_t count; monk_prov *tags; };
struct call {
    struct call *caller;
    struct slots args, results;
    monk_prov slot;
    uintptr_t frame;
};
static struct call *current;

void __monk_prov_begin(uintptr_t frame) {
    struct call *c = calloc(1, sizeof *c);
    if (!c) monk_world_error("cannot record native call");
    c->caller = current;
    c->frame = frame;
    current = c;
}

static void put(struct slots *s, uint32_t i, monk_prov t) {
    if (s->count <= i) {
        if (!t) return;
        size_t n = (size_t)i + 1;
        monk_prov *tags = realloc(s->tags, n * sizeof *tags);
        if (!tags) monk_world_error("cannot record native call slots");
        memset(tags + s->count, 0, (n - s->count) * sizeof *tags);
        s->tags = tags;
        s->count = n;
    }
    s->tags[i] = t;
}

static monk_prov get(const struct slots *s, uint32_t i, uintptr_t actual) {
    return i < s->count ? monk_pointer_check(s->tags[i], actual) : 0;
}

void __monk_prov_arg(uint32_t i, monk_prov t) { if (current) put(&current->args, i, t); }
void __monk_prov_out(uint32_t i, monk_prov t) { if (current) put(&current->results, i, t); }
monk_prov __monk_prov_in(uint32_t i, uintptr_t v) { return current ? get(&current->args, i, v) : 0; }
monk_prov __monk_prov_result(uint32_t i, uintptr_t v) { return current ? get(&current->results, i, v) : 0; }

void __monk_prov_end(void) {
    if (!current) monk_world_error("unbalanced native call witnesses");
    struct call *caller = current->caller;
    free(current->args.tags);
    free(current->results.tags);
    free(current);
    current = caller;
}

void __monk_prov_tail(uintptr_t frame) {
    monk_prov slot = current ? current->slot : 0;
    __monk_prov_end();
    __monk_prov_begin(frame);
    current->slot = slot;
}

uintptr_t monk_prov_world_frame(void) {
    if (!current) monk_world_error("a callback outside a native call");
    return current->frame;
}

void monk_prov_answer_in(uintptr_t frame) {
    if (!current) monk_world_error("a framed call outside a native call");
    current->frame = frame;
}

void __monk_prov_slot(monk_prov tag) {
    if (!current) monk_world_error("an sret slot outside a native call");
    current->slot = tag;
}

monk_prov monk_prov_slot_tag(void) {
    if (!current || !current->slot) monk_world_error("an sret call names no slot");
    return current->slot;
}

uintptr_t monk_prov_slot_address(void) {
    return monk_pointer_info(monk_prov_slot_tag())->bits;
}

/* Copies `n` bytes from the pointer `src` into the region `dst` at `addr`,
 * the physical bytes and their fragments, as a Koan copy does. */
static void copy_into(monk_prov dst, uintptr_t addr, monk_prov src, uintptr_t from, size_t n) {
    uint64_t ticket = __monk_prov_copy_begin(dst, addr, src, from, n);
    if (n && addr != from) memmove((void *)addr, (const void *)from, n);
    __monk_prov_copy_end(ticket);
}

void __monk_prov_byval(uint32_t i, monk_prov dst, uintptr_t addr, size_t n) {
    monk_prov src = current && i < current->args.count ? current->args.tags[i] : 0;
    /* A source with no witness keeps the bytes that the registers or the
     * stack brought: nothing names the memory they came from. */
    if (!src) return;
    copy_into(dst, addr, src, monk_pointer_info(src)->bits, n);
}

void __monk_prov_give(monk_prov src, uintptr_t from, size_t n) {
    monk_prov slot = monk_prov_slot_tag();
    copy_into(slot, monk_pointer_info(slot)->bits, src, from, n);
    put(&current->results, 0, slot);
}

/* The entry wrapper leaves its real results saved until after this report. */
void monk_result_tags(FILE *out) {
    if (!current) monk_world_error("missing top-level call packet");
    for (size_t i = 0; i < current->results.count; ++i) {
        monk_prov tag = current->results.tags[i];
        if (!tag) continue;
        const struct monk_pointer *p = monk_pointer_info(tag);
        fprintf(out, "V %zu %" PRIu32 " %" PRIxPTR " ", i, p->memory, p->bits);
        if (p->region == SIZE_MAX) fputs("none", out);
        else fprintf(out, "%zu", p->region);
        fprintf(out, " %s\n", p->offset);
    }
}
