/* Immutable native pointer witnesses. The abstract offset and allocation
 * name are retained separately from the checked machine representation. */
#define _POSIX_C_SOURCE 200809L
#include "world_region_table.h"
#include "world_offsets.h"
#include "world_observer.h"
#include <stdlib.h>

struct token {
    struct monk_pointer pointer;
    size_t next;
    uint64_t hash;
};
static struct token *tokens;
static size_t count, capacity, *buckets;

static void grow(void) {
    if (capacity > SIZE_MAX / 2 / sizeof *tokens) monk_world_error("too many pointer witnesses");
    size_t cap = capacity ? capacity * 2 : 16;
    struct token *t = realloc(tokens, cap * sizeof *t);
    size_t *b = calloc(cap, sizeof *b);
    if (!t || !b) monk_world_error("cannot keep native pointer witnesses");
    tokens = t;
    free(buckets);
    buckets = b;
    capacity = cap;
    for (size_t i = 0; i < count; ++i) {
        size_t slot = t[i].hash & (capacity - 1);
        t[i].next = b[slot];
        b[slot] = i + 1;
    }
}

monk_prov monk_pointer_tag(uint32_t memory, size_t region, const char *offset, uintptr_t actual) {
    uintptr_t base = 0;
    if (region != SIZE_MAX) {
        struct region *r = monk_region_at(region);
        if (r->memory != memory) monk_world_error("pointer names a different memory");
        base = r->base;
    }
    if (base + monk_offset_bits(offset) != actual)
        monk_world_error("native pointer disagrees with machine bytes");
    uint64_t hash = (region ^ memory) * UINT64_C(1099511628211);
    for (const char *p = offset; *p; ++p) hash = (hash ^ (unsigned char)*p) * UINT64_C(1099511628211);
    if (count == capacity) grow();
    size_t slot = hash & (capacity - 1);
    for (size_t k = buckets[slot]; k; k = tokens[k - 1].next) {
        const struct monk_pointer *p = &tokens[k - 1].pointer;
        if (tokens[k - 1].hash == hash && p->region == region &&
            p->memory == memory && !strcmp(p->offset, offset)) return k;
    }
    char *saved = strdup(offset);
    if (!saved) monk_world_error("cannot keep pointer offset");
    tokens[count] = (struct token){{region, memory, actual, saved}, buckets[slot], hash};
    return buckets[slot] = ++count;
}

const struct monk_pointer *monk_pointer_info(monk_prov tag) {
    if (!tag || tag > count) monk_world_error("unknown native pointer witness");
    return &tokens[tag - 1].pointer;
}

monk_prov monk_pointer_check(monk_prov tag, uintptr_t raw) {
    if (tag && monk_pointer_info(tag)->bits != raw)
        monk_world_error("native pointer transport disagrees with machine bytes");
    return tag;
}

monk_prov __monk_prov_stack(uintptr_t frame, uint32_t mem, uintptr_t base, size_t n, size_t align) {
    extern void __monk_world_stack(uintptr_t, uint32_t, uintptr_t, size_t, size_t);
    __monk_world_stack(frame, mem, base, n, align);
    return monk_pointer_tag(mem, monk_region_count() - 1, "0", base);
}

monk_prov __monk_prov_item(uint32_t mem, uint32_t kind, uint32_t ordinal, uintptr_t raw) {
    monk_world_init();
    return monk_pointer_tag(mem, monk_region_item(kind, ordinal), "0", raw);
}

void __monk_prov_expose(monk_prov tag, uintptr_t raw) {
    if (!monk_pointer_check(tag, raw)) return;
    size_t a = monk_pointer_info(tag)->region;
    if (a != SIZE_MAX) monk_region_at(a)->exposed = 1;
}

monk_prov __monk_prov_from_int(uint32_t mem, uintptr_t raw) {
    monk_world_init();
    size_t id = SIZE_MAX;
    uintptr_t distance = raw;
    for (size_t i = 0; i < monk_region_count(); ++i) {
        struct region *r = monk_region_at(i);
        if (r->memory == mem && r->live && r->exposed && raw >= r->base && raw - r->base <= r->size) {
            id = i;
            distance = raw - r->base;
            break;
        }
    }
    char *s = monk_offset_u64(distance);
    monk_prov tag = monk_pointer_tag(mem, id, s, raw);
    free(s);
    return tag;
}

monk_prov __monk_prov_add(monk_prov tag, uintptr_t raw, const struct monk_delta *d) {
    if (!tag) return 0;
    struct monk_pointer p = *monk_pointer_info(tag);
    char *s = monk_offset_add(p.offset, d);
    monk_prov result = monk_pointer_tag(p.memory, p.region, s, raw);
    free(s);
    return result;
}
