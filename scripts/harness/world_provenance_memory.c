/* Shadow writes accompany the actual machine operation. In particular a
 * numeric write erases fragments even if every physical byte stays equal. */
#include "world_region_table.h"
#include "world_observer.h"
#include <stdlib.h>

static int contains(const struct region *r, uintptr_t a, size_t n) {
    return r->live && a >= r->base && a - r->base <= r->size &&
           n <= r->size - (a - r->base);
}

static struct region *location(monk_prov tag, uintptr_t addr, size_t n) {
    monk_world_init();
    if (monk_pointer_check(tag, addr)) {
        const struct monk_pointer *p = monk_pointer_info(tag);
        if (p->region != SIZE_MAX) {
            struct region *r = monk_region_at(p->region);
            if (contains(r, addr, n)) return r;
        }
    }
    /* A physical write to tracked storage still invalidates its old tags.
     * Locating those bytes gives no provenance to the value being stored. */
    for (size_t i = 0; i < monk_region_count(); ++i) {
        struct region *r = monk_region_at(i);
        if (contains(r, addr, n)) return r;
    }
    return NULL;
}

monk_prov __monk_prov_load(monk_prov loc, uintptr_t addr, uint32_t mem, uintptr_t bits) {
    struct region *r = location(loc, addr, sizeof bits);
    if (!r) return 0;
    size_t off = addr - r->base;
    monk_prov tag = 0;
    for (size_t i = 0; i < sizeof bits; ++i) {
        const struct monk_fragment *f = monk_shadow_get(&r->shadow, off + i);
        if (!f || strcmp(f->index, monk_byte_index[i]) || (i && f->tag != tag)) return 0;
        monk_check_fragment(f, (unsigned char *)r->base);
        tag = f->tag;
    }
    if (monk_pointer_info(tag)->memory != mem) return 0;
    return monk_pointer_check(tag, bits);
}

void __monk_prov_store(monk_prov loc, uintptr_t addr, monk_prov value, uintptr_t bits, uint32_t mem) {
    struct region *r = location(loc, addr, sizeof bits);
    if (!r) return;
    size_t off = addr - r->base;
    uintptr_t actual;
    memcpy(&actual, (void *)addr, sizeof actual);
    if (bits != actual) monk_world_error("native pointer store disagrees with machine bytes");
    monk_shadow_clear(&r->shadow, off, sizeof bits);
    if (!monk_pointer_check(value, bits)) return;
    if (monk_pointer_info(value)->memory != mem) monk_world_error("stored pointer has the wrong memory");
    for (size_t i = 0; i < sizeof bits; ++i)
        monk_shadow_put(&r->shadow, (struct monk_fragment){off + i, value, monk_byte_index[i]});
}

void __monk_prov_clear(monk_prov loc, uintptr_t addr, size_t n) {
    struct region *r = location(loc, addr, n);
    if (r) monk_shadow_clear(&r->shadow, addr - r->base, n);
}

struct saved_copy {
    size_t owner, at, size;
    struct monk_shadow shadow;
    unsigned char *bytes;
};

uint64_t __monk_prov_copy_begin(monk_prov dst, uintptr_t addr, monk_prov src, uintptr_t from, size_t n) {
    if (!n) return 0;
    struct region *to = location(dst, addr, n);
    if (!to) return 0;
    struct region *source = location(src, from, n);
    struct saved_copy *c = calloc(1, sizeof *c);
    if (!c) monk_world_error("cannot keep native copy");
    c->owner = (size_t)(to - monk_region_at(0));
    c->at = addr - to->base;
    c->size = n;
    if (source) {
        c->bytes = malloc(n);
        if (!c->bytes) monk_world_error("cannot keep copied bytes");
        memcpy(c->bytes, (void *)from, n);
        monk_shadow_copy(&c->shadow, 0, &source->shadow, from - source->base, n);
        for (size_t i = 0; i < c->shadow.count; ++i)
            monk_check_fragment(&c->shadow.items[i], c->bytes);
    }
    return (uintptr_t)c;
}

void __monk_prov_copy_end(uint64_t ticket) {
    if (!ticket) return;
    struct saved_copy *c = (struct saved_copy *)(uintptr_t)ticket;
    struct region *r = monk_region_at(c->owner);
    if (c->bytes && memcmp((const void *)(r->base + c->at), c->bytes, c->size))
        monk_world_error("native copy disagrees with machine bytes");
    monk_shadow_copy(&r->shadow, c->at, &c->shadow, 0, c->size);
    free(c->shadow.items);
    free(c->bytes);
    free(c);
}
