#ifndef MONK_WORLD_SHADOW_H
#define MONK_WORLD_SHADOW_H

#include "world_provenance.h"
#include <stddef.h>
#include <stdint.h>

/* Region indices identify allocations even when storage is reused. SIZE_MAX
 * represents an explicitly provenance-free pointer. The bits are the physical
 * value checked at a store, a copy and an observation. */
struct monk_pointer {
    size_t region;
    uint32_t memory;
    uintptr_t bits;
    const char *offset;
};

struct monk_fragment {
    size_t position;
    monk_prov tag;
    const char *index; /* Arbitrarily large for a fragment supplied by the world. */
};

/* Only pointer fragments occupy shadow storage. Positions stay ordered so
 * escape visits the same bytes in the same order as the reference. */
struct monk_shadow {
    struct monk_fragment *items;
    size_t count, capacity;
};

extern const char *const monk_byte_index[sizeof(uintptr_t)];
unsigned char monk_fragment_byte(uintptr_t bits, const char *index);
const struct monk_fragment *monk_shadow_get(const struct monk_shadow *s, size_t at);
void monk_shadow_clear(struct monk_shadow *shadow, size_t start, size_t size);
void monk_shadow_put(struct monk_shadow *shadow, struct monk_fragment fragment);
void monk_shadow_copy(struct monk_shadow *to, size_t start, const struct monk_shadow *from,
                      size_t source, size_t size);
void monk_check_fragment(const struct monk_fragment *fragment, const unsigned char *bytes);

#endif
