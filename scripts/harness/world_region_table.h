#ifndef MONK_WORLD_REGION_TABLE_H
#define MONK_WORLD_REGION_TABLE_H
#include <stdio.h>
#include "world_shadow.h"
#include "world_provenance.h"

struct region {
    uintptr_t base;
    size_t size, align;
    uint32_t memory;
    const char *kind;
    int live;
    size_t handle;
    uintptr_t frame;
    int exported, readonly, exposed;
    struct monk_shadow shadow;
};

size_t monk_region_count(void);
struct region *monk_region_at(size_t id);
size_t monk_region_item(uint32_t kind, uint32_t ordinal);
size_t monk_region_handle(size_t handle);
void monk_region_grant(size_t id);

/* Intern exact metadata for a machine pointer. The offset is copied. */
monk_prov monk_pointer_tag(uint32_t memory, size_t region, const char *offset, uintptr_t actual);
const struct monk_pointer *monk_pointer_info(monk_prov tag);
monk_prov monk_pointer_check(monk_prov tag, uintptr_t raw);
void monk_region_reach(void);
void monk_world_final(FILE *out);
void monk_result_tags(FILE *out);
#endif
