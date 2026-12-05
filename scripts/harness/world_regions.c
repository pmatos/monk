/* The native world's handle table. Retired heap blocks stay mapped until
 * exit so a later allocation cannot silently acquire a dangling pointer's
 * address. Access and observation still use the recorded lifetime. */
#define _POSIX_C_SOURCE 200809L
#include "world_observer.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "world_region_table.h"
#include "world_offsets.h"

static struct region *regions;
static size_t nregions, nhandles, capacity;

static struct region *handle_at(size_t h) {
    for (size_t i = 0; i < nregions; ++i)
        if (regions[i].handle == h && h < nhandles) return &regions[i];
    monk_world_error("unknown handle");
}

size_t monk_region_count(void) { return nregions; }

struct region *monk_region_at(size_t id) {
    if (id >= nregions) monk_world_error("unknown native allocation");
    return &regions[id];
}

size_t monk_region_handle(size_t h) { return (size_t)(handle_at(h) - regions); }

void monk_region_grant(size_t id) {
    struct region *r = monk_region_at(id);
    if (r->live && r->handle == SIZE_MAX) r->handle = nhandles++;
}

/* Called with the actual base, shape and lifetime of a Koan allocation. */
void monk_world_region(uint32_t memory, uintptr_t base, size_t size,
                       size_t align, const char *kind) {
    if (nregions == capacity) {
        if (capacity > SIZE_MAX / 2 / sizeof *regions) monk_world_error("too many regions");
        capacity = capacity ? 2 * capacity : 8;
        struct region *p = realloc(regions, capacity * sizeof *regions);
        if (!p) monk_world_error("cannot record native allocation");
        regions = p;
    }
    regions[nregions++] = (struct region){
        .base=base, .size=size, .align=align, .memory=memory,
        .kind=kind, .live=1, .handle=SIZE_MAX
    };
}

/* The normal Koan module object owns the global addresses and sizes.
 * Its runtime table uses four eightbytes per entry. */
extern const uintptr_t __funk_globals[] __attribute__((weak));
extern const char monk_world_symbols[];
static size_t nfuncs, nglobals;
static size_t *foreign_ids, nforeign;

size_t monk_region_item(uint32_t kind, uint32_t ordinal) {
    if (kind == 0 && ordinal < nfuncs) return ordinal;
    if (kind == 1 && ordinal < nglobals) return nfuncs + ordinal;
    if (kind == 2 && ordinal < nforeign && foreign_ids[ordinal] != SIZE_MAX) return foreign_ids[ordinal];
    monk_world_error("unknown native module item");
}

static int initialized;

void monk_world_init(void) {
    if (initialized) return;
    FILE *f = fopen(monk_world_symbols, "rb");
    if (!f) monk_world_error("cannot open the native symbol table");
    uint64_t row[6];
    size_t count;
    while ((count = fread(row, 1, sizeof row, f)) == sizeof row) {
        if (row[0] == 0) {
            if (nglobals) monk_world_error("function follows a global");
            monk_world_region(0, row[1], 0, 1, "function");
            regions[nregions - 1].exported = row[5] != 0;
            ++nfuncs;
        } else if (row[0] == 1) {
            if (!__funk_globals || row[1] != nglobals || nglobals >= __funk_globals[0])
                monk_world_error("unexpected native global");
            const uintptr_t *g = __funk_globals + 1 + 4 * nglobals;
            if (g[3] != row[3]) monk_world_error("native global has the wrong size");
            monk_world_region(row[2],g[2],g[3],row[4],"global");
            regions[nregions - 1].readonly = row[5] != 0;
            ++nglobals;
        } else if (row[0] == 2) {
            /* Only declarations with observed addresses have a linked entry.
             * Their ordinals still count all declarations in the source. */
            if (row[1] >= UINT32_MAX || row[1] < nforeign) monk_world_error("invalid import ordinal");
            size_t count_ids = (size_t)row[1] + 1;
            size_t *ids = realloc(foreign_ids, count_ids * sizeof *ids);
            if (!ids) monk_world_error("cannot record native import");
            foreign_ids = ids;
            while (nforeign < count_ids) foreign_ids[nforeign++] = SIZE_MAX;
            foreign_ids[row[1]] = nregions;
            monk_world_region(0, row[2], 0, 1, "function");
        } else if (row[0] == 3) {
            size_t owner = monk_region_item(1, row[1]);
            size_t target = monk_region_item(row[3], row[4]);
            struct region *dst = monk_region_at(owner), *to = monk_region_at(target);
            if (row[2] > dst->size || sizeof(uintptr_t) > dst->size - row[2])
                monk_world_error("pointer initializer outside its global");
            uintptr_t value;
            memcpy(&value, (const void *)(dst->base + row[2]), sizeof value);
            char *offset = monk_offset_u64(row[5]);
            monk_prov tag = monk_pointer_tag(to->memory, target, offset, value);
            free(offset);
            for (size_t i = 0; i < sizeof value; ++i)
                monk_shadow_put(&dst->shadow, (struct monk_fragment){row[2] + i, tag, monk_byte_index[i]});
        } else {
            monk_world_error("unknown native symbol record");
        }
    }
    if (count || ferror(f) || (__funk_globals && nglobals != __funk_globals[0]))
        monk_world_error("incomplete native symbol table");
    fclose(f);
    initialized = 1;
}

uintptr_t monk_world_callback(size_t id) {
    monk_world_init();
    if (id >= nfuncs) monk_world_error("unknown callback function");
    struct region *p = &regions[id];
    if (!p->exported && p->handle == SIZE_MAX)
        monk_world_error("callback function has not escaped");
    return p->base;
}

void __monk_world_stack(uintptr_t frame, uint32_t memory, uintptr_t base, size_t size, size_t align) {
    monk_world_init();
    monk_world_region(memory,base,size,align,"stack");
    regions[nregions-1].frame = frame;
}

void __monk_world_leave(uintptr_t frame) {
    for (size_t i = nfuncs; i < nregions; ++i)
        if (regions[i].frame == frame && !strcmp(regions[i].kind,"stack"))
            regions[i].live = 0;
}

void monk_world_alloc(uint32_t memory, size_t size, size_t align) {
    void *p = NULL;
    if (!align || (align & (align - 1)) ||
        posix_memalign(&p, align < sizeof(void *) ? sizeof(void *) : align, size ? size : 1))
        monk_world_error("cannot allocate world memory");
    if (size) memset(p, 0, size);
    monk_world_region(memory, (uintptr_t)p, size, align, "heap");
    regions[nregions - 1].handle = nhandles++;
}

void monk_world_free(size_t h) {
    struct region *p = handle_at(h);
    if (!p->live || strcmp(p->kind, "heap")) monk_world_error("invalid world free");
    p->live = 0;
}

void monk_world_writable(size_t h, size_t off, size_t count) {
    struct region *p = handle_at(h);
    if (!p->live || p->readonly || !strcmp(p->kind,"function") || off > p->size || count > p->size - off)
        monk_world_error("invalid world store");
}

void monk_world_byte(size_t h, size_t off, unsigned byte) {
    monk_world_writable(h, off, 1);
    struct region *p = handle_at(h);
    ((unsigned char *)p->base)[off] = (unsigned char)byte;
    monk_shadow_clear(&p->shadow, off, 1);
}

monk_prov monk_world_tag(uint32_t memory, size_t h, const char *offset, uintptr_t actual) {
    size_t id = h == SIZE_MAX ? SIZE_MAX : monk_region_handle(h);
    return monk_pointer_tag(memory, id, offset, actual);
}

void monk_world_fragment(size_t h, size_t off, monk_prov tag, const char *index) {
    uintptr_t address = monk_pointer_info(tag)->bits;
    monk_world_byte(h, off, monk_fragment_byte(address, index));
    monk_shadow_put(&handle_at(h)->shadow, (struct monk_fragment){off, tag, index});
}

uintptr_t monk_world_address(uint32_t memory, size_t h, uintptr_t off) {
    struct region *p = handle_at(h);
    if (p->memory != memory) monk_world_error("handle is in a different memory");
    return p->base + off;
}

uintptr_t monk_world_raw(uint32_t memory, uintptr_t address) {
    (void)memory;
    return address;
}

/* Start at handle zero on every call. Earlier roots may have acquired new
 * pointers. New handles join the queue in byte order, including a pointer
 * represented by only one remaining fragment. */
void monk_region_reach(void) {
    for (size_t h = 0; h < nhandles; ++h) {
        struct region *r = handle_at(h);
        if (!r->live) continue;
        for (size_t j = 0; j < r->shadow.count; ++j) {
            struct monk_fragment *f = &r->shadow.items[j];
            monk_check_fragment(f, (unsigned char *)r->base);
            size_t id = monk_pointer_info(f->tag)->region;
            if (id != SIZE_MAX) monk_region_grant(id);
        }
    }
}

void monk_world_see(FILE *out) {
    for (size_t h = 0; h < nhandles; ++h) {
        struct region *p = handle_at(h);
        fprintf(out, "H %zu %" PRIu32 " %" PRIxPTR " %zu %zu %s %d ", h,
                p->memory, p->base, p->size, p->align, p->kind, p->live);
        if (p->live) {
            const unsigned char *bytes = (const unsigned char *)p->base;
            for (size_t i = 0; i < p->size; ++i) fprintf(out, "%02x", bytes[i]);
        }
        fputc('\n', out);
        if (!p->live) continue;
        for (size_t j = 0; j < p->shadow.count; ++j) {
            const struct monk_fragment *f = &p->shadow.items[j];
            const struct monk_pointer *info = monk_pointer_info(f->tag);
            monk_check_fragment(f, (unsigned char *)p->base);
            fprintf(out, "F %zu %zu ", h, f->position);
            if (info->region != SIZE_MAX &&
                (!regions[info->region].live || regions[info->region].handle == SIZE_MAX))
                fputs("poison\n", out);
            else {
                fprintf(out, "%" PRIu32 " ", info->memory);
                if (info->region == SIZE_MAX) fputs("none", out);
                else fprintf(out, "%zu", regions[info->region].handle);
                fprintf(out, " %s %s\n", info->offset, f->index);
            }
        }
    }
}

/* A return can reach private allocations directly. Keep their allocation
 * identities here; the H/F records above describe only what the world sees. */
void monk_world_final(FILE *out) {
    fprintf(out, "identities %zu\n", nregions);
    for (size_t i = 0; i < nregions; ++i) {
        struct region *p = &regions[i];
        fprintf(out, "I %zu %" PRIu32 " %" PRIxPTR " %zu %zu %s %d ",
                i, p->memory, p->base, p->size, p->align, p->kind, p->live);
        if (p->handle == SIZE_MAX) fputs("none", out);
        else fprintf(out, "%zu", p->handle);
        if (i >= nfuncs && i - nfuncs < nglobals) fprintf(out, " %zu", i - nfuncs);
        else fputs(" none", out);
        if (p->handle == SIZE_MAX && p->live && p->size && !strcmp(p->kind, "stack")) {
            fputc(' ', out);
            const unsigned char *data = (const unsigned char *)p->base;
            for (size_t j = 0; j < p->size; ++j) fprintf(out, "%02x", data[j]);
        }
        fputc('\n', out);
        if (!p->live) continue;
        for (size_t j = 0; j < p->shadow.count; ++j) {
            const struct monk_fragment *f = &p->shadow.items[j];
            const struct monk_pointer *t = monk_pointer_info(f->tag);
            monk_check_fragment(f, (unsigned char *)p->base);
            fprintf(out, "G %zu %zu %" PRIu32 " ", i, f->position, t->memory);
            if (t->region == SIZE_MAX) fputs("none", out);
            else fprintf(out, "%zu", t->region);
            fprintf(out, " %s %s\n", t->offset, f->index);
        }
    }
    monk_result_tags(out);
}
