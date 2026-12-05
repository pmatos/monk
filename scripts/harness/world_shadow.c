/* Pointer-fragment metadata in the native test process. Machine memory is
 * always read separately. No tag changes a byte of the tested program. */
#include "world_region_table.h"
#include "world_observer.h"
#include <stdlib.h>

static size_t first(const struct monk_shadow *s, size_t at) {
    size_t lo = 0, hi = s->count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (s->items[mid].position < at) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

const struct monk_fragment *monk_shadow_get(const struct monk_shadow *s, size_t at) {
    size_t i = first(s, at);
    return i < s->count && s->items[i].position == at ? &s->items[i] : NULL;
}

static size_t past(const struct monk_shadow *s, size_t start, size_t size) {
    if (size > SIZE_MAX - start) monk_world_error("native shadow range overflows");
    return first(s, start + size);
}

void monk_shadow_clear(struct monk_shadow *s, size_t at, size_t size) {
    size_t lo = first(s, at), hi = past(s, at, size);
    if (lo == hi) return;
    memmove(s->items + lo, s->items + hi, (s->count - hi) * sizeof *s->items);
    s->count -= hi - lo;
}

void monk_shadow_put(struct monk_shadow *s, struct monk_fragment f) {
    size_t at = first(s, f.position);
    if (at == s->count || s->items[at].position != f.position) {
        if (s->count == s->capacity) {
            if (s->capacity > SIZE_MAX / 2 / sizeof f) monk_world_error("too many pointer fragments");
            size_t cap = s->capacity ? 2 * s->capacity : 8;
            struct monk_fragment *items = realloc(s->items, cap * sizeof f);
            if (!items) monk_world_error("cannot record native pointer fragments");
            s->items = items;
            s->capacity = cap;
        }
        memmove(s->items + at + 1, s->items + at, (s->count - at) * sizeof f);
        ++s->count;
    }
    s->items[at] = f;
}

void monk_shadow_copy(struct monk_shadow *to, size_t at, const struct monk_shadow *from,
                      size_t src, size_t size) {
    size_t lo = first(from, src), n = past(from, src, size) - lo;
    /* Snapshot the old source tags before changing an overlapping destination. */
    struct monk_fragment *saved = NULL;
    if (n) {
        saved = malloc(n * sizeof *saved);
        if (!saved) monk_world_error("cannot copy native pointer fragments");
        memcpy(saved, from->items + lo, n * sizeof *saved);
    }
    monk_shadow_clear(to, at, size);
    for (size_t i = 0; i < n; ++i) {
        saved[i].position = at + (saved[i].position - src);
        monk_shadow_put(to, saved[i]);
    }
    free(saved);
}

const char *const monk_byte_index[sizeof(uintptr_t)] = {"0","1","2","3","4","5","6","7"};

unsigned char monk_fragment_byte(uintptr_t bits, const char *index) {
    if (index[0] < '0' || index[0] > '7' || index[1]) return 0;
    return (unsigned char)(bits >> (8 * (index[0] - '0')));
}

void monk_check_fragment(const struct monk_fragment *f, const unsigned char *bytes) {
    unsigned char want = monk_fragment_byte(monk_pointer_info(f->tag)->bits, f->index);
    if (bytes[f->position] != want)
        monk_world_error("native pointer fragment disagrees with machine bytes");
}
