/* The native ABI transports values in its normal registers and stack slots.
 * This companion stack transports witnesses at logical argument/result indices. */
#include "world_region_table.h"
#include "world_observer.h"
#include <stdlib.h>
#include <inttypes.h>

struct slots { size_t count; monk_prov *tags; };
struct call { struct call *caller; struct slots args, results; };
static struct call *current;

void __monk_prov_begin(void) {
    struct call *c = calloc(1, sizeof *c);
    if (!c) monk_world_error("cannot record native call");
    c->caller = current;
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
