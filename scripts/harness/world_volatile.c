/* The observer of a scripted build's volatile accesses.
 *
 * The scripted lowering brackets each volatile access's real moves with the
 * ELF labels __monk_volatile_F_I_begin and _end, then calls
 * __monk_world_volatile with its descriptor, the target address and the bits
 * that the moves transferred: a store's operand, or a load's machine value.
 * The world answers a load. A store's event takes the bytes that the move
 * left in memory, not its operand, so that a store of a changed value fails.
 *
 * When MONK_VOLATILE_REQUESTS names a file, each access appends one line,
 *   FUNCTION INDEX OPERATION ADDRESS BYTES
 * which the harness matches against volatile_tracer's evidence of the moves
 * (volatile_witness.py). */
#include "world_observer.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

struct monk_volatile_site {
    uint64_t function, index;
    uint32_t operation, memory, type, a, b, reserved;
    /* A provenance build's companions: the location's, and a stored
     * pointer's on entry or a loaded pointer's on return. Otherwise 0. */
    monk_prov location, value;
};
_Static_assert(sizeof(struct monk_volatile_site) == 56 &&
                   offsetof(struct monk_volatile_site, b) == 32 &&
                   offsetof(struct monk_volatile_site, location) == 40 &&
                   offsetof(struct monk_volatile_site, value) == 48,
               "volatile descriptor ABI");

static void request(const struct monk_volatile_site *site, const void *address, unsigned bytes) {
    static FILE *file;
    static int opened;
    if (!opened) {
        const char *path = getenv("MONK_VOLATILE_REQUESTS");
        opened = 1;
        if (path && !(file = fopen(path, "a"))) monk_world_error("cannot open the volatile requests");
    }
    if (!file) return;
    if (fprintf(file, "%" PRIu64 " %" PRIu64 " %u %" PRIxPTR " %u\n", site->function, site->index,
                site->operation, (uintptr_t)address, bytes) < 0 ||
        fflush(file) != 0)
        monk_world_error("cannot write the volatile requests");
}

monk_bits __monk_world_volatile(struct monk_volatile_site *site, const void *address, uint64_t lo,
                                uint64_t hi) {
    char text[32];
    unsigned width;
    if (site->operation > 1) monk_world_error("unknown volatile operation");
    if (site->type == 0) {
        width = site->a;
        if (!(width == 1 || width == 8 || width == 16 || width == 32 || width == 64 ||
              width == 128))
            monk_world_error("unsupported native volatile integer width");
        snprintf(text, sizeof text, "i%u", width);
    } else if (site->type == 1) {
        if (site->a == 8 && site->b == 23) width = 32;
        else if (site->a == 11 && site->b == 52) width = 64;
        else monk_world_error("unsupported native volatile float format");
        snprintf(text, sizeof text, "f%u", width);
    } else if (site->type == 2) {
        width = 64;
        if (site->a) snprintf(text, sizeof text, "ptr(%u)", site->a);
        else snprintf(text, sizeof text, "ptr");
    } else {
        monk_world_error("unknown volatile scalar type");
    }
    unsigned bytes = (width + 7) / 8;
    request(site, address, bytes);
    monk_bits bits = (monk_bits)hi << 64 | lo;
    if (site->operation) {
        bits = 0;
        memcpy(&bits, address, bytes);
    }
    if (width < 128) bits &= ((monk_bits)1 << width) - 1;
    monk_prov tag = 0;
    struct monk_value actual = {text, bits, site->operation ? site->value : 0};
    bits = monk_world_proven_access(site->operation, site->memory, (uintptr_t)address, actual,
                                    site->location, &tag);
    if (!site->operation) site->value = tag;
    return bits;
}
