#ifndef MONK_WORLD_OFFSETS_H
#define MONK_WORLD_OFFSETS_H
#include "world_provenance.h"

/* Offsets stay mathematical integers even when two machine addresses wrap
 * to the same word. Returned decimal strings are owned by the caller. */
char *monk_offset_u64(uint64_t value);
char *monk_offset_add(const char *origin, const struct monk_delta *delta);
uintptr_t monk_offset_bits(const char *offset);

#endif
