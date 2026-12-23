/* Type-preserving C entry points for scripted test executables on x86-64.
 * The generated stubs pass each received value in its low bits. The observer
 * fills result slots after performing the scripted actions and callbacks. */
#ifndef MONK_WORLD_OBSERVER_H
#define MONK_WORLD_OBSERVER_H
#include "world_provenance.h"
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 monk_bits;
struct monk_value {
    const char *type;
    monk_bits bits;
    monk_prov provenance;
};

void monk_world_call(const unsigned char *name, size_t name_len,
                     const struct monk_value *args, size_t nargs,
                     struct monk_value *results, size_t nresults, int nocallback);

monk_bits monk_world_access(unsigned op, uint32_t memory, uintptr_t address,
                            struct monk_value actual);

monk_bits monk_world_proven_access(unsigned op, uint32_t memory, uintptr_t address,
                                  struct monk_value actual, monk_prov location,
                                  monk_prov *result_tag);
monk_prov monk_world_tag(uint32_t memory, size_t handle, const char *offset, uintptr_t actual);
extern const char monk_world_path[];
void monk_world_init(void);
uintptr_t monk_world_callback(size_t id);
void monk_world_callback_enter(const unsigned char *name, size_t len,
                               const struct monk_value *args, size_t nargs, int nocallback);
void monk_world_callback_return(const struct monk_value *results, size_t nresults);
void __monk_world_end(void);
void __monk_world_leave(uintptr_t frame);
int monk_world_replay(size_t index, int call, struct monk_value *result, size_t count);
_Noreturn void monk_world_error(const char *reason);
uint32_t monk_pointer_memory(const char *type);
uintptr_t monk_world_address(uint32_t memory, size_t handle, uintptr_t offset);
uintptr_t monk_world_raw(uint32_t memory, uintptr_t address);
void monk_world_alloc(uint32_t memory, size_t size, size_t align);
void monk_world_free(size_t handle);
void monk_world_writable(size_t handle, size_t offset, size_t count);
void monk_world_byte(size_t handle, size_t offset, unsigned byte);
void monk_world_fragment(size_t handle, size_t offset, monk_prov pointer, const char *byte_index);

static inline uint32_t monk_f32_bits(float f) {
    uint32_t bits;
    memcpy(&bits, &f, sizeof bits);
    return bits;
}

static inline uint64_t monk_f64_bits(double f) {
    uint64_t bits;
    memcpy(&bits, &f, sizeof bits);
    return bits;
}

static inline float monk_bits_f32(uint32_t bits) {
    float f;
    memcpy(&f, &bits, sizeof f);
    return f;
}

static inline double monk_bits_f64(uint64_t bits) {
    double f;
    memcpy(&f, &bits, sizeof f);
    return f;
}
#endif
