#ifndef MONK_WORLD_PROVENANCE_H
#define MONK_WORLD_PROVENANCE_H

#include <stdint.h>
#include <stddef.h>

typedef uint64_t monk_prov;

struct monk_delta {
    uint64_t index_lo, index_hi, fixed, stride;
    uint32_t width;
};

monk_prov __monk_prov_stack(uintptr_t frame, uint32_t memory, uintptr_t base, size_t size, size_t align);
monk_prov __monk_prov_item(uint32_t memory, uint32_t kind, uint32_t ordinal, uintptr_t raw);
void __monk_prov_expose(monk_prov tag, uintptr_t raw);
monk_prov __monk_prov_from_int(uint32_t memory, uintptr_t raw);
monk_prov __monk_prov_add(monk_prov source, uintptr_t actual, const struct monk_delta *delta);
monk_prov __monk_prov_load(monk_prov location, uintptr_t addr, uint32_t memory, uintptr_t bits);
void __monk_prov_store(monk_prov location, uintptr_t addr, monk_prov value, uintptr_t bits, uint32_t memory);
void __monk_prov_clear(monk_prov location, uintptr_t addr, size_t n);
uint64_t __monk_prov_copy_begin(monk_prov dst, uintptr_t addr, monk_prov src, uintptr_t from, size_t n);
void __monk_prov_copy_end(uint64_t ticket);

void __monk_prov_begin(uintptr_t frame);
void __monk_prov_arg(uint32_t index, monk_prov tag);
monk_prov __monk_prov_in(uint32_t index, uintptr_t actual);
void __monk_prov_out(uint32_t index, monk_prov tag);
monk_prov __monk_prov_result(uint32_t index, uintptr_t actual);
void __monk_prov_end(void);
void __monk_prov_tail(uintptr_t frame);
uintptr_t monk_prov_world_frame(void);
void monk_prov_answer_in(uintptr_t frame);
void __monk_prov_slot(monk_prov tag);
monk_prov monk_prov_slot_tag(void);
uintptr_t monk_prov_slot_address(void);
void __monk_prov_byval(uint32_t index, monk_prov dst, uintptr_t addr, size_t n);
void __monk_prov_give(monk_prov src, uintptr_t from, size_t n);

#endif
