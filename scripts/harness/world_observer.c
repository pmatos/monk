/* Observation-side transport for the test executable. The regular entry
 * wrapper exits by system call, so each completed act flushes its record. */
#define _POSIX_C_SOURCE 200809L
#include "world_observer.h"
#include "world_region_table.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static FILE *report;
static size_t events, responses;

_Noreturn void monk_world_error(const char *reason) {
    fprintf(stderr, "native world: %s\n", reason);
    exit(2);
}

static FILE *output(void) {
    if (!report) {
        monk_world_init();
        report = fopen(monk_world_path, "w");
        if (!report) monk_world_error("cannot open the observation file");
        fputs("world-provenance 1\n", report);
    }
    return report;
}

uint32_t monk_pointer_memory(const char *type) {
    if (!strcmp(type, "ptr")) return 0;
    char *end;
    if (strncmp(type, "ptr(", 4)) monk_world_error("expected pointer type");
    unsigned long number = strtoul(type + 4, &end, 10);
    if (strcmp(end, ")") || number >= (1U << 24) || end == type + 4)
        monk_world_error("invalid pointer memory");
    return (uint32_t)number;
}

static void projection(FILE *out, monk_prov token, uint32_t memory, uintptr_t raw) {
    if (!monk_pointer_check(token, raw)) {
        fputs(" poison", out);
        return;
    }
    const struct monk_pointer *p = monk_pointer_info(token);
    if (p->memory != memory) monk_world_error("native pointer has the wrong memory");
    if (p->region == SIZE_MAX) {
        fprintf(out, " none %s", p->offset);
        return;
    }
    struct region *r = monk_region_at(p->region);
    if (r->live && r->handle != SIZE_MAX) fprintf(out, " %zu %s", r->handle, p->offset);
    else fputs(" poison", out);
}

static void value(char tag, struct monk_value v) {
    FILE *out = output();
    fprintf(out, "%c %s %016" PRIx64 "%016" PRIx64, tag, v.type,
            (uint64_t)(v.bits >> 64), (uint64_t)v.bits);
    if (!strncmp(v.type, "ptr", 3))
        projection(out, v.provenance, monk_pointer_memory(v.type), (uintptr_t)v.bits);
    fputc('\n', out);
}

void monk_world_see(FILE *out);

static void grant(struct monk_value v) {
    if (strncmp(v.type, "ptr", 3) || !monk_pointer_check(v.provenance, (uintptr_t)v.bits)) return;
    const struct monk_pointer *p = monk_pointer_info(v.provenance);
    if (p->region != SIZE_MAX) monk_region_grant(p->region);
}

static void symbol(const unsigned char *name, size_t len) {
    for (size_t i = 0; i < len; ++i) fprintf(report, "%02x", name[i]);
    fputc('\n', report);
}

static void granted_values(char tag, const struct monk_value *values, size_t count) {
    for (size_t i = 0; i < count; ++i) grant(values[i]);
    monk_region_reach();
    for (size_t i = 0; i < count; ++i) value(tag, values[i]);
    monk_world_see(report);
}

void monk_world_callback_enter(const unsigned char *name, size_t len,
                               const struct monk_value *args, size_t count, int nocallback) {
    fputs("post\n", output());
    monk_world_see(report);
    fputs("callback ", report);
    symbol(name, len);
    for (size_t i = 0; i < count; ++i) value('C', args[i]);
    if (nocallback) {
        fputs("nocallback\n", report);
        if (fclose(report)) monk_world_error("incomplete callback request");
        exit(3);
    }
    fputs("invoke\n", report);
    if (fflush(report)) monk_world_error("incomplete callback entry");
}

void monk_world_callback_return(const struct monk_value *values, size_t count) {
    fputs("back\n", output());
    granted_values('K', values, count);
    fputs("resume\n", report);
}

static void finish(size_t index, int call, struct monk_value *r, size_t count) {
    for (;;) {
        size_t response = responses++;
        fprintf(output(), "response %zu\n", response);
        if (!monk_world_replay(response, call, r, count)) break;
    }
    fputs("post\n", output());
    monk_world_see(report);
    for (size_t i = 0; i < count; ++i) value('R', r[i]);
    fprintf(output(), "end %zu\n", index);
    if (fflush(report) || ferror(report)) monk_world_error("incomplete observation");
}

/* The test entry has saved every Koan result before calling here. */
void __monk_world_end(void) {
    fprintf(output(), "return %zu %zu\n", events, responses);
    monk_world_see(report);
    monk_world_final(report);
    if (fclose(report)) monk_world_error("incomplete final observation");
    report = NULL;
}

void monk_world_call(const unsigned char *name, size_t len,
                     const struct monk_value *args, size_t nargs,
                     struct monk_value *r, size_t nresults, int nocallback) {
    size_t index = events++;
    fprintf(output(), "call %zu ", index);
    symbol(name, len);
    granted_values('A', args, nargs);
    finish(index, nocallback ? 2 : 1, r, nresults);
}

monk_bits monk_world_proven_access(unsigned op, uint32_t memory, uintptr_t address,
                                  struct monk_value actual, monk_prov location,
                                  monk_prov *result_tag) {
    size_t index = events++;
    if (op > 1) monk_world_error("unknown volatile operation");
    FILE *out = output();
    if (op) grant(actual);
    fprintf(out, "%s %zu %" PRIu32 " %" PRIxPTR,
            op ? "store" : "load", index, memory, address);
    projection(out, location, memory, address);
    fputc('\n', out);
    value('A', actual);
    monk_world_see(report);
    finish(index, 0, op ? NULL : &actual, op ? 0 : 1);
    if (result_tag && !op) *result_tag = actual.provenance;
    return actual.bits;
}

monk_bits monk_world_access(unsigned op, uint32_t memory, uintptr_t address, struct monk_value actual) {
    return monk_world_proven_access(op, memory, address, actual, 0, NULL);
}
