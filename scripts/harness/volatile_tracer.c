/* Watch the real moves of a scripted build's volatile accesses.
 *
 * usage: volatile_tracer EVIDENCE SITES -- PROGRAM [ARG...]
 *
 * Each line of SITES describes one labelled site of the non-PIE PROGRAM:
 *   FUNCTION INDEX BEGIN END ACCESS
 * BEGIN and END are the hexadecimal addresses of its ELF labels, and ACCESS
 * is 256 * write + bytes. The tracer runs PROGRAM as its ptrace child, with
 * an int3 at every label. At BEGIN, %rcx holds the target address, and the
 * tracer arms 8-byte aligned debug register watches over the accessed bytes:
 * write watches for a store, read/write watches for a load. At most three
 * registers cover an unaligned 16-byte access. A data watch traps after the
 * instruction, so each trap's %rip lies in (BEGIN, END]. At END it disarms
 * them. EVIDENCE receives, in execution order:
 *   site FUNCTION INDEX ADDRESS     on reaching BEGIN
 *   move RIP                        for each trapping instruction
 *   end FUNCTION INDEX              on reaching END
 * The tracer exits as PROGRAM does. It exits with 125 when tracing fails. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#define MAX_SITES 4096

struct site {
    uint64_t function, index, begin, end;
    unsigned write, bytes;
};

struct point {
    uint64_t address;
    unsigned char byte;
};

static struct site sites[MAX_SITES];
static size_t nsites;
static struct point points[2 * MAX_SITES];
static size_t npoints;
static pid_t child;
static FILE *evidence;
static const struct site *active;
static unsigned armed;

static void fail(const char *what) {
    fprintf(stderr, "volatile tracer: %s: %s\n", what, errno ? strerror(errno) : "invalid");
    if (child > 0) kill(child, SIGKILL);
    exit(125);
}

static long dr_offset(int n) { return (long)offsetof(struct user, u_debugreg) + n * 8L; }

static void set_dr(int n, uint64_t value) {
    if (ptrace(PTRACE_POKEUSER, child, dr_offset(n), value) < 0) fail("cannot set a debug register");
}

/* Read DR6 and clear it, so that the next stop reports only its own traps. */
static uint64_t take_dr6(void) {
    errno = 0;
    long value = ptrace(PTRACE_PEEKUSER, child, dr_offset(6), 0);
    if (errno) fail("cannot read DR6");
    set_dr(6, 0);
    return (uint64_t)value;
}

/* Replace one byte of text, so that neighbouring breakpoints survive. */
static unsigned char put_byte(uint64_t address, unsigned char byte) {
    errno = 0;
    long word = ptrace(PTRACE_PEEKTEXT, child, address, 0);
    if (errno) fail("cannot read program text");
    if (ptrace(PTRACE_POKETEXT, child, address, (word & ~0xffL) | byte) < 0)
        fail("cannot write program text");
    return (unsigned char)word;
}

static void insert(uint64_t address) {
    for (size_t i = 0; i < npoints; i++)
        if (points[i].address == address) return;
    points[npoints].address = address;
    points[npoints++].byte = put_byte(address, 0xcc);
}

static const struct point *point_at(uint64_t address) {
    for (size_t i = 0; i < npoints; i++)
        if (points[i].address == address) return &points[i];
    return NULL;
}

static void arm(const struct site *s, uint64_t address) {
    uint64_t first = address & ~7ULL, last = (address + s->bytes - 1) & ~7ULL;
    uint64_t dr7 = 0;
    unsigned n = 0;
    for (uint64_t q = first; q <= last; q += 8, n++) {
        set_dr((int)n, q);
        /* Local enable; R/W 01 is write, 11 is read or write; LEN 10 is 8 bytes. */
        dr7 |= 1ULL << (2 * n);
        dr7 |= (uint64_t)(s->write ? 1 : 3) << (16 + 4 * n);
        dr7 |= 2ULL << (18 + 4 * n);
    }
    set_dr(7, dr7);
    armed = n;
    active = s;
    fprintf(evidence, "site %" PRIu64 " %" PRIu64 " %" PRIx64 "\n", s->function, s->index, address);
}

static void finish(const struct site *s) {
    fprintf(evidence, "end %" PRIu64 " %" PRIu64 "\n", s->function, s->index);
}

static void disarm(void) {
    set_dr(7, 0);
    armed = 0;
    finish(active);
    active = NULL;
}

static int ours(uint64_t dr6) { return armed && (dr6 & ((1u << armed) - 1)); }

static void record(uint64_t rip) {
    if (rip <= active->begin || rip > active->end) {
        errno = 0;
        fail("a watched move lies outside its site");
    }
    fprintf(evidence, "move %" PRIx64 "\n", rip);
}

/* The labels at PC: the active site ends, empty sites pass, one site begins. */
static void labels(uint64_t pc, uint64_t rcx) {
    if (active && active->end == pc) disarm();
    for (size_t i = 0; i < nsites; i++)
        if (sites[i].begin == pc && sites[i].end == pc) {
            fprintf(evidence, "site %" PRIu64 " %" PRIu64 " %" PRIx64 "\n", sites[i].function,
                    sites[i].index, rcx);
            finish(&sites[i]);
        }
    for (size_t i = 0; i < nsites; i++)
        if (sites[i].begin == pc && sites[i].end != pc) {
            /* A move that faulted runs again once its handler returns. */
            if (active == &sites[i]) continue;
            errno = 0;
            if (active) fail("a volatile site begins inside another");
            arm(&sites[i], rcx);
        }
}

static void read_sites(const char *path) {
    FILE *in = fopen(path, "r");
    if (!in) fail("cannot open the sites");
    unsigned access;
    struct site next;
    while (fscanf(in, "%" SCNu64 " %" SCNu64 " %" SCNx64 " %" SCNx64 " %u", &next.function,
                  &next.index, &next.begin, &next.end, &access) == 5) {
        next.write = access >> 8;
        next.bytes = access & 0xff;
        errno = 0;
        if (next.write > 1 || next.bytes == 0 || next.bytes > 16 || next.end < next.begin)
            fail("a site is malformed");
        if (nsites == MAX_SITES) fail("too many sites");
        sites[nsites++] = next;
    }
    errno = 0;
    if (!feof(in)) fail("a site is malformed");
    fclose(in);
}

static void start(char **argv) {
    child = fork();
    if (child < 0) fail("cannot fork");
    if (child == 0) {
        if (ptrace(PTRACE_TRACEME, 0, 0, 0) < 0) _exit(125);
        raise(SIGSTOP);
        execvp(argv[0], argv);
        _exit(127);
    }
    int status;
    if (waitpid(child, &status, 0) < 0 || !WIFSTOPPED(status)) fail("the program did not stop");
    if (ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_EXITKILL | PTRACE_O_TRACEEXEC) < 0)
        fail("cannot set ptrace options");
    if (ptrace(PTRACE_CONT, child, 0, 0) < 0) fail("cannot continue");
    if (waitpid(child, &status, 0) < 0) fail("cannot wait");
    if (WIFEXITED(status)) exit(WEXITSTATUS(status));
    if (status >> 8 != (SIGTRAP | PTRACE_EVENT_EXEC << 8)) fail("the program did not start");
}

static void stop_as(int status) {
    fflush(evidence);
    if (WIFEXITED(status)) exit(WEXITSTATUS(status));
    signal(WTERMSIG(status), SIG_DFL);
    struct rlimit none = {0, 0};
    setrlimit(RLIMIT_CORE, &none);
    raise(WTERMSIG(status));
    exit(128 + WTERMSIG(status));
}

int main(int argc, char **argv) {
    if (argc < 5 || strcmp(argv[3], "--") != 0) {
        fprintf(stderr, "usage: volatile_tracer EVIDENCE SITES -- PROGRAM [ARG...]\n");
        return 125;
    }
    read_sites(argv[2]);
    if (!(evidence = fopen(argv[1], "w"))) fail("cannot open the evidence");
    start(argv + 4);
    for (size_t i = 0; i < nsites; i++) {
        insert(sites[i].begin);
        insert(sites[i].end);
    }
    int status, deliver = 0;
    /* A signal that stops the step at a label runs its handler, which returns
     * to the label, so the int3 there fires again for the same arrival. */
    uint64_t replay = 0;
    for (;;) {
        if (ptrace(PTRACE_CONT, child, 0, deliver) < 0) fail("cannot continue");
        deliver = 0;
        if (waitpid(child, &status, 0) < 0) fail("cannot wait");
        if (!WIFSTOPPED(status)) stop_as(status);
        if (WSTOPSIG(status) != SIGTRAP) {
            deliver = WSTOPSIG(status);
            continue;
        }
        struct user_regs_struct regs;
        if (ptrace(PTRACE_GETREGS, child, 0, &regs) < 0) fail("cannot read registers");
        uint64_t dr6 = take_dr6();
        if (ours(dr6)) {
            record(regs.rip);
            continue;
        }
        const struct point *p = point_at(regs.rip - 1);
        siginfo_t info;
        if (ptrace(PTRACE_GETSIGINFO, child, 0, &info) < 0) fail("cannot read the signal");
        if (!p || info.si_code != SI_KERNEL) {
            deliver = SIGTRAP;
            continue;
        }
        uint64_t pc = p->address;
        if (pc != replay) labels(pc, regs.rcx);
        replay = 0;
        /* Run the original instruction once, then restore the breakpoint. */
        regs.rip = pc;
        if (ptrace(PTRACE_SETREGS, child, 0, &regs) < 0) fail("cannot set registers");
        put_byte(pc, p->byte);
        if (ptrace(PTRACE_SINGLESTEP, child, 0, 0) < 0) fail("cannot step");
        if (waitpid(child, &status, 0) < 0) fail("cannot wait");
        if (!WIFSTOPPED(status)) stop_as(status);
        if (WSTOPSIG(status) != SIGTRAP) {
            deliver = WSTOPSIG(status);
            struct user_regs_struct now;
            if (ptrace(PTRACE_GETREGS, child, 0, &now) < 0) fail("cannot read registers");
            if (now.rip == pc) replay = pc;
        }
        dr6 = take_dr6();
        if (ours(dr6)) {
            if (ptrace(PTRACE_GETREGS, child, 0, &regs) < 0) fail("cannot read registers");
            record(regs.rip);
        }
        put_byte(pc, 0xcc);
    }
}
