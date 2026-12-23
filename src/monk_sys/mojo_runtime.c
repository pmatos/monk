/*
 * The functions of Mojo's runtime that a Mojo-built monk calls, so that
 * monk runs without the Mojo install (pmatos/monk#5).
 *
 * The Mojo compiler links every program against libKGENCompilerRTShared.so,
 * which it finds through an absolute run path into the Mojo install, and
 * which pulls in three more of Mojo's libraries and libstdc++. monk and its
 * example programs call 12 of its functions. scripts/build-monk.sh compiles
 * a program to an object file, links it with this file and libc only, and
 * fails when the object calls a runtime function that this file does not
 * define, as a new Mojo build may.
 *
 * Mojo documents no ABI for its runtime. Each signature below is read from
 * the calls that the pinned compiler emits, in the disassembly of monk's
 * object file, and a Mojo bump checks them again: every hook that runs monk
 * or an example builds it through scripts/build-monk.sh.
 *
 * Behaviour that differs from Mojo's runtime:
 *   - No stack trace. Mojo's runtime prints one on a fault signal, and on
 *     error when MOJO_ENABLE_STACK_TRACE_ON_ERROR is set. Here a fault
 *     kills monk with its signal, as it killed funk, and an error carries
 *     no trace.
 *   - The CPU device is a token. Mojo's runtime starts a thread pool for
 *     parallel work at startup. monk runs no parallel work, and any use of
 *     the pool would call runtime functions that this file leaves out, which
 *     fails the build.
 *
 * monk is single-threaded, so the state below takes no lock.
 */

/* posix_memalign is POSIX, not C11. */
#define _POSIX_C_SOURCE 200112L

#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Memory. Every Mojo allocation comes here, with a power-of-two alignment.
 * posix_memalign needs a multiple of the pointer size. A null result makes
 * the standard library abort with its own message. */
void *KGEN_CompilerRT_AlignedAlloc(size_t alignment, size_t size) {
    void *p = NULL;
    if (alignment < sizeof(void *))
        alignment = sizeof(void *);
    if (posix_memalign(&p, alignment, size ? size : 1) != 0)
        return NULL;
    return p;
}

void KGEN_CompilerRT_AlignedFree(void *p) { free(p); }

/* The command line. The standard library's argv() reads it as a span of
 * StaticString, each a pointer and a length, so SetArgV builds that array
 * once from main's arguments. */
struct static_string {
    const char *data;
    int64_t length;
};

struct argv_span {
    struct static_string *data;
    int64_t length;
};

static struct argv_span arguments;

void KGEN_CompilerRT_SetArgV(int argc, char **argv) {
    struct static_string *a = malloc(sizeof *a * (size_t)(argc > 0 ? argc : 1));
    if (a == NULL) {
        fputs("monk: out of memory reading the command line\n", stderr);
        exit(2);
    }
    for (int i = 0; i < argc; i++) {
        a[i].data = argv[i];
        a[i].length = (int64_t)strlen(argv[i]);
    }
    arguments.data = a;
    arguments.length = argc;
}

void KGEN_CompilerRT_GetArgV(struct argv_span *out) { *out = arguments; }

/* Named globals of the standard library: the first call under a name runs
 * init and keeps what it returns, and later calls get the same value. When
 * main returns, the compiler's code calls DestroyGlobals, which runs each
 * global's destroy on its value, the last created first. A program that
 * calls exit, as monk does, ends without it, as with Mojo's runtime. */
struct global {
    struct global *next;
    const char *name;
    size_t name_length;
    void *value;
    void (*destroy)(void *);
};

static struct global *globals;

void KGEN_CompilerRT_DestroyGlobals(void) {
    while (globals != NULL) {
        struct global *g = globals;
        globals = g->next;
        if (g->destroy != NULL)
            g->destroy(g->value);
        free(g);
    }
}

void *KGEN_CompilerRT_GetOrCreateGlobal(const char *name, size_t name_length,
                                        void *(*init)(void),
                                        void (*destroy)(void *)) {
    for (struct global *g = globals; g != NULL; g = g->next)
        if (g->name_length == name_length &&
            memcmp(g->name, name, name_length) == 0)
            return g->value;
    struct global *g = malloc(sizeof *g);
    if (g == NULL) {
        fputs("monk: out of memory creating a global\n", stderr);
        exit(2);
    }
    g->name = name;
    g->name_length = name_length;
    g->value = init != NULL ? init() : NULL;
    g->destroy = destroy;
    g->next = globals;
    globals = g;
    return g->value;
}

/* The CPU device. main asks for the current one and, finding none, creates
 * the global runtime, which creates the device. */
static char cpu_device_token;
static void *cpu_device;

void *KGEN_CompilerRT_AsyncRT_GetCurrentCPUDevice(void) { return cpu_device; }

void *KGEN_CompilerRT_AsyncRT_GetOrCreateCPUDevice(void) {
    cpu_device = &cpu_device_token;
    return cpu_device;
}

void KGEN_CompilerRT_AsyncRT_ReleaseCPUDevice(void *device) {
    (void)device;
    cpu_device = NULL;
}

/* Stack traces: none, as the comment at the top says. GetStackTrace returns
 * 0 for "no trace collected", and leaves *out as the caller set it. */
void KGEN_CompilerRT_PrintStackTraceOnFault(void) {}

int64_t KGEN_CompilerRT_GetStackTrace(void **out, int64_t depth) {
    (void)out;
    (void)depth;
    return 0;
}

/* The standard library's _printf, which its abort messages use, formats
 * through this onto a stream that it opened on a descriptor. */
int KGEN_CompilerRT_fprintf(FILE *stream, const char *format, ...) {
    va_list args;
    va_start(args, format);
    int n = vfprintf(stream, format, args);
    va_end(args);
    return n;
}
