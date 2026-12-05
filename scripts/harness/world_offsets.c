#include "world_offsets.h"
#include "world_observer.h"
#include <stdlib.h>

static char *space(size_t n) {
    char *s = malloc(n);
    if (!s) monk_world_error("cannot retain exact pointer offset");
    return s;
}

static char *digits(unsigned __int128 value) {
    char work[40], *end = work + sizeof work;
    *--end = 0;
    do {
        *--end = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    char *s = space(strlen(end) + 1);
    return strcpy(s, end);
}

char *monk_offset_u64(uint64_t value) { return digits(value); }

uintptr_t monk_offset_bits(const char *s) {
    int neg = *s == '-';
    if (neg) ++s;
    if (!*s) monk_world_error("missing pointer offset");
    uintptr_t n = 0;
    do {
        if (*s < '0' || *s > '9') monk_world_error("invalid pointer offset");
        n = n * 10 + (unsigned)(*s++ - '0');
    } while (*s);
    return neg ? 0 - n : n;
}

static char *finish(char *s, size_t at, int neg) {
    while (s[at] == '0' && s[at + 1]) ++at;
    if (neg && s[at] != '0') s[--at] = '-';
    memmove(s, s + at, strlen(s + at) + 1);
    return s;
}

/* Signed decimal addition. The longer magnitude is the minuend when the
 * operands differ in sign. Each digit operation then fits in an int. */
static char *sum(const char *a, int neg_a, const char *b, int neg_b) {
    size_t i = strlen(a), j = strlen(b);
    if (i < j || (i == j && strcmp(a, b) < 0))
        return sum(b, neg_b, a, neg_a);
    if (i > SIZE_MAX - 3) monk_world_error("pointer offset is too long");
    char *s = space(i + 3);
    size_t at = i + 2;
    s[at] = 0;
    int carry = 0;
    while (i) {
        int n = (a[--i] - '0') + carry;
        if (j) n += (neg_a == neg_b ? 1 : -1) * (b[--j] - '0');
        carry = n < 0 ? -1 : n / 10;
        s[--at] = (char)('0' + n - 10 * carry);
    }
    if (carry) s[--at] = (char)('0' + carry);
    return finish(s, at, neg_a);
}

char *monk_offset_add(const char *origin, const struct monk_delta *d) {
    if (!d || d->width > 128) monk_world_error("invalid pointer index width");
    if (d->width == 0) {
        if (d->index_lo || d->index_hi) monk_world_error("unexpected index in fixed field address");
        char *fixed = digits(d->fixed);
        char *result = sum(origin + (*origin == '-'), *origin == '-', fixed, 0);
        free(fixed);
        return result;
    }
    unsigned __int128 index = ((unsigned __int128)d->index_hi << 64) | d->index_lo;
    unsigned __int128 mask = ~(unsigned __int128)0 >> (128 - d->width);
    index &= mask;
    int neg = (int)(index >> (d->width - 1));
    char *raw = digits(neg ? (0 - index) & mask : index);
    size_t i = strlen(raw), at = i + 21;
    char *product = space(at + 1);
    product[at] = 0;
    unsigned __int128 carry = 0;
    while (i || carry) {
        if (i) carry += (unsigned __int128)(raw[--i] - '0') * d->stride;
        product[--at] = (char)('0' + carry % 10);
        carry /= 10;
    }
    free(raw);
    finish(product, at, 0);
    char *fixed = digits(d->fixed);
    char *delta = sum(product, neg, fixed, 0);
    char *result = sum(origin + (*origin == '-'), *origin == '-',
                       delta + (*delta == '-'), *delta == '-');
    free(product);
    free(fixed);
    free(delta);
    return result;
}
