#!/usr/bin/env bash
# Checks koan-ref run --world on calls to external declarations with a
# marked place (pmatos/monk#53, stage 5; docs/decisions/semantics-m1-call-frame.md).
# check-koan-ref.sh test calls it with the koan-ref that it builds:
# scripts/check-koan-ref-places.sh KOAN_REF. Such a call runs in a frame of
# its own, as the spec's Func.extCallAwait says (Q2 A): a byval argument
# reaches the world as a pointer to a fresh copy, which the frame frees when
# the call returns; an sret result's slot is made in the caller's frame and
# handed to the world ahead of the arguments, the world fills it by its
# actions and answers no value for it, and the call's result points at it.
set -euo pipefail

if [[ $# -ne 1 ]]; then
    echo "Usage: $0 KOAN_REF" >&2
    exit 2
fi
koan_ref=$1

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
cd "$repo_root"

# koan-ref runs code from this repository; keep CI tokens away.
unset GH_TOKEN GITHUB_TOKEN

status=0
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# runs STATUS OUTPUT ARGS...: koan-ref run ARGS... exits with STATUS and
# prints OUTPUT, a JSON result on standard output or a message on
# standard error, and nothing on the other stream.
runs() {
    local want_rc=$1 want=$2 rc=0 out err want_out want_err
    shift 2
    out=$("$koan_ref" run "$@" 2>"$tmp/run.err") || rc=$?
    err=$(<"$tmp/run.err")
    if [[ $want == "{"* ]]; then
        want_out=$want want_err=''
    else
        want_out='' want_err=$want
    fi
    if [[ $rc -ne $want_rc || $out != "$want_out" || $err != "$want_err" ]]; then
        echo "koan-ref run $* exits with $rc, prints '$out' and '$err' on standard" \
            "error; expected $want_rc, '$want_out' and '$want_err'" >&2
        return 1
    fi
}

cat >"$tmp/places.koan" <<'KOAN'
aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

extern @c_sum(%p: ptr byval(@pair)) -> i64 {
}

extern nocallback @c_make(%x: i64) -> ptr sret(@pair) {
}

func @send() -> i64 {
^entry:
  %p: ptr = alloca stack i64 2 @0
  %a: i64 = const 3 @0
  store nonatomic %a, %p @0
  %e: i64 = const 8 @0
  %q: ptr = ptradd %p, %e @0
  %b: i64 = const 4 @0
  store nonatomic %b, %q @0
  %s: i64 = call @c_sum %p @0
  ret %s @0
}

func @get() -> i64 {
^entry:
  %x: i64 = const 5 @0
  %p: ptr = call @c_make %x @0
  %v: i64 = load nonatomic %p @0
  ret %v @0
}

func export @cb() -> i64 {
^entry:
  %z: i64 = const 0 @0
  ret %z @0
}

locs {
  @0 = unknown
}
KOAN
# Global-free @send, @get, @c_sum, @c_make and @cb occupy function IDs 0
# through 4, so @send's alloca is allocation 5 and the copy allocation 6.
# The world sees the copy's units, not the caller's allocation, and the copy
# is freed when the call returns.
printf 'answer 7\n' >"$tmp/sum.world"
units='"0x3","0x0","0x0","0x0","0x0","0x0","0x0","0x0","0x4","0x0","0x0","0x0","0x0","0x0","0x0","0x0"'
sum_event="\"event\":{\"kind\":\"call\",\"callee\":\"c_sum\",\"args\":[{\"type\":\"ptr\",\"value\":\"ptr(0, 0)\"}],\"seen\":[[$units]]}"
sum_answer='"answer":{"values":[{"type":"i64","value":"7"}],"actions":[]}'
copy='"escaped":[{"memory":0,"alloc":6}],"memory":[{"memory":0,"alloc":6,"kind":"stack","align":8,"size":16,"live":false}]'
sum="\"kind\":\"return\",\"values\":[\"7\"],\"trace\":[{$sum_event,$sum_answer}],$copy"
args=(--world "$tmp/sum.world" "$tmp/places.koan" @send)
runs 0 "{$sum,\"choices\":0}" "${args[@]}" || status=1
runs 0 "{\"kind\":\"outcomes\",\"choices\":0,\"outcomes\":[{$sum}]}" --exhaustive "${args[@]}" || status=1

# The sret slot (allocation 5, made in @get's frame) is the world's first
# argument and its first escaped handle; the world stores 42 into it and
# answers no value, and @get loads 42 through the call's result.
poison=$(printf '"poison",%.0s' {1..16})
make_event="\"event\":{\"kind\":\"call\",\"callee\":\"c_make\",\"args\":[{\"type\":\"ptr\",\"value\":\"ptr(0, 0)\"},{\"type\":\"i64\",\"value\":\"5\"}],\"seen\":[[${poison%,}]]}"
slot='"escaped":[{"memory":0,"alloc":5}],"memory":[{"memory":0,"alloc":5,"kind":"stack","align":8,"size":16,"live":false}]'
printf 'answer\nstore 0 0 0x2a 0x00 0x00 0x00 0x00 0x00 0x00 0x00\n' >"$tmp/make.world"
filled='"answer":{"values":[],"actions":[{"kind":"store","handle":0,"offset":0,"units":["0x2a","0x0","0x0","0x0","0x0","0x0","0x0","0x0"]}]}'
runs 0 "{\"kind\":\"return\",\"values\":[\"42\"],\"trace\":[{$make_event,$filled}],$slot,\"choices\":0}" \
    --world "$tmp/make.world" "$tmp/places.koan" @get || status=1
# A world that leaves the slot alone leaves its units poison.
printf 'answer\n' >"$tmp/empty.world"
runs 0 "{\"kind\":\"return\",\"values\":[\"poison\"],\"trace\":[{$make_event,\"answer\":{\"values\":[],\"actions\":[]}}],$slot,\"choices\":0}" \
    --world "$tmp/empty.world" "$tmp/places.koan" @get || status=1
# The world gives no value for an sret result.
printf 'answer 9\n' >"$tmp/value.world"
bad="koan-ref: @get: the world's script does not fit the run: "
runs 2 "${bad}in the answer for @c_make: the line gives 1 values for 0 types" \
    --world "$tmp/value.world" "$tmp/places.koan" @get || status=1
# The nocallback promise of an sret declaration holds, though the world is
# asked for none of its result types.
printf 'callback @cb\n' >"$tmp/callback.world"
attempt='"callbacks":[{"callee":"cb","args":[],"actions":[],"trace":[]}]'
runs 0 "{\"kind\":\"ub\",\"reason\":\"external declaration @c_make promised nocallback\",\"trace\":[{$make_event,$attempt}],\"choices\":0}" \
    --world "$tmp/callback.world" "$tmp/places.koan" @get || status=1

# A call to a variadic declaration marks an extra operand byval(i, @L)
# (stage 7b): the operand passes as a byval parameter does, through a fresh
# copy in the call's frame. @vsend, @vplain and @c_show occupy function IDs
# 0 through 2, so @vsend's alloca is allocation 3 and the copy allocation 4.
cat >"$tmp/variadic.koan" <<'KOAN'
aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

extern @c_show(%n: i64, ...) -> i64 {
}

func @vsend() -> i64 {
^entry:
  %p: ptr = alloca stack i64 2 @0
  %a: i64 = const 3 @0
  store nonatomic %a, %p @0
  %e: i64 = const 8 @0
  %q: ptr = ptradd %p, %e @0
  %b: i64 = const 4 @0
  store nonatomic %b, %q @0
  %n: i64 = const 1 @0
  %s: i64 = call @c_show byval(1, @pair) %n, %p @0
  ret %s @0
}

func @vplain() -> i64 {
^entry:
  %p: ptr = alloca stack i64 2 @0
  %n: i64 = const 1 @0
  %s: i64 = call @c_show %n, %p @0
  ret %s @0
}

locs {
  @0 = unknown
}
KOAN
show_args='"args":[{"type":"i64","value":"1"},{"type":"ptr","value":"ptr(0, 0)"}]'
show_answer='"answer":{"values":[{"type":"i64","value":"7"}],"actions":[]}'
show_event="\"event\":{\"kind\":\"call\",\"callee\":\"c_show\",$show_args,\"seen\":[[$units]]}"
show_copy='"escaped":[{"memory":0,"alloc":4}],"memory":[{"memory":0,"alloc":4,"kind":"stack","align":8,"size":16,"live":false}]'
runs 0 "{\"kind\":\"return\",\"values\":[\"7\"],\"trace\":[{$show_event,$show_answer}],$show_copy,\"choices\":0}" \
    --world "$tmp/sum.world" "$tmp/variadic.koan" @vsend || status=1
# Unmarked, the same operand is the caller's own allocation, which escapes.
plain_event="\"event\":{\"kind\":\"call\",\"callee\":\"c_show\",$show_args,\"seen\":[[${poison%,}]]}"
plain_alloc='"escaped":[{"memory":0,"alloc":3}],"memory":[{"memory":0,"alloc":3,"kind":"stack","align":8,"size":16,"live":false}]'
runs 0 "{\"kind\":\"return\",\"values\":[\"7\"],\"trace\":[{$plain_event,$show_answer}],$plain_alloc,\"choices\":0}" \
    --world "$tmp/sum.world" "$tmp/variadic.koan" @vplain || status=1
exit "$status"
