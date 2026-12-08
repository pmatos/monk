#!/usr/bin/env bash
# Checks koan-ref run --world (docs/decisions/koan-ref-run-end.md).
# check-koan-ref.sh test calls it with the koan-ref that it builds:
# scripts/check-koan-ref-world.sh KOAN_REF. With a scripted world, koan-ref run
# reports the trace of each path and, at a return, what escaped and the
# memory that an observer reaches: the allocation that a returned pointer
# points into, and those that its units point into, but not a stack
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
c=tests/koan/canonical
: >"$tmp/none.world"
printf '# This script answers no event.\n\n' >"$tmp/quiet.world"
printf 'answer 5\nstore 0 0 0x07\n' >"$tmp/one.world"
printf 'answer\nfree x\n' >"$tmp/bad.world"
printf '# CRLF line ends and tabs read as LF and spaces.\r\n\t\r\n' >"$tmp/crlf.world"
w="--world $tmp/none.world"
end='"trace":[],"escaped":[],"memory":[]'
# A run with no pointer: what koan-ref run reports, with an empty trace and no
# memory, in every mode.
# shellcheck disable=SC2086 # $w is two words.
runs 0 "{\"kind\":\"return\",\"values\":[\"6\"],$end,\"choices\":0}" $w $c/add.koan @add3 1 2 3 ||
    status=1
for quiet in quiet crlf; do
    runs 0 "{\"kind\":\"return\",\"values\":[\"6\"],$end,\"choices\":0}" \
        --world "$tmp/$quiet.world" $c/add.koan @add3 1 2 3 || status=1
done
# shellcheck disable=SC2086
runs 0 "{\"kind\":\"outcomes\",\"choices\":0,\"outcomes\":[{\"kind\":\"return\",\"values\":[\"poison\"],$end}]}" \
    $w --exhaustive $c/add.koan @double poison || status=1
# shellcheck disable=SC2086
runs 0 "{\"kind\":\"return\",\"values\":[\"-10\"],$end,\"choices\":0,\"sequence\":[]}" \
    $w --seed 7 $c/add.koan @double -5 || status=1
# Only the nested function's own table supplies its exported symbols. The two
# tables use the same quoted name with different contents. Neither private
# byte is a root and neither export consumes a world handle.
cat >"$tmp/exports.koan" <<'KOAN'
global @"a b"() size(1) align(1) export units(9) {
}
global @private() size(1) align(1) {
}
module @dev() {
  global @private() size(1) align(1) {
  }
  global @"a b"() size(1) align(1) export units(7) {
  }
  func @get() {
  ^entry:
    ret @0
  }
}
locs {
  @0 = unknown
}
KOAN
runs 0 '{"kind":"return","values":[],"trace":[],"escaped":[],"globals":[{"name":"@\"a b\"","memory":0,"alloc":1}],"memory":[{"memory":0,"alloc":1,"kind":"global","align":1,"size":1,"live":true,"units":["0x07"]}],"choices":0}' \
    --world "$tmp/none.world" "$tmp/exports.koan" @dev::@get || status=1
# The work-group allocations that a kernel returns pointers into outlive the
# call, and an observer reaches them; a stack allocation is freed at the
# return, so a pointer into it is dangling and reaches nothing.
poisons=$(printf '"poison",%.0s' $(seq 16))
block='"kind":"global","align":4,"size":16,"live":true,"units":['"${poisons%,}"']'
# shellcheck disable=SC2086
runs 0 "{\"kind\":\"return\",\"values\":[\"ptr(0, 0)\",\"ptr(1, 0)\"],\"trace\":[],\"escaped\":[],\"memory\":[{\"memory\":3,\"alloc\":0,$block},{\"memory\":3,\"alloc\":1,$block}],\"choices\":0}" \
    $w $c/gpu-work-group.koan @dev::@twice || status=1
# shellcheck disable=SC2086
runs 0 "{\"kind\":\"return\",\"values\":[\"ptr(0, 0)\",\"ptr(1, 0)\"],\"trace\":[],\"escaped\":[],\"memory\":[{\"memory\":3,\"alloc\":0,\"kind\":\"global\",\"align\":2,\"size\":2,\"live\":true,\"units\":[\"poison\",\"poison\"]}],\"choices\":0}" \
    $w $c/gpu-work-group.koan @dev::@both || status=1
# UB keeps the trace before it.
# shellcheck disable=SC2086
runs 0 '{"kind":"ub","reason":"a misaligned access","trace":[],"choices":0}' \
    $w $c/gpu-work-group.koan @dev::@misaligned || status=1
# A script that answers an event cannot fit a run of add3, and a
# script that does not read is an error.
printf 'answer\t5\r\nstore 0 0 0x07\r\n' >"$tmp/crlf-one.world"
for one in one crlf-one; do
    runs 2 'koan-ref: @add3: the world'"'"'s script does not fit the run: the run takes no response, and the script answers 1' \
        --world "$tmp/$one.world" $c/add.koan @add3 1 2 3 || status=1
done
runs 2 "koan-ref: $tmp/bad.world: line 2: free x is not an answer, a callback or an action of the world" \
    --world "$tmp/bad.world" $c/add.koan @add3 1 2 3 || status=1
rc=0
"$koan_ref" run --world "$tmp/missing.world" $c/add.koan @add3 1 2 3 >"$tmp/run.out" 2>"$tmp/run.err" ||
    rc=$?
if [[ $rc -ne 2 || -s "$tmp/run.out" || $(<"$tmp/run.err") != "koan-ref: cannot read $tmp/missing.world: "* ]]; then
    echo "koan-ref run --world with a missing script exits with $rc, not 2 with an I/O error" >&2
    status=1
fi
# A declaration uses the world-free UB rule only when --world is absent.
world_free='{"kind":"ub","reason":"an external call has no meaning without a world","choices":0}'
runs 0 "$world_free" "$c/extern-calls.koan" @fixed_caller -1 || status=1
runs 0 "$world_free" "$c/extern-calls.koan" @prefix_only 3 || status=1
runs 0 "$world_free" "$c/extern-calls.koan" @extra 3 -1 || status=1
runs 0 "$world_free" "$c/extern-calls.koan" @no_args || status=1
runs 0 "$world_free" "$c/extern-calls.koan" @dev::@local 3 || status=1
# The first call creates the allocation behind handle 0, stores a byte,
# and returns an offset pointer. The second sees the new byte and frees it.
cat >"$tmp/heap.koan" <<'KOAN'
extern @malloc(%len: i32) -> ptr {
}
extern @free(%pointer: ptr) {
}
func @main() -> ptr {
^entry:
  %n: i32 = const 4 @0
  %p: ptr = call @malloc %n @0
  call @free %p @0
  ret %p @0
}
locs {
  @0 = unknown
}
KOAN
printf 'answer ptr(0, -3)\nalloc 0 4 2\nstore 0 0 0xda\nanswer\nfree 0\n' >"$tmp/heap.world"
malloc='{"event":{"kind":"call","callee":"malloc","args":[{"type":"i32","value":"4"}],"seen":[]},"answer":{"values":[{"type":"ptr","value":"ptr(0, -3)"}],"actions":[{"kind":"alloc","memory":0,"size":4,"align":4},{"kind":"store","handle":0,"offset":0,"units":["0xda"]}]}}'
free='{"event":{"kind":"call","callee":"free","args":[{"type":"ptr","value":"ptr(0, -3)"}],"seen":[["0xda","poison","poison","poison"]]},"answer":{"values":[],"actions":[{"kind":"free","handle":0}]}}'
acts="\"trace\":[$malloc,$free]"
# Global-free @main, @malloc and @free occupy function IDs 0 through 2.
heap='"escaped":[{"memory":0,"alloc":3}],"memory":[{"memory":0,"alloc":3,"kind":"heap","align":4,"size":4,"live":false}]'
ret="\"kind\":\"return\",\"values\":[\"ptr(3, -3)\"],$acts,$heap"
args=(--world "$tmp/heap.world" "$tmp/heap.koan" @main)
runs 0 "{$ret,\"choices\":0}" "${args[@]}" || status=1
runs 0 "{$ret,\"choices\":0,\"sequence\":[]}" --seed 23 "${args[@]}" || status=1
runs 0 "{\"kind\":\"outcomes\",\"choices\":0,\"outcomes\":[{$ret}]}" --exhaustive "${args[@]}" || status=1
runs 0 "{\"kind\":\"outcomes\",\"choices\":0,\"complete\":true,\"outcomes\":[{$ret}]}" \
    --exhaustive --nans 0x7fc00000 "${args[@]}" || status=1
head -3 "$tmp/heap.world" >"$tmp/first.world"
runs 0 "{\"kind\":\"fuel-exhausted\",\"trace\":[$malloc],\"choices\":0}" \
    --fuel 2 --world "$tmp/first.world" "$tmp/heap.koan" @main || status=1
sed 's/ret %p @0/ret @0/' "$tmp/heap.koan" >"$tmp/stuck.koan"
runs 1 "{\"kind\":\"stuck\",\"reason\":\"the function returns values of types other than its result types\",$acts,\"choices\":0}" \
    --world "$tmp/heap.world" "$tmp/stuck.koan" @main || status=1
sed 's/-3/0/g' "$tmp/heap.world" >"$tmp/freed.world"
sed 's/func @main() -> ptr/func @main() -> i8/;s/ret %p @0/%v: i8 = load nonatomic %p @0\n  ret %v @0/' \
    "$tmp/heap.koan" >"$tmp/freed.koan"
runs 0 "{\"kind\":\"ub\",\"reason\":\"an access to a freed allocation\",${acts//-3/0},\"choices\":0}" \
    --world "$tmp/freed.world" "$tmp/freed.koan" @main || status=1
bad="koan-ref: @main: the world's script does not fit the run: "
runs 2 "${bad}there is no answer for the call to @free" \
    --world "$tmp/first.world" "$tmp/heap.koan" @main || status=1
for action in '' 'alloc 1 4 2' 'free 0'; do
    printf 'answer ptr(0, 0)\n%s\n' "$action" >"$tmp/unavailable.world"
    runs 2 "${bad}@malloc's answer uses an unavailable handle or memory action" \
        --world "$tmp/unavailable.world" "$tmp/heap.koan" @main || status=1
done
printf 'answer 77\n' >"$tmp/type.world"
runs 2 "${bad}in the answer for @malloc: 77 is not a value of type ptr" \
    --world "$tmp/type.world" "$tmp/heap.koan" @main || status=1
cat "$tmp/heap.world" >"$tmp/extra.world"
printf 'answer\n' >>"$tmp/extra.world"
runs 2 "${bad}the run takes 2 responses, and the script answers 3" \
    --world "$tmp/extra.world" "$tmp/heap.koan" @main || status=1
# A quoted, exported callback takes the allocation made by its own request.
# The same world cursor answers its nested declaration and then the outer call.
cat >"$tmp/callbacks.koan" <<'KOAN'
extern @host() -> i8 {
}
extern @audit() -> i8 {
}
func export @"read again"(%p: ptr) -> i8 {
^entry:
  %v: i8 = load nonatomic %p @0
  %ignored: i8 = call @audit @0
  ret %v @0
}
func @main() -> i8 {
^entry:
  %result: i8 = call @host @0
  ret %result @0
}
locs {
  @0 = unknown
}
KOAN
cat >"$tmp/callbacks.world" <<'WORLD'
callback @"read again" ptr(0, 0)
alloc 0 1 0
store 0 0 0x7f
answer 9
answer 37
WORLD
call_event='"event":{"kind":"call","callee":"host","args":[],"seen":[]}'
callback='"callee":"read again","args":[{"type":"ptr","value":"ptr(0, 0)"}],"actions":[{"kind":"alloc","memory":0,"size":1,"align":1},{"kind":"store","handle":0,"offset":0,"units":["0x7f"]}]'
audit='{"event":{"kind":"call","callee":"audit","args":[],"seen":[["0x7f"]]},"answer":{"values":[{"type":"i8","value":"9"}],"actions":[]}}'
returned='"returned":{"values":[{"type":"i8","value":"127"}],"seen":[["0x7f"]]}'
outer_answer='"answer":{"values":[{"type":"i8","value":"37"}],"actions":[]}'
# Global-free @"read again", @main, @host and @audit occupy function IDs 0 through 3.
heap='"escaped":[{"memory":0,"alloc":4}],"memory":[{"memory":0,"alloc":4,"kind":"heap","align":1,"size":1,"live":true,"units":["0x7f"]}]'
trace="\"trace\":[{$call_event,\"callbacks\":[{$callback,\"trace\":[$audit],$returned}],$outer_answer}]"
result="\"kind\":\"return\",\"values\":[\"37\"],$trace,$heap"
args=(--world "$tmp/callbacks.world" "$tmp/callbacks.koan" @main)
runs 0 "{$result,\"choices\":0}" "${args[@]}" || status=1
runs 0 "{$result,\"choices\":0,\"sequence\":[]}" --seed 23 "${args[@]}" || status=1
runs 0 "{\"kind\":\"outcomes\",\"choices\":0,\"outcomes\":[{$result}]}" --exhaustive "${args[@]}" || status=1
runs 0 "{\"kind\":\"outcomes\",\"choices\":0,\"complete\":true,\"outcomes\":[{$result}]}" \
    --exhaustive --nans 0x7fc00000 "${args[@]}" || status=1
head -4 "$tmp/callbacks.world" >"$tmp/partial.world"
runs 0 "{\"kind\":\"fuel-exhausted\",\"trace\":[{$call_event,\"callbacks\":[{$callback,\"trace\":[$audit]}]}],\"choices\":0}" \
    --fuel 3 --world "$tmp/partial.world" "$tmp/callbacks.koan" @main || status=1
sed 's/func export/func/' "$tmp/callbacks.koan" >"$tmp/private.koan"
runs 2 "${bad}@read again is private and its address has not escaped" \
    --world "$tmp/callbacks.world" "$tmp/private.koan" @main || status=1
sed 's/ptr(0, 0)/ptr(none, 0)/' "$tmp/callbacks.world" >"$tmp/no-handle.world"
runs 2 "${bad}@read again's callback has an invalid argument, handle or action" \
    --world "$tmp/no-handle.world" "$tmp/callbacks.koan" @main || status=1
sed 's/extern @host/extern nocallback @host/' "$tmp/callbacks.koan" >"$tmp/promised.koan"
head -3 "$tmp/callbacks.world" >"$tmp/promised.world"
runs 0 "{\"kind\":\"ub\",\"reason\":\"external declaration @host promised nocallback\",\"trace\":[{$call_event,\"callbacks\":[{$callback,\"trace\":[]}]}],\"choices\":0}" \
    --world "$tmp/promised.world" "$tmp/promised.koan" @main || status=1
runs 0 '{"kind":"ub","reason":"an external call has no meaning without a world","choices":0}' \
    "$tmp/callbacks.koan" @main || status=1
# A line after the final answer is counted among the responses, callbacks included.
cp "$tmp/callbacks.world" "$tmp/callbacks-extra.world"
printf 'answer 1\n' >>"$tmp/callbacks-extra.world"
runs 2 "${bad}the run takes 3 responses, and the script answers 4" \
    --world "$tmp/callbacks-extra.world" "$tmp/callbacks.koan" @main || status=1
sed 's/ ptr(0, 0)$//' "$tmp/callbacks.world" >"$tmp/no-argument.world"
runs 2 "${bad}in the callback to @read again from @host: the line gives 0 values for 1 types" \
    --world "$tmp/no-argument.world" "$tmp/callbacks.koan" @main || status=1
# A private callback that never escaped misfits the script even under nocallback.
sed 's/func export/func/' "$tmp/promised.koan" >"$tmp/promised-private.koan"
runs 2 "${bad}@read again is private and its address has not escaped" \
    --world "$tmp/promised.world" "$tmp/promised-private.koan" @main || status=1

# Passing a private function to this declaration grants its callback address.
cat >"$tmp/escaped-cb.koan" <<'KOAN'
extern @host(%f: ptr) -> i8 {
}
func @cb() -> i8 {
^entry:
  %v: i8 = const 9 @0
  ret %v @0
}
func @main() -> i8 {
^entry:
  %p: ptr = funcaddr @cb @0
  %result: i8 = call @host %p @0
  ret %result @0
}
locs {
  @0 = unknown
}
KOAN
cat >"$tmp/escaped-cb.world" <<'WORLD'
callback @cb
answer 37
WORLD
private_event='"event":{"kind":"call","callee":"host","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]}'
private_return='"returned":{"values":[{"type":"i8","value":"9"}],"seen":[[]]}'
private_request='"callee":"cb","args":[],"actions":[],"trace":[]'
private_trace="\"trace\":[{$private_event,\"callbacks\":[{$private_request,$private_return}],$outer_answer}]"
fn_memory='"escaped":[{"memory":0,"alloc":0}],"memory":[{"memory":0,"alloc":0,"kind":"function","align":1,"size":0,"live":true,"units":[]}]'
runs 0 "{\"kind\":\"return\",\"values\":[\"37\"],$private_trace,$fn_memory,\"choices\":0}" \
    --world "$tmp/escaped-cb.world" "$tmp/escaped-cb.koan" @main || status=1
cat >"$tmp/callback-asm.koan" <<'KOAN'
extern @host() {
}
func export @cb() -> i8 {
^entry:
  %v: i8 = asm "host" "io" "" clobbers() effects(observable) @0
  ret %v @0
}
func @main() -> i8 {
^entry:
  call @host @0
  %v: i8 = const 1 @0
  ret %v @0
}
locs {
  @0 = unknown
}
KOAN
cat >"$tmp/callback-asm.world" <<'WORLD'
callback @cb
answer 7
answer
WORLD
callback_asm_out=
callback_asm_rc=0
callback_asm_out=$("$koan_ref" run --world "$tmp/callback-asm.world" \
    "$tmp/callback-asm.koan" @main 2>"$tmp/callback-asm.err") || callback_asm_rc=$?
callback_asm_err=$(<"$tmp/callback-asm.err")
if ! python3 - "$callback_asm_rc" "$callback_asm_err" "$callback_asm_out" <<'PY'
import json
import sys

rc, err, raw = sys.argv[1:]
assert rc == "0" and err == ""
result = json.loads(raw)
assert result["kind"] == "return"
assert result["values"] == ["1"]
assert result["escaped"] == [] and result["memory"] == []
assert result["choices"] == 0
event = result["trace"][0]
assert event["event"] == {"kind": "call", "callee": "host", "args": [], "seen": []}
assert event["answer"] == {"values": [], "actions": []}
callback = event["callbacks"][0]
assert callback["callee"] == "cb"
assert callback["args"] == [] and callback["actions"] == []
assert callback["returned"] == {"values": [{"type": "i8", "value": "7"}], "seen": []}
assembly = callback["trace"][0]
assert assembly["event"] == {
    "kind": "asm", "target": "host", "template": "io", "constraints": "",
    "clobbers": [], "effects": "effects(observable)", "results": ["i8"],
    "args": [], "reads": [],
}
assert assembly["answer"] == {
    "values": [{"type": "i8", "value": "7"}], "actions": []
}
PY
then
    echo "callback assembly world result did not match its structured oracle" >&2
    status=1
fi

# The memory an observer reaches is walked with no stack per allocation: a
# chain of 10,000 work-group allocations, each holding a pointer into the
# one before it, on a 256 KiB stack. The walk reaches them from the last.
# Memory 0 starts with @chain's own allocation (#48), so the work-group
# allocations take the ids from 1.
n=10000
{
    printf 'module @dev() {\n  dialects gpu\n\n  func @chain() -> ptr {\n  ^e:\n'
    printf '    %%p0: ptr = gpu.work_group_alloca ptr @0\n'
    for i in $(seq "$n"); do
        printf '    %%p%d: ptr = gpu.work_group_alloca ptr @0\n' "$i"
        printf '    store nonatomic %%p%d, %%p%d @0\n' "$((i - 1))" "$i"
    done
    printf '    ret %%p%d @0\n  }\n}\n\nlocs {\n  @0 = unknown\n}\n' "$n"
} >"$tmp/chain.koan"
{
    printf '{"kind":"return","values":["ptr(%d, 0)"],"trace":[],"escaped":[],"memory":[' "$((n + 1))"
    for i in $(seq "$((n + 1))" -1 2); do
        printf '{"memory":0,"alloc":%d,"kind":"global","align":8,"size":8,"live":true,"units":[' "$i"
        for k in 0 1 2 3 4 5 6; do printf '"frag(0, ptr(%d, 0), %d)",' "$((i - 1))" "$k"; done
        printf '"frag(0, ptr(%d, 0), 7)"]},' "$((i - 1))"
    done
    printf '{"memory":0,"alloc":1,"kind":"global","align":8,"size":8,"live":true,"units":['
    printf '"poison","poison","poison","poison","poison","poison","poison","poison"]}],"choices":0}'
} >"$tmp/chain.want"
# shellcheck disable=SC2086
(ulimit -c 0 && LEAN_STACK_SIZE_KB=256 runs 0 "$(<"$tmp/chain.want")" $w "$tmp/chain.koan" @dev::@chain) ||
    status=1
# A work-group allocation of 100,000 units is reported with no stack per
# unit, on a 256 KiB stack. It follows @wide's own allocation.
{
    printf 'module @dev() {\n  dialects gpu\n\n  func @wide() -> ptr {\n  ^e:\n'
    printf '    %%p: ptr = gpu.work_group_alloca i8 100000 @0\n    ret %%p @0\n  }\n}\n'
    printf '\nlocs {\n  @0 = unknown\n}\n'
} >"$tmp/wide.koan"
units=$(printf '"poison",%.0s' $(seq 100000))
wide='{"kind":"return","values":["ptr(1, 0)"],"trace":[],"escaped":[],"memory":[{"memory":0,"alloc":1,"kind":"global","align":1,"size":100000,"live":true,"units":['"${units%,}"']}],"choices":0}'
# shellcheck disable=SC2086
(ulimit -c 0 && LEAN_STACK_SIZE_KB=256 runs 0 "$wide" $w "$tmp/wide.koan" @dev::@wide) || status=1
# Each traversal uses its existing tail-recursive choice walker for a world
# tree as well. A deep prefix exceeds the budget before its second branch.
{
    printf 'func @f(%%p: i1) -> i1 {\n^entry:\n'
    for i in $(seq 1 12000); do printf '  %%v%d: i1 = freeze %%p @0\n' "$i"; done
    printf '  ret %%v12000 @0\n}\nlocs {\n  @0 = unknown\n}\n'
} >"$tmp/choices.koan"
deep=(--world "$tmp/none.world" --fuel 15000 "$tmp/choices.koan" @f poison)
for opts in '' '--nans 0x7fc00000'; do
    # shellcheck disable=SC2086 # An optional pair of arguments.
    (ulimit -c 0 && LEAN_STACK_SIZE_KB=256 runs 0 '{"kind":"choice-budget-exceeded","budget":11000}' \
        --exhaustive --choice-bits 11000 $opts "${deep[@]}") || status=1
done
if ! (ulimit -c 0 && LEAN_STACK_SIZE_KB=256 "$koan_ref" run --seed 1 "${deep[@]}") >"$tmp/sampled.json" ||
    ! python3 -c 'import json,sys; p=json.load(sys.stdin); assert p["kind"]=="return" and p["choices"]==len(p["sequence"])==12000 and p["trace"]==[]' <"$tmp/sampled.json"; then
    echo 'koan-ref did not complete the 12,000 scripted-world choices on a 256 KiB stack' >&2
    status=1
fi
exit "$status"
