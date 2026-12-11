"""Emitted calls contribute local edges or independent foreign/callback peaks."""

from std.testing import TestSuite, assert_equal

from monk_ir.ir.module import FuncType
from monk_x86_64.lower.callee import Callee
from monk_x86_64.lower.stack import Function, Need, needs


def function(frame: Int32 = 0, callback: Bool = False) -> Function:
    var f = Function()
    f.frame = frame
    f.callback_target = callback
    return f^


def callee(index: Optional[Int], nocallback: Bool = False) -> Callee:
    return Callee(index, [], False, FuncType([], []), nocallback)


def test_local_calls_keep_index_zero_and_peak_outgoing_bytes() raises:
    var leaf = function(64)
    var caller = function(16)
    caller.record_call(callee(0), 16)
    caller.record_call(callee(0), 48)
    var got = needs([leaf^, caller^])
    assert_equal(got[0], Need(80, False))
    assert_equal(got[1], Need(160, False))


def test_foreign_and_callback_peaks_are_independent_in_either_order() raises:
    for reverse in [False, True]:
        var caller = function(16)
        var callback = function(1024, True)
        for i in range(2):
            var callbacks = (i == 0) != reverse
            var outgoing = UInt64(16) if callbacks else UInt64(256)
            caller.record_call(callee(None, not callbacks), outgoing)
        caller.record_observer(64)
        var got = needs([caller.copy(), callback.copy()])
        assert_equal(got[0], Need(1096, True))
        assert_equal(got[1], Need(1040, False))
        # A larger observer raises only the foreign peak, not the callback peak.
        caller.record_observer(2048)
        assert_equal(needs([caller^, callback^])[0], Need(2088, True))


def test_nocallback_and_observers_omit_callback_frames() raises:
    var callback = function(4096, True)
    var caller = function(16)
    caller.record_call(callee(None, True), 256)
    assert_equal(needs([caller^, callback.copy()])[0], Need(296, True))
    var observed = function()
    for outgoing in [UInt64(0), 64, 16, 0]:
        observed.record_observer(outgoing)
    assert_equal(needs([observed^, callback^])[0], Need(88, True))


def test_a_foreign_call_with_no_outgoing_space_still_has_a_return_address() raises:
    var caller = function()
    caller.record_call(callee(None), 0)
    assert_equal(needs([caller^])[0], Need(24, True))


def test_recording_a_foreign_return_address_saturates() raises:
    var caller = function()
    caller.record_call(callee(None), UInt64.max)
    assert_equal(needs([caller^])[0], Need(UInt64.max, True))
    var observed = function()
    observed.record_observer(UInt64.max)
    assert_equal(needs([observed^])[0], Need(UInt64.max, True))


def test_tail_calls_replace_frames_and_ordinary_calls_still_grow() raises:
    var f = function(32)
    var g = function(4096)
    f.record_tail(1)
    g.record_tail(0)
    var got = needs([f.copy(), g.copy()])
    assert_equal(got[0], Need(4112, False))
    assert_equal(got[1], Need(4112, False))
    g.record_call(callee(0), 0)
    got = needs([f^, g^])
    assert_equal(got[0], Need(4112, True))
    assert_equal(got[1], Need(4112, True))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
