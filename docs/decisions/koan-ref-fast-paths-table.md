# Current decisions: what each of koan-ref's fast paths is for

This page continues [koan-ref-fast-paths.md](koan-ref-fast-paths.md), which
says how each fast path works; it lists them by class.

Each `@[csimp]` theorem under `lean/KoanRef/` is listed with its class: depth
(the spec's function takes stack per level of nesting, per list element, per
step or per call), speed-only, memory (the spec's function builds what the
answer does not need), or an ordering device (`rfl`, a copy compiled after a
theorem so that `koan-ref`'s calls reach the fast path). The classes come from
reading the code and what the depth checks cover. The list is the split made
for pmatos/funk#169, with the swaps added since.

| Theorem | Module | Class | Why |
| --- | --- | --- | --- |
| `printInt_eq_printDecimal` | `PrintInt` | speed-only | `Int.repr` is quadratic in digits |
| `problemsIn_eq_problemsIn` | `Dominance` | speed-only | The spec's `search` is a tail-call loop; [validation-koan-ref.md](validation-koan-ref.md#dominance-in-koan-ref) gives a time reason |
| `print_eq_printAttr` | `PrintAttr` | depth | The spec recurses per level |
| `print_eq_printModule` | `PrintModule` | depth | Per level and per list element |
| `decodeModule_eq_decodeModule` | `Decode` | depth | Two passes recurse per level, block and op |
| `readModule_eq_readModule` | `Read.Module` | depth | Per level and per element; only `KoanTest` reaches it, since `parse_eq_parse` replaces `Koan.parse` whole |
| `parse_eq_parse` | `Parse` | depth | Carries the `LexCursor` path |
| `argAttr_eq_argAttrP` | `Lex.Arg` | depth | `utf8Len` takes stack per comment character (pmatos/funk#135) |
| `problems_eq_locTableProblems` | `LocTable` | depth | `List.zip` recurses per entry (pmatos/funk#136) |
| `allBlocks_eq_allBlocks` | `Validate` | depth | The spec's walk recurses per level |
| `tablesIn_eq_tablesIn` | `Tables` | depth | The spec recurses per level of nested modules |
| `allWritable_eq_writableLoop`, `dialectsAll_eq_dialectsOf` | `AttrWalk` | depth | The spec recurses per level of an applied attribute |
| `problems_eq_funcProblems`, `problems_eq_dialectItemProblems`, `problems_eq_tableProblems`, `problems_eq_moduleProblems`, `tables_eq_moduleTables` | `Validate`, `Tables` | ordering device | Copies compiled after the depth swaps |
| `wordDialects_eq_wordDialects`, `wordDialects_eq_itemWordDialects` and the four `setProblems_eq_*` | `Validate` | ordering device | The dialect-set check, compiled after the depth swaps |
| `scripted_eq_runScripted`, `exhaustive_eq_runExhaustive`, `sampled_eq_runSampled` | `Run` | depth | The machine of [Running](koan-ref-fast-paths.md#running), for the core's modes |
| `gpuScripted_eq_runGpuScripted`, `gpuExhaustive_eq_runGpuExhaustive`, `gpuSampled_eq_runGpuSampled` | `Run` | depth | The machine, for the modes of the core and `gpu` that `koan-ref run` calls (pmatos/funk#212) |
| `gpuExhaustiveNaN_eq_runGpuExhaustiveNaN` | `Run` | depth | The machine, for `--exhaustive --nans` (pmatos/funk#219) |
| `gpuScriptedEnd_eq`, `gpuExhaustiveEnd_eq`, `gpuExhaustiveNaNEnd_eq`, `gpuSampledEnd_eq` | `Run` | depth | The machine, for `--world` (pmatos/funk#233) |
| `toDVals_eq_toDValsFast` | `HVector` | depth | The spec recurses per value (pmatos/funk#405) |
| `toSum_eq_toSumFast`, `ofSum_eq_ofSumFast` | `HVectorSum` | depth | Per value; reached through the copies `sumDenote` and `gpuTreeDenote` (pmatos/funk#405) |
| `enter_eq_enterFast` | `Bindings` | depth | `List.zip` recurses per parameter (pmatos/funk#405) |
| `bindParams_eq_bindParamsFast` | `Bindings` | depth | `List.zip` recurses per parameter, where the machine binds what a callee receives (#53) |
| `placeSlots_eq_loop`, `placeArgs_eq_loop`, `placeLeaves_eq_loop` | `PlaceLoops` | depth | The places of a call recurse per result or argument (#53) |
| `memTreeDenote_eq_memTreeFast` | `Run` | memory | A `memset` out of bounds faults before it builds its units ([Fills](koan-ref-fast-paths.md#fills), pmatos/funk#234) |

The modules of `lean/KoanRef/` fall in the same classes:

- **Speed-only:** `PrintInt`; `Dominance` and `Dominance/*`; the map of
  `Bindings` and `BindingsSteps` (`old`, debt, rent, `settle`, `look`,
  `runOps_congr` and the `Bindings` parts of the machine's proofs), which has
  no swap of its own.
- **Depth:** the loops of `Bindings` (`zipRev`, `zipRevH`, `zipParams`, `values`), since
  the spec's `Env.bind` and `Func.enter` use `List.zip`; `Machine`,
  `MachineTree`, `MachineModes`, `RunAt`, `Steps`, `RunModes` and `Run`;
  `Reach`, whose walk of the memory an observer reaches takes no stack per
  allocation or unit (pmatos/funk#233); `HVector` and
  `HVectorSum`, and the loops of `args`, `readArgs` and
  `readGpuArgs`, for wide values (pmatos/funk#405); `PlaceLoops`, for the
  places of a wide call (#53); `RunText`, whose
  `findFunc` finds a kernel through its modules in a loop (pmatos/funk#212); `Read/*` but
  `Read/Eof`; `Decode` and `Decode/*`; `PrintAttr`, `PrintModule`, `LocTable`,
  `Validate`, `Tables`, `AttrWalk` and `Parse`; `Lex/*` but `Lex/Cursor` and
  `Lex/Eof`, for the position-based `nextTokP`.
- **Memory, speed and depth:** `Lex/Cursor`, `Lex/Eof` and `Read/Eof`. The
  cursor took `fmt --check` of a block of 1,000,000 ops from 980 MB to 505 MB,
  and only `readText` on a `LexCursor` keeps a file parse off the spec's
  `utf8Len` on each comment body. No check covers a long comment in a file.
- **Memory:** the fills of `Run`, without which a `memset` out of bounds builds
  all its units before it faults ([Fills](koan-ref-fast-paths.md#fills)).
- **Infrastructure:** `Fast`, `Utf8` and `Except` (import order, the UTF-8
  check, proof helpers); `Main`, `RunArgs`, `Report` and `Sample`.

The speed-only parts fail the retirement test of pmatos/funk#169: with the `@[csimp]`
removed, `koan-ref validate` of `chain.koan` and `fmt --check` of `widest.koan`
were killed at their checks' CPU limits. The spec's list in place of the map
was 264 to 758 times slower at 100,000 values, and was killed after 1,800 s at
1,000,000. The figures,
and what was not measured, are in the
[measurement comment on pmatos/funk#169](https://github.com/pmatos/funk/issues/169#issuecomment-6749474332).
