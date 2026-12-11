import VersoManual
import Koan.Execution.TraceBlocks
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Moves of a branch in blocks" =>

:::moduleDocs (fingerprint := "16311473797475780550")
:::

:::readable Koan.TBranch.blocks Koan.TBranch.pre_one Koan.TBranch.pre_add Koan.TBranch.le_of_lt_succ (fingerprint := "18353968089253016584")
The blocks of a branch of moves, for an index `j` that increases at each place, are its moves from the move `j k` to the move `j (k + 1)`, one block for each `k`. One move of a branch from a place is that place's move. The moves of a branch, `a` of them and then `b` more, are the first `a` followed by the `b` from where they end. An index that increases at each place increases over every interval.
:::

:::readable Koan.TBranch.pre_blocks Koan.TBranch.acts_blocks Koan.TBranch.acts_isRefinedBy_blocks (fingerprint := "13950808829596078241")
The blocks of a branch, from the block `s` on, are its moves from the move `j s` on, so grouping the moves into blocks keeps the branch's acts. Steps whose acts the blocks refine, one block each, therefore show a stream that the branch's acts from the move `j 0` refine.
:::
