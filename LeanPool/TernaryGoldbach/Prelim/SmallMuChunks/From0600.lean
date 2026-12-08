/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuWalk

/-!
# Kernel replay of a segment of the Möbius-sum certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem w600 : walk 13999343473669 1199814 364617 364777 4776666513342733 4776790081058103 2000 =
  some (365248, 365364, 4777191997621222, 4777278907795125) := by
  decide +kernel

theorem c600 : Small.chkStep 13999343473669 1000000000000 1 (1199814 + 2000 + 1) = true := by
  decide +kernel

theorem w601 : walk 14001006239379 1201814 365248 365364 4777191997621222 4777278907795125 2000 =
  some (365853, 365974, 4777694982671395, 4777786050919282) := by
  decide +kernel

theorem c601 : Small.chkStep 14001006239379 1000000000000 1 (1201814 + 2000 + 1) = true := by
  decide +kernel

theorem w602 : walk 14002666245654 1203814 365853 365974 4777694982671395 4777786050919282 2000 =
  some (366490, 366552, 4778223697262094, 4778265789335782) := by
  decide +kernel

theorem c602 : Small.chkStep 14002666245654 1000000000000 1 (1203814 + 2000 + 1) = true := by
  decide +kernel

theorem w603 : walk 14004323500873 1205814 366490 366552 4778223697262094 4778265789335782 2000 =
  some (367119, 367139, 4778744899965890, 4778752195239574) := by
  decide +kernel

theorem c603 : Small.chkStep 14004323500873 1000000000000 1 (1205814 + 2000 + 1) = true := by
  decide +kernel

theorem w604 : walk 14005978014141 1207814 367119 367139 4778744899965890 4778752195239574 2000 =
  some (367729, 367742, 4779249530622769, 4779251026632134) := by
  decide +kernel

theorem c604 : Small.chkStep 14005978014141 1000000000000 1 (1207814 + 2000 + 1) = true := by
  decide +kernel

theorem w605 : walk 14007629794516 1209814 367729 367742 4779249530622769 4779251026632134 2000 =
  some (368307, 368381, 4779726905806455, 4779778760169570) := by
  decide +kernel

theorem c605 : Small.chkStep 14007629794516 1000000000000 1 (1209814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
