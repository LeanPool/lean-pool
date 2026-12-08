/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Checker

/-!
# Kernel replay of a segment of the fixed-point certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMuPhi

theorem w_126 : walkS 126000 6711552151962069658 1000 = some 6715539164519801917 := by
  decide +kernel

theorem w_127 : walkS 127000 6715539164519801917 1000 = some 6719482415920170262 := by
  decide +kernel

theorem w_128 : walkS 128000 6719482415920170262 1000 = some 6723372341205862139 := by
  decide +kernel

theorem w_129 : walkS 129000 6723372341205862139 1000 = some 6727269073361332994 := by
  decide +kernel

theorem w_130 : walkS 130000 6727269073361332994 1000 = some 6731072587089282558 := by
  decide +kernel

theorem w_131 : walkS 131000 6731072587089282558 1000 = some 6734875660393277758 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
