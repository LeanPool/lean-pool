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

theorem w_132 : walkS 132000 6734875660393277758 1000 = some 6738638775247437262 := by
  decide +kernel

theorem w_133 : walkS 133000 6738638775247437262 1000 = some 6742390657824783779 := by
  decide +kernel

theorem w_134 : walkS 134000 6742390657824783779 1000 = some 6746060703792373515 := by
  decide +kernel

theorem w_135 : walkS 135000 6746060703792373515 1000 = some 6749757422632792613 := by
  decide +kernel

theorem w_136 : walkS 136000 6749757422632792613 1000 = some 6753453381091269697 := by
  decide +kernel

theorem w_137 : walkS 137000 6753453381091269697 1000 = some 6757093904261128892 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
