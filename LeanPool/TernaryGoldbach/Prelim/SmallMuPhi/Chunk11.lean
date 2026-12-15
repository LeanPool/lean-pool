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

theorem w_66 : walkS 66000 6388393663559164492 1000 = some 6395831780632133491 := by decide +kernel

theorem w_67 : walkS 67000 6395831780632133491 1000 = some 6403235545904530578 := by decide +kernel

theorem w_68 : walkS 68000 6403235545904530578 1000 = some 6410525838016258636 := by decide +kernel

theorem w_69 : walkS 69000 6410525838016258636 1000 = some 6417742063988916291 := by decide +kernel

theorem w_70 : walkS 70000 6417742063988916291 1000 = some 6424879186666546602 := by decide +kernel

theorem w_71 : walkS 71000 6424879186666546602 1000 = some 6431867814092512085 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
