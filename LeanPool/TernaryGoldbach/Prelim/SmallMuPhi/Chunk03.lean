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

theorem w_18 : walkS 18000 5738592982690245403 1000 = some 5765571756087070825 := by decide +kernel

theorem w_19 : walkS 19000 5765571756087070825 1000 = some 5791155102095729101 := by decide +kernel

theorem w_20 : walkS 20000 5791155102095729101 1000 = some 5815638732749345379 := by decide +kernel

theorem w_21 : walkS 21000 5815638732749345379 1000 = some 5839102124491832347 := by decide +kernel

theorem w_22 : walkS 22000 5839102124491832347 1000 = some 5861236985644610922 := by decide +kernel

theorem w_23 : walkS 23000 5861236985644610922 1000 = some 5882656775069292781 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
