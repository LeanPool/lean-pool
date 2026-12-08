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

theorem w_42 : walkS 42000 6162185786677230815 1000 = some 6174050768885621072 := by decide +kernel

theorem w_43 : walkS 43000 6174050768885621072 1000 = some 6185574718704977747 := by decide +kernel

theorem w_44 : walkS 44000 6185574718704977747 1000 = some 6196852969737838131 := by decide +kernel

theorem w_45 : walkS 45000 6196852969737838131 1000 = some 6207885150237268578 := by decide +kernel

theorem w_46 : walkS 46000 6207885150237268578 1000 = some 6218640094764858792 := by decide +kernel

theorem w_47 : walkS 47000 6218640094764858792 1000 = some 6229183066675562833 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
