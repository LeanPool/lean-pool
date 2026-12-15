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

theorem w_96 : walkS 96000 6575578320490708140 1000 = some 6580773909469147188 := by decide +kernel

theorem w_97 : walkS 97000 6580773909469147188 1000 = some 6585879451323040724 := by decide +kernel

theorem w_98 : walkS 98000 6585879451323040724 1000 = some 6590935110322018480 := by decide +kernel

theorem w_99 : walkS 99000 6590935110322018480 1000 = some 6596000883407292217 := by decide +kernel

theorem w_100 : walkS 100000 6596000883407292217 1000 = some 6600981890988093287 := by
  decide +kernel

theorem w_101 : walkS 101000 6600981890988093287 1000 = some 6605989527056240475 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
