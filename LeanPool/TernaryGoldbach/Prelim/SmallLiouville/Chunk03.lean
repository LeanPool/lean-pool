/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Checker

/-!
# Kernel replay of a segment of the Liouville certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim.Small (chkStep)

theorem w_18 : walk 9620794 14074 5068690747338 5060644839353 1000 = some (5101973604045,
  5096001907285) := by decide +kernel

theorem u_18 : chkStep 9620794 (10 ^ 6) 1 15075 = true := by decide +kernel

theorem w_19 : walk 9685022 15074 5101973604045 5096001907285 1000 = some (5132156739422,
  5130048362262) := by decide +kernel

theorem u_19 : chkStep 9685022 (10 ^ 6) 1 16075 = true := by decide +kernel

theorem w_20 : walk 9745372 16074 5132156739422 5130048362262 1000 = some (5162575144609,
  5159981913587) := by decide +kernel

theorem u_20 : chkStep 9745372 (10 ^ 6) 1 17075 = true := by decide +kernel

theorem w_21 : walk 9802286 17074 5162575144609 5159981913587 1000 = some (5191559891520,
  5187913148863) := by decide +kernel

theorem u_21 : chkStep 9802286 (10 ^ 6) 1 18075 = true := by decide +kernel

theorem w_22 : walk 9856135 18074 5191559891520 5187913148863 1000 = some (5220186363161,
  5213136936066) := by decide +kernel

theorem u_22 : chkStep 9856135 (10 ^ 6) 1 19075 = true := by decide +kernel

theorem w_23 : walk 9907232 19074 5220186363161 5213136936066 1000 = some (5245559241814,
  5238862045318) := by decide +kernel

theorem u_23 : chkStep 9907232 (10 ^ 6) 1 20075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
