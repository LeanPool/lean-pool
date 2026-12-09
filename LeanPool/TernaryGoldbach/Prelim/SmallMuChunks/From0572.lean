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

theorem w572 : walk 13951626733401 1143814 347659 347681 4762191165154350 4762198916015565 2000 =
  some (348308, 348247, 4762758070361279, 4762693317599000) := by
  decide +kernel

theorem c572 : Small.chkStep 13951626733401 1000000000000 1 (1143814 + 2000 + 1) = true := by
  decide +kernel

theorem w573 : walk 13953370694300 1145814 348308 348247 4762758070361279 4762693317599000 2000 =
  some (348900, 348874, 4763274284328746, 4763240045157661) := by
  decide +kernel

theorem c573 : Small.chkStep 13953370694300 1000000000000 1 (1145814 + 2000 + 1) = true := by
  decide +kernel

theorem w574 : walk 13955111619094 1147814 348900 348874 4763274284328746 4763240045157661 2000 =
  some (349521, 349466, 4763814854714372, 4763755344435026) := by
  decide +kernel

theorem c574 : Small.chkStep 13955111619094 1000000000000 1 (1147814 + 2000 + 1) = true := by
  decide +kernel

theorem w575 : walk 13956849518335 1149814 349521 349466 4763814854714372 4763755344435026 2000 =
  some (350127, 350077, 4764341437767187, 4764286274947032) := by
  decide +kernel

theorem c575 : Small.chkStep 13956849518335 1000000000000 1 (1149814 + 2000 + 1) = true := by
  decide +kernel

theorem w576 : walk 13958584402522 1151814 350127 350077 4764341437767187 4764286274947032 2000 =
  some (350746, 350675, 4764878395693892, 4764804994942692) := by
  decide +kernel

theorem c576 : Small.chkStep 13958584402522 1000000000000 1 (1151814 + 2000 + 1) = true := by
  decide +kernel

theorem w577 : walk 13960316282097 1153814 350746 350675 4764878395693892 4764804994942692 2000 =
  some (351365, 351270, 4765414417112068, 4765320225500949) := by
  decide +kernel

theorem c577 : Small.chkStep 13960316282097 1000000000000 1 (1153814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
