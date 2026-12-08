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

theorem w33 : walk 11124538689041 65814 20005 20006 3894275672820636 3894325335771813 2000 = some
  (20622, 20607, 3903514805645798, 3903316139171704) := by
  decide +kernel

theorem c33 : Small.chkStep 11124538689041 1000000000000 1 (65814 + 2000 + 1) = true := by
  decide +kernel

theorem w34 : walk 11153604166020 67814 20622 20607 3903514805645798 3903316139171704 2000 = some
  (21261, 21181, 3912802100341229, 3911656701316573) := by
  decide +kernel

theorem c34 : Small.chkStep 11153604166020 1000000000000 1 (67814 + 2000 + 1) = true := by
  decide +kernel

theorem w35 : walk 11181848647510 69814 21261 21181 3912802100341229 3911656701316573 2000 = some
  (21849, 21812, 3921103999188567, 3920569154507299) := by
  decide +kernel

theorem c35 : Small.chkStep 11181848647510 1000000000000 1 (69814 + 2000 + 1) = true := by
  decide +kernel

theorem w36 : walk 11209317242612 71814 21849 21812 3921103999188567 3920569154507299 2000 = some
  (22460, 22413, 3929494081893927, 3928825079707647) := by
  decide +kernel

theorem c36 : Small.chkStep 11209317242612 1000000000000 1 (71814 + 2000 + 1) = true := by
  decide +kernel

theorem w37 : walk 11236051441879 73814 22460 22413 3929494081893927 3928825079707647 2000 = some
  (23043, 23041, 3937288839152952, 3937218134979895) := by
  decide +kernel

theorem c37 : Small.chkStep 11236051441879 1000000000000 1 (73814 + 2000 + 1) = true := by
  decide +kernel

theorem w38 : walk 11262089494283 75814 23043 23041 3937288839152952 3937218134979895 2000 = some
  (23644, 23656, 3945115338323880, 3945223503323372) := by
  decide +kernel

theorem c38 : Small.chkStep 11262089494283 1000000000000 1 (75814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
