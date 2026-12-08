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

theorem w384 : walk 13553905505985 767814 233426 233346 4641107568115757 4640986518006482 2000 =
  some (234023, 233961, 4641884094029442, 4641786445967688) := by
  decide +kernel

theorem c384 : Small.chkStep 13553905505985 1000000000000 1 (767814 + 2000 + 1) = true := by
  decide +kernel

theorem w385 : walk 13556500163746 769814 234023 233961 4641884094029442 4641786445967688 2000 =
  some (234623, 234581, 4642662483749653, 4642590803867130) := by
  decide +kernel

theorem c385 : Small.chkStep 13556500163746 1000000000000 1 (769814 + 2000 + 1) = true := by
  decide +kernel

theorem w386 : walk 13559088106677 771814 234623 234581 4642662483749653 4642590803867130 2000 =
  some (235229, 235192, 4643446645618304, 4643381406501645) := by
  decide +kernel

theorem c386 : Small.chkStep 13559088106677 1000000000000 1 (771814 + 2000 + 1) = true := by
  decide +kernel

theorem w387 : walk 13561669369444 773814 235229 235192 4643446645618304 4643381406501645 2000 =
  some (235829, 235809, 4644221034867575, 4644177714023926) := by
  decide +kernel

theorem c387 : Small.chkStep 13561669369444 1000000000000 1 (773814 + 2000 + 1) = true := by
  decide +kernel

theorem w388 : walk 13564243986444 775814 235829 235809 4644221034867575 4644177714023926 2000 =
  some (236445, 236412, 4645014036909611, 4644953936810504) := by
  decide +kernel

theorem c388 : Small.chkStep 13564243986444 1000000000000 1 (775814 + 2000 + 1) = true := by
  decide +kernel

theorem w389 : walk 13566811991810 777814 236445 236412 4645014036909611 4644953936810504 2000 =
  some (237030, 237038, 4645765179472612, 4645757725745427) := by
  decide +kernel

theorem c389 : Small.chkStep 13566811991810 1000000000000 1 (777814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
