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

theorem w448 : walk 13707719313476 895814 272179 272412 4687786122045474 4688046734384007 2000 =
  some (272758, 273042, 4688431741927403, 4688749220314875) := by
  decide +kernel

theorem c448 : Small.chkStep 13707719313476 1000000000000 1 (895814 + 2000 + 1) = true := by
  decide +kernel

theorem w449 : walk 13709944466400 897814 272758 273042 4688431741927403 4688749220314875 2000 =
  some (273395, 273624, 4689140448552114, 4689396741569395) := by
  decide +kernel

theorem c449 : Small.chkStep 13709944466400 1000000000000 1 (897814 + 2000 + 1) = true := by
  decide +kernel

theorem w450 : walk 13712164679010 899814 273395 273624 4689140448552114 4689396741569395 2000 =
  some (274016, 274220, 4689829815379541, 4690058377759885) := by
  decide +kernel

theorem c450 : Small.chkStep 13712164679010 1000000000000 1 (899814 + 2000 + 1) = true := by
  decide +kernel

theorem w451 : walk 13714379973194 901814 274016 274220 4689829815379541 4690058377759885 2000 =
  some (274647, 274804, 4690528723944066, 4690705259322689) := by
  decide +kernel

theorem c451 : Small.chkStep 13714379973194 1000000000000 1 (901814 + 2000 + 1) = true := by
  decide +kernel

theorem w452 : walk 13716590370695 903814 274647 274804 4690528723944066 4690705259322689 2000 =
  some (275246, 275421, 4691190753076884, 4691387156665536) := by
  decide +kernel

theorem c452 : Small.chkStep 13716590370695 1000000000000 1 (903814 + 2000 + 1) = true := by
  decide +kernel

theorem w453 : walk 13718795893113 905814 275246 275421 4691190753076884 4691387156665536 2000 =
  some (275836, 276048, 4691841383574780, 4692078583432205) := by
  decide +kernel

theorem c453 : Small.chkStep 13718795893113 1000000000000 1 (905814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
