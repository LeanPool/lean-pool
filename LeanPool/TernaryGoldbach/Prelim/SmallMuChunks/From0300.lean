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

theorem w300 : walk 13307705368853 599814 182208 182432 4565799943880511 4566176188133005 2000 =
  some (182811, 183046, 4566803568959270, 4567198156658580) := by
  decide +kernel

theorem c300 : Small.chkStep 13307705368853 1000000000000 1 (599814 + 2000 + 1) = true := by
  decide +kernel

theorem w301 : walk 13311023139371 601814 182811 183046 4566803568959270 4567198156658580 2000 =
  some (183411, 183660, 4567798867778339, 4568216737988284) := by
  decide +kernel

theorem c301 : Small.chkStep 13311023139371 1000000000000 1 (601814 + 2000 + 1) = true := by
  decide +kernel

theorem w302 : walk 13314329938677 603814 183411 183660 4567798867778339 4568216737988284 2000 =
  some (184048, 184241, 4568852057630894, 4569177392231732) := by
  decide +kernel

theorem c302 : Small.chkStep 13314329938677 1000000000000 1 (603814 + 2000 + 1) = true := by
  decide +kernel

theorem w303 : walk 13317625839092 605814 184048 184241 4568852057630894 4569177392231732 2000 =
  some (184658, 184849, 4569857282839029, 4570179361396023) := by
  decide +kernel

theorem c303 : Small.chkStep 13317625839092 1000000000000 1 (605814 + 2000 + 1) = true := by
  decide +kernel

theorem w304 : walk 13320910912224 607814 184658 184849 4569857282839029 4570179361396023 2000 =
  some (185246, 185477, 4570823124622067, 4571210844113364) := by
  decide +kernel

theorem c304 : Small.chkStep 13320910912224 1000000000000 1 (607814 + 2000 + 1) = true := by
  decide +kernel

theorem w305 : walk 13324185228976 609814 185246 185477 4570823124622067 4571210844113364 2000 =
  some (185873, 186073, 4571849631137309, 4572186576326245) := by
  decide +kernel

theorem c305 : Small.chkStep 13324185228976 1000000000000 1 (609814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
