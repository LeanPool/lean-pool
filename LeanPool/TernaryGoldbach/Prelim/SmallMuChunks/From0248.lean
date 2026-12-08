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

theorem w248 : walk 13117983801806 495814 150676 150740 4508052820598967 4508162462274107 2000 =
  some (151306, 151325, 4509320963422400, 4509339910699468) := by
  decide +kernel

theorem c248 : Small.chkStep 13117983801806 1000000000000 1 (495814 + 2000 + 1) = true := by
  decide +kernel

theorem w249 : walk 13121993309699 497814 151306 151325 4509320963422400 4509339910699468 2000 =
  some (151913, 151934, 4510537887180984, 4510560759053821) := by
  decide +kernel

theorem c249 : Small.chkStep 13121993309699 1000000000000 1 (497814 + 2000 + 1) = true := by
  decide +kernel

theorem w250 : walk 13125986805616 499814 151913 151934 4510537887180984 4510560759053821 2000 =
  some (152496, 152563, 4511701999983364, 4511816709007065) := by
  decide +kernel

theorem c250 : Small.chkStep 13125986805616 1000000000000 1 (499814 + 2000 + 1) = true := by
  decide +kernel

theorem w251 : walk 13129964416938 501814 152496 152563 4511701999983364 4511816709007065 2000 =
  some (153132, 153146, 4512966924849881, 4512976136191869) := by
  decide +kernel

theorem c251 : Small.chkStep 13129964416938 1000000000000 1 (501814 + 2000 + 1) = true := by
  decide +kernel

theorem w252 : walk 13133926269530 503814 153132 153146 4512966924849881 4512976136191869 2000 =
  some (153712, 153787, 4514115816371252, 4514245956649924) := by
  decide +kernel

theorem c252 : Small.chkStep 13133926269530 1000000000000 1 (503814 + 2000 + 1) = true := by
  decide +kernel

theorem w253 : walk 13137872487766 505814 153712 153787 4514115816371252 4514245956649924 2000 =
  some (154316, 154396, 4515307476383182, 4515447661331858) := by
  decide +kernel

theorem c253 : Small.chkStep 13137872487766 1000000000000 1 (505814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
