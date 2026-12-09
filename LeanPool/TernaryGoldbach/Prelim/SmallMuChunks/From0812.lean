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

theorem w812 : walk 14301519787299 1623814 493699 493478 4868782676509701 4868653572857139 2000 =
  some (494295, 494095, 4869149488843761, 4869033308788801) := by
  decide +kernel

theorem c812 : Small.chkStep 14301519787299 1000000000000 1 (1623814 + 2000 + 1) = true := by
  decide +kernel

theorem w813 : walk 14302749183544 1625814 494295 494095 4869149488843761 4869033308788801 2000 =
  some (494881, 494730, 4869509702752218, 4869423641279537) := by
  decide +kernel

theorem c813 : Small.chkStep 14302749183544 1000000000000 1 (1625814 + 2000 + 1) = true := by
  decide +kernel

theorem w814 : walk 14303977070229 1627814 494881 494730 4869509702752218 4869423641279537 2000 =
  some (495484, 495342, 4869879905580903, 4869799379669072) := by
  decide +kernel

theorem c814 : Small.chkStep 14303977070229 1000000000000 1 (1627814 + 2000 + 1) = true := by
  decide +kernel

theorem w815 : walk 14305203451057 1629814 495484 495342 4869879905580903 4869799379669072 2000 =
  some (496085, 495955, 4870248434946180, 4870175262461781) := by
  decide +kernel

theorem c815 : Small.chkStep 14305203451057 1000000000000 1 (1629814 + 2000 + 1) = true := by
  decide +kernel

theorem w816 : walk 14306428329718 1631814 496085 495955 4870248434946180 4870175262461781 2000 =
  some (496671, 496582, 4870607322558021, 4870559263678657) := by
  decide +kernel

theorem c816 : Small.chkStep 14306428329718 1000000000000 1 (1631814 + 2000 + 1) = true := by
  decide +kernel

theorem w817 : walk 14307651709886 1633814 496671 496582 4870607322558021 4870559263678657 2000 =
  some (497272, 497198, 4870974942105255, 4870936071704987) := by
  decide +kernel

theorem c817 : Small.chkStep 14307651709886 1000000000000 1 (1633814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
