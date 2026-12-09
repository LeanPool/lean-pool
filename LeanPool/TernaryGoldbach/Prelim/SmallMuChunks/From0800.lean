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

theorem w800 : walk 14286647920112 1599814 486371 486207 4864236251626095 4864142322476127 2000 =
  some (486980, 486817, 4864616688392346, 4864523373465761) := by
  decide +kernel

theorem c800 : Small.chkStep 14286647920112 1000000000000 1 (1599814 + 2000 + 1) = true := by
  decide +kernel

theorem w801 : walk 14287895724918 1601814 486980 486817 4864616688392346 4864523373465761 2000 =
  some (487581, 487427, 4864991662474789, 4864903945064154) := by
  decide +kernel

theorem c801 : Small.chkStep 14287895724918 1000000000000 1 (1601814 + 2000 + 1) = true := by
  decide +kernel

theorem w802 : walk 14289141974647 1603814 487581 487427 4864991662474789 4864903945064154 2000 =
  some (488177, 488049, 4865363042058171, 4865291531781384) := by
  decide +kernel

theorem c802 : Small.chkStep 14289141974647 1000000000000 1 (1603814 + 2000 + 1) = true := by
  decide +kernel

theorem w803 : walk 14290386673171 1605814 488177 488049 4865363042058171 4865291531781384 2000 =
  some (488765, 488679, 4865728984853319, 4865683610319223) := by
  decide +kernel

theorem c803 : Small.chkStep 14290386673171 1000000000000 1 (1605814 + 2000 + 1) = true := by
  decide +kernel

theorem w804 : walk 14291629824346 1607814 488765 488679 4865728984853319 4865683610319223 2000 =
  some (489407, 489256, 4866128036669093, 4866042258678516) := by
  decide +kernel

theorem c804 : Small.chkStep 14291629824346 1000000000000 1 (1607814 + 2000 + 1) = true := by
  decide +kernel

theorem w805 : walk 14292871432014 1609814 489407 489256 4866128036669093 4866042258678516 2000 =
  some (490036, 489843, 4866518526482335, 4866406667149309) := by
  decide +kernel

theorem c805 : Small.chkStep 14292871432014 1000000000000 1 (1609814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
