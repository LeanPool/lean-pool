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

theorem w472 : walk 13759802269455 943814 286767 287010 4703649481179705 4703920852858648 2000 =
  some (287373, 287616, 4704290872972950, 4704562250294748) := by
  decide +kernel

theorem c472 : Small.chkStep 13759802269455 1000000000000 1 (943814 + 2000 + 1) = true := by
  decide +kernel

theorem w473 : walk 13761914615315 945814 287373 287616 4704290872972950 4704562250294748 2000 =
  some (287999, 288209, 4704952034084189, 4705188562231130) := by
  decide +kernel

theorem c473 : Small.chkStep 13761914615315 1000000000000 1 (945814 + 2000 + 1) = true := by
  decide +kernel

theorem w474 : walk 13764022508573 947814 287999 288209 4704952034084189 4705188562231130 2000 =
  some (288652, 288771, 4705640268069487, 4705780873754862) := by
  decide +kernel

theorem c474 : Small.chkStep 13764022508573 1000000000000 1 (947814 + 2000 + 1) = true := by
  decide +kernel

theorem w475 : walk 13766125967962 949814 288652 288771 4705640268069487 4705780873754862 2000 =
  some (289264, 289369, 4706283911735152, 4706409819796193) := by
  decide +kernel

theorem c475 : Small.chkStep 13766125967962 1000000000000 1 (949814 + 2000 + 1) = true := by
  decide +kernel

theorem w476 : walk 13768225012095 951814 289264 289369 4706283911735152 4706409819796193 2000 =
  some (289882, 289971, 4706932509499416, 4707041639926873) := by
  decide +kernel

theorem c476 : Small.chkStep 13768225012095 1000000000000 1 (951814 + 2000 + 1) = true := by
  decide +kernel

theorem w477 : walk 13770319659469 953814 289882 289971 4706932509499416 4707041639926873 2000 =
  some (290491, 290578, 4707570319677646, 4707677375124650) := by
  decide +kernel

theorem c477 : Small.chkStep 13770319659469 1000000000000 1 (953814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
