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

theorem w548 : walk 13908832399744 1095814 333155 333021 4749236865638596 4749105487052067 2000 =
  some (333789, 333608, 4749814893064342, 4749640684755624) := by
  decide +kernel

theorem c548 : Small.chkStep 13908832399744 1000000000000 1 (1095814 + 2000 + 1) = true := by
  decide +kernel

theorem w549 : walk 13910652542861 1097814 333789 333608 4749814893064342 4749640684755624 2000 =
  some (334411, 334202, 4750380970720613, 4750181253074443) := by
  decide +kernel

theorem c549 : Small.chkStep 13910652542861 1000000000000 1 (1097814 + 2000 + 1) = true := by
  decide +kernel

theorem w550 : walk 13912469379075 1099814 334411 334202 4750380970720613 4750181253074443 2000 =
  some (335012, 334817, 4750926926959189, 4750739935265629) := by
  decide +kernel

theorem c550 : Small.chkStep 13912469379075 1000000000000 1 (1099814 + 2000 + 1) = true := by
  decide +kernel

theorem w551 : walk 13914282920382 1101814 335012 334817 4750926926959189 4750739935265629 2000 =
  some (335615, 335428, 4751473716337296, 4751293966273088) := by
  decide +kernel

theorem c551 : Small.chkStep 13914282920382 1000000000000 1 (1101814 + 2000 + 1) = true := by
  decide +kernel

theorem w552 : walk 13916093178709 1103814 335615 335428 4751473716337296 4751293966273088 2000 =
  some (336207, 336049, 4752009545983614, 4751856058004663) := by
  decide +kernel

theorem c552 : Small.chkStep 13916093178709 1000000000000 1 (1103814 + 2000 + 1) = true := by
  decide +kernel

theorem w553 : walk 13917900165922 1105814 336207 336049 4752009545983614 4751856058004663 2000 =
  some (336809, 336659, 4752553440976376, 4752407199356277) := by
  decide +kernel

theorem c553 : Small.chkStep 13917900165922 1000000000000 1 (1105814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
