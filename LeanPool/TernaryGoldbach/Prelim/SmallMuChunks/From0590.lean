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

theorem w590 : walk 13982561951761 1179814 358597 358641 4771607086730518 4771632547846762 2000 =
  some (359170, 359280, 4772092344053381, 4772173700104814) := by
  decide +kernel

theorem c590 : Small.chkStep 13982561951761 1000000000000 1 (1179814 + 2000 + 1) = true := by
  decide +kernel

theorem w591 : walk 13984252833676 1181814 359170 359280 4772092344053381 4772173700104814 2000 =
  some (359754, 359915, 4772586081935704, 4772710553247275) := by
  decide +kernel

theorem c591 : Small.chkStep 13984252833676 1000000000000 1 (1181814 + 2000 + 1) = true := by
  decide +kernel

theorem w592 : walk 13985940861335 1183814 359754 359915 4772586081935704 4772710553247275 2000 =
  some (360366, 360515, 4773102617748835, 4773216963757811) := by
  decide +kernel

theorem c592 : Small.chkStep 13985940861335 1000000000000 1 (1183814 + 2000 + 1) = true := by
  decide +kernel

theorem w593 : walk 13987626044358 1185814 360366 360515 4773102617748835 4773216963757811 2000 =
  some (360973, 361123, 4773614079542404, 4773729250278784) := by
  decide +kernel

theorem c593 : Small.chkStep 13987626044358 1000000000000 1 (1185814 + 2000 + 1) = true := by
  decide +kernel

theorem w594 : walk 13989308392317 1187814 360973 361123 4773614079542404 4773729250278784 2000 =
  some (361574, 361740, 4774119612316938, 4774248268121776) := by
  decide +kernel

theorem c594 : Small.chkStep 13989308392317 1000000000000 1 (1187814 + 2000 + 1) = true := by
  decide +kernel

theorem w595 : walk 13990987914733 1189814 361574 361740 4774119612316938 4774248268121776 2000 =
  some (362177, 362358, 4774626005177446, 4774767222479589) := by
  decide +kernel

theorem c595 : Small.chkStep 13990987914733 1000000000000 1 (1189814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
