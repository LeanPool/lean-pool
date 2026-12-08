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

theorem w678 : walk 14121387348891 1355814 412102 412125 4813874446006124 4813889693299585 2000 =
  some (412723, 412717, 4814332123132345, 4814326021653289) := by
  decide +kernel

theorem c678 : Small.chkStep 14121387348891 1000000000000 1 (1355814 + 2000 + 1) = true := by
  decide +kernel

theorem w679 : walk 14122859219867 1357814 412723 412717 4814332123132345 4814326021653289 2000 =
  some (413338, 413320, 4814784717066135, 4814769797471996) := by
  decide +kernel

theorem c679 : Small.chkStep 14122859219867 1000000000000 1 (1357814 + 2000 + 1) = true := by
  decide +kernel

theorem w680 : walk 14124328927623 1359814 413338 413320 4814784717066135 4814769797471996 2000 =
  some (413947, 413929, 4815232234220981, 4815217331785787) := by
  decide +kernel

theorem c680 : Small.chkStep 14124328927623 1000000000000 1 (1359814 + 2000 + 1) = true := by
  decide +kernel

theorem w681 : walk 14125796478508 1361814 413947 413929 4815232234220981 4815217331785787 2000 =
  some (414541, 414550, 4815668097770447, 4815673005159830) := by
  decide +kernel

theorem c681 : Small.chkStep 14125796478508 1000000000000 1 (1361814 + 2000 + 1) = true := by
  decide +kernel

theorem w682 : walk 14127261878843 1363814 414541 414550 4815668097770447 4815673005159830 2000 =
  some (415159, 415153, 4816120910099540, 4816114819565790) := by
  decide +kernel

theorem c682 : Small.chkStep 14127261878843 1000000000000 1 (1363814 + 2000 + 1) = true := by
  decide +kernel

theorem w683 : walk 14128725134921 1365814 415159 415153 4816120910099540 4816114819565790 2000 =
  some (415775, 415752, 4816571594463043, 4816553063056986) := by
  decide +kernel

theorem c683 : Small.chkStep 14128725134921 1000000000000 1 (1365814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
