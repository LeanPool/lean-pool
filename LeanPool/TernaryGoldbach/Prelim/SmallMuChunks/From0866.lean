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

theorem w866 : walk 14365834741716 1731814 526563 526260 4888374566585444 4888200901025400 2000 =
  some (527171, 526870, 4888725441068410, 4888552930730943) := by
  decide +kernel

theorem c866 : Small.chkStep 14365834741716 1000000000000 1 (1731814 + 2000 + 1) = true := by
  decide +kernel

theorem w867 : walk 14366987602523 1733814 527171 526870 4888725441068410 4888552930730943 2000 =
  some (527787, 527468, 4889080521742156, 4888897635652975) := by
  decide +kernel

theorem c867 : Small.chkStep 14366987602523 1000000000000 1 (1733814 + 2000 + 1) = true := by
  decide +kernel

theorem w868 : walk 14368139135773 1735814 527787 527468 4889080521742156 4888897635652975 2000 =
  some (528412, 528057, 4889440378361446, 4889236759419753) := by
  decide +kernel

theorem c868 : Small.chkStep 14368139135773 1000000000000 1 (1735814 + 2000 + 1) = true := by
  decide +kernel

theorem w869 : walk 14369289344519 1737814 528412 528057 4889440378361446 4889236759419753 2000 =
  some (529009, 528679, 4889783719741877, 4889594470288835) := by
  decide +kernel

theorem c869 : Small.chkStep 14369289344519 1000000000000 1 (1737814 + 2000 + 1) = true := by
  decide +kernel

theorem w870 : walk 14370438231804 1739814 529009 528679 4889783719741877 4889594470288835 2000 =
  some (529614, 529291, 4890131256306421, 4889946030700150) := by
  decide +kernel

theorem c870 : Small.chkStep 14370438231804 1000000000000 1 (1739814 + 2000 + 1) = true := by
  decide +kernel

theorem w871 : walk 14371585800662 1741814 529614 529291 4890131256306421 4889946030700150 2000 =
  some (530222, 529901, 4890480120030586, 4890296036803914) := by
  decide +kernel

theorem c871 : Small.chkStep 14371585800662 1000000000000 1 (1741814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
