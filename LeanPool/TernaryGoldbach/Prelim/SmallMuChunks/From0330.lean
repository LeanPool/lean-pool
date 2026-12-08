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

theorem w330 : walk 13402741340432 659814 200650 200481 4595101394996750 4594858436477341 2000 =
  some (201275, 201068, 4596047162719482, 4595746769430142) := by
  decide +kernel

theorem c330 : Small.chkStep 13402741340432 1000000000000 1 (659814 + 2000 + 1) = true := by
  decide +kernel

theorem w331 : walk 13405758775942 661814 201275 201068 4596047162719482 4595746769430142 2000 =
  some (201880, 201680, 4596959919318709, 4596670119463111) := by
  decide +kernel

theorem c331 : Small.chkStep 13405758775942 1000000000000 1 (661814 + 2000 + 1) = true := by
  decide +kernel

theorem w332 : walk 13408767133919 663814 201880 201680 4596959919318709 4596670119463111 2000 =
  some (202468, 202309, 4597844382228479, 4597616236822087) := by
  decide +kernel

theorem c332 : Small.chkStep 13408767133919 1000000000000 1 (663814 + 2000 + 1) = true := by
  decide +kernel

theorem w333 : walk 13411766468816 665814 202468 202309 4597844382228479 4597616236822087 2000 =
  some (203098, 202895, 4598789180983680, 4598495029731450) := by
  decide +kernel

theorem c333 : Small.chkStep 13411766468816 1000000000000 1 (665814 + 2000 + 1) = true := by
  decide +kernel

theorem w334 : walk 13414756834597 667814 203098 202895 4598789180983680 4598495029731450 2000 =
  some (203707, 203498, 4599699779545699, 4599396592434834) := by
  decide +kernel

theorem c334 : Small.chkStep 13414756834597 1000000000000 1 (667814 + 2000 + 1) = true := by
  decide +kernel

theorem w335 : walk 13417738284746 669814 203707 203498 4599699779545699 4599396592434834 2000 =
  some (204335, 204091, 4600635959409734, 4600280584646024) := by
  decide +kernel

theorem c335 : Small.chkStep 13417738284746 1000000000000 1 (669814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
