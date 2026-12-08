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

theorem w1012 : walk 14521482647510 2023814 614994 615362 4935567437868565 4935741262074311 2000 =
  some (615631, 615939, 4935882036052021, 4936026225766177) := by
  decide +kernel

theorem c1012 : Small.chkStep 14521482647510 1000000000000 1 (2023814 + 2000 + 1) = true := by
  decide +kernel

theorem w1013 : walk 14522469417473 2025814 615631 615939 4935882036052021 4936026225766177 2000 =
  some (616239, 616550, 4936182016180395, 4936327681626134) := by
  decide +kernel

theorem c1013 : Small.chkStep 14522469417473 1000000000000 1 (2025814 + 2000 + 1) = true := by
  decide +kernel

theorem w1014 : walk 14523455214680 2027814 616239 616550 4936182016180395 4936327681626134 2000 =
  some (616831, 617173, 4936473813069870, 4936634756246497) := by
  decide +kernel

theorem c1014 : Small.chkStep 14523455214680 1000000000000 1 (2027814 + 2000 + 1) = true := by
  decide +kernel

theorem w1015 : walk 14524440041049 2029814 616831 617173 4936473813069870 4936634756246497 2000 =
  some (617432, 617786, 4936769749153289, 4936936609417409) := by
  decide +kernel

theorem c1015 : Small.chkStep 14524440041049 1000000000000 1 (2029814 + 2000 + 1) = true := by
  decide +kernel

theorem w1016 : walk 14525423898489 2031814 617432 617786 4936769749153289 4936936609417409 2000 =
  some (618005, 618431, 4937051622826083, 4937253903858073) := by
  decide +kernel

theorem c1016 : Small.chkStep 14525423898489 1000000000000 1 (2031814 + 2000 + 1) = true := by
  decide +kernel

theorem w1017 : walk 14526406788904 2033814 618005 618431 4937051622826083 4937253903858073 2000 =
  some (618621, 619027, 4937354352201498, 4937546806989257) := by
  decide +kernel

theorem c1017 : Small.chkStep 14526406788904 1000000000000 1 (2033814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
