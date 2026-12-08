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

theorem w530 : walk 13875490266936 1059814 322324 321976 4739185797881086 4738858084368177 2000 =
  some (322942, 322572, 4739768363778839, 4739419920022289) := by
  decide +kernel

theorem c530 : Small.chkStep 13875490266936 1000000000000 1 (1059814 + 2000 + 1) = true := by
  decide +kernel

theorem w531 : walk 13877372062541 1061814 322942 322572 4739768363778839 4739419920022289 2000 =
  some (323550, 323179, 4740340450996986, 4739991025135421) := by
  decide +kernel

theorem c531 : Small.chkStep 13877372062541 1000000000000 1 (1061814 + 2000 + 1) = true := by
  decide +kernel

theorem w532 : walk 13879250323640 1063814 323550 323179 4740340450996986 4739991025135421 2000 =
  some (324180, 323757, 4740932095517463, 4740533848179156) := by
  decide +kernel

theorem c532 : Small.chkStep 13879250323640 1000000000000 1 (1063814 + 2000 + 1) = true := by
  decide +kernel

theorem w533 : walk 13881125063488 1065814 324180 323757 4740932095517463 4740533848179156 2000 =
  some (324772, 324383, 4741487026092427, 4741120637588395) := by
  decide +kernel

theorem c533 : Small.chkStep 13881125063488 1000000000000 1 (1065814 + 2000 + 1) = true := by
  decide +kernel

theorem w534 : walk 13882996295263 1067814 324772 324383 4741487026092427 4741120637588395 2000 =
  some (325370, 325005, 4742046526314833, 4741702587732902) := by
  decide +kernel

theorem c534 : Small.chkStep 13882996295263 1000000000000 1 (1067814 + 2000 + 1) = true := by
  decide +kernel

theorem w535 : walk 13884864032067 1069814 325370 325005 4742046526314833 4741702587732902 2000 =
  some (325961, 325626, 4742598439048348, 4742282524283238) := by
  decide +kernel

theorem c535 : Small.chkStep 13884864032067 1000000000000 1 (1069814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
