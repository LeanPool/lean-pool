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

theorem w478 : walk 13772409928465 955814 290491 290578 4707570319677646 4707677375124650 2000 =
  some (291136, 291143, 4708244425587446, 4708267885956277) := by
  decide +kernel

theorem c478 : Small.chkStep 13772409928465 1000000000000 1 (955814 + 2000 + 1) = true := by
  decide +kernel

theorem w479 : walk 13774495837349 957814 291136 291143 4708244425587446 4708267885956277 2000 =
  some (291735, 291762, 4708869148200959, 4708913484440011) := by
  decide +kernel

theorem c479 : Small.chkStep 13774495837349 1000000000000 1 (957814 + 2000 + 1) = true := by
  decide +kernel

theorem w480 : walk 13776577404272 959814 291735 291762 4708869148200959 4708913484440011 2000 =
  some (292369, 292349, 4709529010225916, 4709524416576181) := by
  decide +kernel

theorem c480 : Small.chkStep 13776577404272 1000000000000 1 (959814 + 2000 + 1) = true := by
  decide +kernel

theorem w481 : walk 13778654647274 961814 292369 292349 4709529010225916 4709524416576181 2000 =
  some (292962, 292971, 4710144918075142, 4710170436034366) := by
  decide +kernel

theorem c481 : Small.chkStep 13778654647274 1000000000000 1 (961814 + 2000 + 1) = true := by
  decide +kernel

theorem w482 : walk 13780727584280 963814 292962 292971 4710144918075142 4710170436034366 2000 =
  some (293589, 293561, 4710794775090129, 4710781958339932) := by
  decide +kernel

theorem c482 : Small.chkStep 13780727584280 1000000000000 1 (963814 + 2000 + 1) = true := by
  decide +kernel

theorem w483 : walk 13782796233106 965814 293589 293561 4710794775090129 4710781958339932 2000 =
  some (294217, 294148, 4711444332117158, 4711389105568043) := by
  decide +kernel

theorem c483 : Small.chkStep 13782796233106 1000000000000 1 (965814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
