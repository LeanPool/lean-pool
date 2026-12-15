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

theorem w57 : walk 11659749370063 113814 34632 34562 4061099218821447 4060499004336996 2000 = some
  (35251, 35161, 4066491315228789, 4065715482305189) := by
  decide +kernel

theorem c57 : Small.chkStep 11659749370063 1000000000000 1 (113814 + 2000 + 1) = true := by
  decide +kernel

theorem w58 : walk 11676870877213 115814 35251 35161 4066491315228789 4065715482305189 2000 = some
  (35851, 35770, 4071627786588149, 4070928709854171) := by
  decide +kernel

theorem c58 : Small.chkStep 11676870877213 1000000000000 1 (115814 + 2000 + 1) = true := by
  decide +kernel

theorem w59 : walk 11693704166164 117814 35851 35770 4071627786588149 4070928709854171 2000 = some
  (36476, 36360, 4076888577809030, 4075893899895206) := by
  decide +kernel

theorem c59 : Small.chkStep 11693704166164 1000000000000 1 (117814 + 2000 + 1) = true := by
  decide +kernel

theorem w60 : walk 11710258780047 119814 36476 36360 4076888577809030 4075893899895206 2000 = some
  (37054, 36998, 4081673293077837, 4081174419689981) := by
  decide +kernel

theorem c60 : Small.chkStep 11710258780047 1000000000000 1 (119814 + 2000 + 1) = true := by
  decide +kernel

theorem w61 : walk 11726543795727 121814 37054 36998 4081673293077837 4081174419689981 2000 = some
  (37648, 37622, 4086509799661936, 4086255044081907) := by
  decide +kernel

theorem c61 : Small.chkStep 11726543795727 1000000000000 1 (121814 + 2000 + 1) = true := by
  decide +kernel

theorem w62 : walk 11742567853698 123814 37648 37622 4086509799661936 4086255044081907 2000 = some
  (38244, 38247, 4091285493542891, 4091262043194954) := by
  decide +kernel

theorem c62 : Small.chkStep 11742567853698 1000000000000 1 (123814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
