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

theorem w578 : walk 13962045167451 1155814 351365 351270 4765414417112068 4765320225500949 2000 =
  some (351967, 351886, 4765934793129507, 4765852739257134) := by
  decide +kernel

theorem c578 : Small.chkStep 13962045167451 1000000000000 1 (1155814 + 2000 + 1) = true := by
  decide +kernel

theorem w579 : walk 13963771068918 1157814 351967 351886 4765934793129507 4765852739257134 2000 =
  some (352564, 352505, 4766449963094335, 4766386914612284) := by
  decide +kernel

theorem c579 : Small.chkStep 13963771068918 1000000000000 1 (1157814 + 2000 + 1) = true := by
  decide +kernel

theorem w580 : walk 13965493996782 1159814 352564 352505 4766449963094335 4766386914612284 2000 =
  some (353137, 353150, 4766943584803193, 4766942556174222) := by
  decide +kernel

theorem c580 : Small.chkStep 13965493996782 1000000000000 1 (1159814 + 2000 + 1) = true := by
  decide +kernel

theorem w581 : walk 13967213961270 1161814 353137 353150 4766943584803193 4766942556174222 2000 =
  some (353729, 353772, 4767452695489227, 4767477462862230) := by
  decide +kernel

theorem c581 : Small.chkStep 13967213961270 1000000000000 1 (1161814 + 2000 + 1) = true := by
  decide +kernel

theorem w582 : walk 13968930972559 1163814 353729 353772 4767452695489227 4767477462862230 2000 =
  some (354327, 354394, 4767966082782934, 4768011452337248) := by
  decide +kernel

theorem c582 : Small.chkStep 13968930972559 1000000000000 1 (1163814 + 2000 + 1) = true := by
  decide +kernel

theorem w583 : walk 13970645040773 1165814 354327 354394 4767966082782934 4768011452337248 2000 =
  some (354948, 354989, 4768498293875749, 4768521393461891) := by
  decide +kernel

theorem c583 : Small.chkStep 13970645040773 1000000000000 1 (1165814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
