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

theorem w290 : walk 13273907807528 579814 176212 176274 4555633166097111 4555734574605073 2000 =
  some (176816, 176887, 4556673136132269, 4556789938071785) := by
  decide +kernel

theorem c290 : Small.chkStep 13273907807528 1000000000000 1 (579814 + 2000 + 1) = true := by
  decide +kernel

theorem w291 : walk 13277339431564 581814 176816 176887 4556673136132269 4556789938071785 2000 =
  some (177408, 177509, 4557688939152778, 4557857137629923) := by
  decide +kernel

theorem c291 : Small.chkStep 13277339431564 1000000000000 1 (581814 + 2000 + 1) = true := by
  decide +kernel

theorem w292 : walk 13280759319818 583814 177408 177509 4557688939152778 4557857137629923 2000 =
  some (178018, 178112, 4558731995609496, 4558888243557482) := by
  decide +kernel

theorem c292 : Small.chkStep 13280759319818 1000000000000 1 (583814 + 2000 + 1) = true := by
  decide +kernel

theorem w293 : walk 13284167552286 585814 178018 178112 4558731995609496 4558888243557482 2000 =
  some (178594, 178750, 4559713580669363, 4559975460602055) := by
  decide +kernel

theorem c293 : Small.chkStep 13284167552286 1000000000000 1 (585814 + 2000 + 1) = true := by
  decide +kernel

theorem w294 : walk 13287564208151 587814 178594 178750 4559713580669363 4559975460602055 2000 =
  some (179199, 179362, 4560741053207698, 4561014852087776) := by
  decide +kernel

theorem c294 : Small.chkStep 13287564208151 1000000000000 1 (587814 + 2000 + 1) = true := by
  decide +kernel

theorem w295 : walk 13290949365789 589814 179199 179362 4560741053207698 4561014852087776 2000 =
  some (179823, 179953, 4561797217905915, 4562015170981964) := by
  decide +kernel

theorem c295 : Small.chkStep 13290949365789 1000000000000 1 (589814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
