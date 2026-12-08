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

theorem w142 : walk 12563100028059 283814 86321 86224 4338710433852075 4338379508112338 2000 = some
  (86926, 86839, 4340834558393020, 4340538904296280) := by
  decide +kernel

theorem c142 : Small.chkStep 12563100028059 1000000000000 1 (283814 + 2000 + 1) = true := by
  decide +kernel

theorem w143 : walk 12570073192309 285814 86926 86839 4340834558393020 4340538904296280 2000 = some
  (87542, 87434, 4342982158754379, 4342613567020591) := by
  decide +kernel

theorem c143 : Small.chkStep 12570073192309 1000000000000 1 (285814 + 2000 + 1) = true := by
  decide +kernel

theorem w144 : walk 12576998068068 287814 87542 87434 4342982158754379 4342613567020591 2000 = some
  (88154, 88041, 4345101199164528, 4344715267235085) := by
  decide +kernel

theorem c144 : Small.chkStep 12576998068068 1000000000000 1 (287814 + 2000 + 1) = true := by
  decide +kernel

theorem w145 : walk 12583875319526 289814 88154 88041 4345101199164528 4344715267235085 2000 = some
  (88754, 88654, 4347164277514686, 4346823259412080) := by
  decide +kernel

theorem c145 : Small.chkStep 12583875319526 1000000000000 1 (289814 + 2000 + 1) = true := by
  decide +kernel

theorem w146 : walk 12590705597263 291814 88754 88654 4347164277514686 4346823259412080 2000 = some
  (89369, 89251, 4349264501037773, 4348862197226231) := by
  decide +kernel

theorem c146 : Small.chkStep 12590705597263 1000000000000 1 (291814 + 2000 + 1) = true := by
  decide +kernel

theorem w147 : walk 12597489538617 293814 89369 89251 4349264501037773 4348862197226231 2000 = some
  (90002, 89838, 4351411513999744, 4350853345932131) := by
  decide +kernel

theorem c147 : Small.chkStep 12597489538617 1000000000000 1 (293814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
