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

theorem w566 : walk 13941098611816 1131814 344045 344009 4759014992872253 4758971516820323 2000 =
  some (344627, 344640, 4759528755019891, 4759528535462947) := by
  decide +kernel

theorem c566 : Small.chkStep 13941098611816 1000000000000 1 (1131814 + 2000 + 1) = true := by
  decide +kernel

theorem w567 : walk 13942861014082 1133814 344627 344640 4759528755019891 4759528535462947 2000 =
  some (345229, 345253, 4760059230742458, 4760068722410381) := by
  decide +kernel

theorem c567 : Small.chkStep 13942861014082 1000000000000 1 (1133814 + 2000 + 1) = true := by
  decide +kernel

theorem w568 : walk 13944620315751 1135814 345229 345253 4760059230742458 4760068722410381 2000 =
  some (345820, 345877, 4760579099389997, 4760617629546090) := by
  decide +kernel

theorem c568 : Small.chkStep 13944620315751 1000000000000 1 (1135814 + 2000 + 1) = true := by
  decide +kernel

theorem w569 : walk 13946376527712 1137814 345820 345877 4760579099389997 4760617629546090 2000 =
  some (346448, 346466, 4761130552717342, 4761134832989123) := by
  decide +kernel

theorem c569 : Small.chkStep 13946376527712 1000000000000 1 (1137814 + 2000 + 1) = true := by
  decide +kernel

theorem w570 : walk 13948129660799 1139814 346448 346466 4761130552717342 4761134832989123 2000 =
  some (347055, 347076, 4761662635462783, 4761669531315657) := by
  decide +kernel

theorem c570 : Small.chkStep 13948129660799 1000000000000 1 (1139814 + 2000 + 1) = true := by
  decide +kernel

theorem w571 : walk 13949879725789 1141814 347055 347076 4761662635462783 4761669531315657 2000 =
  some (347659, 347681, 4762191165154350, 4762198916015565) := by
  decide +kernel

theorem c571 : Small.chkStep 13949879725789 1000000000000 1 (1141814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
