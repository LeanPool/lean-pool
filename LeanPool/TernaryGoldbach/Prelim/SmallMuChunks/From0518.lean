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

theorem w518 : walk 13852628100365 1035814 314942 314765 4732140163098892 4731976092238183 2000 =
  some (315564, 315357, 4732740066029353, 4732547082168172) := by
  decide +kernel

theorem c518 : Small.chkStep 13852628100365 1000000000000 1 (1035814 + 2000 + 1) = true := by
  decide +kernel

theorem w519 : walk 13854553371584 1037814 315564 315357 4732740066029353 4732547082168172 2000 =
  some (316194, 315942, 4733346520012311, 4733110229636690) := by
  decide +kernel

theorem c519 : Small.chkStep 13854553371584 1000000000000 1 (1037814 + 2000 + 1) = true := by
  decide +kernel

theorem w520 : walk 13856474943256 1039814 316194 315942 4733346520012311 4733110229636690 2000 =
  some (316792, 316556, 4733921070383313, 4733700148921146) := by
  decide +kernel

theorem c520 : Small.chkStep 13856474943256 1000000000000 1 (1039814 + 2000 + 1) = true := by
  decide +kernel

theorem w521 : walk 13858392829570 1041814 316792 316556 4733921070383313 4733700148921146 2000 =
  some (317409, 317159, 4734512727846933, 4734278397781134) := by
  decide +kernel

theorem c521 : Small.chkStep 13858392829570 1000000000000 1 (1041814 + 2000 + 1) = true := by
  decide +kernel

theorem w522 : walk 13860307044636 1043814 317409 317159 4734512727846933 4734278397781134 2000 =
  some (318016, 317768, 4735093695003650, 4734861272577626) := by
  decide +kernel

theorem c522 : Small.chkStep 13860307044636 1000000000000 1 (1043814 + 2000 + 1) = true := by
  decide +kernel

theorem w523 : walk 13862217602483 1045814 318016 317768 4735093695003650 4734861272577626 2000 =
  some (318628, 318369, 4735678341577704, 4735435381337467) := by
  decide +kernel

theorem c523 : Small.chkStep 13862217602483 1000000000000 1 (1045814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
