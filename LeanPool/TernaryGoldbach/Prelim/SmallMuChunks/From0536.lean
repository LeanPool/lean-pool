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

theorem w536 : walk 13886728286934 1071814 325961 325626 4742598439048348 4742282524283238 2000 =
  some (326584, 326222, 4743179145797293, 4742838080450853) := by
  decide +kernel

theorem c536 : Small.chkStep 13886728286934 1000000000000 1 (1071814 + 2000 + 1) = true := by
  decide +kernel

theorem w537 : walk 13888589072821 1073814 326584 326222 4743179145797293 4742838080450853 2000 =
  some (327171, 326854, 4743725304849911, 4743426072022807) := by
  decide +kernel

theorem c537 : Small.chkStep 13888589072821 1000000000000 1 (1073814 + 2000 + 1) = true := by
  decide +kernel

theorem w538 : walk 13890446402613 1075814 327171 326854 4743725304849911 4743426072022807 2000 =
  some (327795, 327446, 4744304802496869, 4743975830056203) := by
  decide +kernel

theorem c538 : Small.chkStep 13890446402613 1000000000000 1 (1075814 + 2000 + 1) = true := by
  decide +kernel

theorem w539 : walk 13892300289126 1077814 327795 327446 4744304802496869 4743975830056203 2000 =
  some (328383, 328072, 4744849850922008, 4744556090540823) := by
  decide +kernel

theorem c539 : Small.chkStep 13892300289126 1000000000000 1 (1077814 + 2000 + 1) = true := by
  decide +kernel

theorem w540 : walk 13894150745103 1079814 328383 328072 4744849850922008 4744556090540823 2000 =
  some (328962, 328706, 4745385555369232, 4745142689326779) := by
  decide +kernel

theorem c540 : Small.chkStep 13894150745103 1000000000000 1 (1079814 + 2000 + 1) = true := by
  decide +kernel

theorem w541 : walk 13895997783216 1081814 328962 328706 4745385555369232 4745142689326779 2000 =
  some (329569, 329312, 4745946115549095, 4745702354260786) := by
  decide +kernel

theorem c541 : Small.chkStep 13895997783216 1000000000000 1 (1081814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
