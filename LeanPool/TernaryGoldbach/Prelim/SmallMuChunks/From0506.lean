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

theorem w506 : walk 13829231001593 1011814 307650 307460 4725018249324029 4724839799540618 2000 =
  some (308251, 308076, 4725611634722412, 4725448017235298) := by
  decide +kernel

theorem c506 : Small.chkStep 13829231001593 1000000000000 1 (1011814 + 2000 + 1) = true := by
  decide +kernel

theorem w507 : walk 13831201804793 1013814 308251 308076 4725611634722412 4725448017235298 2000 =
  some (308859, 308688, 4726210767824868, 4726051077238764) := by
  decide +kernel

theorem c507 : Small.chkStep 13831201804793 1000000000000 1 (1013814 + 2000 + 1) = true := by
  decide +kernel

theorem w508 : walk 13833168731567 1015814 308859 308688 4726210767824868 4726051077238764 2000 =
  some (309446, 309318, 4726788057543494, 4726670662256741) := by
  decide +kernel

theorem c508 : Small.chkStep 13833168731567 1000000000000 1 (1015814 + 2000 + 1) = true := by
  decide +kernel

theorem w509 : walk 13835131797134 1017814 309446 309318 4726788057543494 4726670662256741 2000 =
  some (310039, 309944, 4727370120775038, 4727285086628767) := by
  decide +kernel

theorem c509 : Small.chkStep 13835131797134 1000000000000 1 (1017814 + 2000 + 1) = true := by
  decide +kernel

theorem w510 : walk 13837091016623 1019814 310039 309944 4727370120775038 4727285086628767 2000 =
  some (310624, 310573, 4727943201943070, 4727901251411539) := by
  decide +kernel

theorem c510 : Small.chkStep 13837091016623 1000000000000 1 (1019814 + 2000 + 1) = true := by
  decide +kernel

theorem w511 : walk 13839046405076 1021814 310624 310573 4727943201943070 4727901251411539 2000 =
  some (311232, 311185, 4728537650527585, 4728499592233951) := by
  decide +kernel

theorem c511 : Small.chkStep 13839046405076 1000000000000 1 (1021814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
