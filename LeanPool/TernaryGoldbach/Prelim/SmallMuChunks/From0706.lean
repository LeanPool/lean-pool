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

theorem w706 : walk 14161802283187 1411814 429078 429197 4826143436279159 4826228487782021 2000 =
  some (429693, 429800, 4826578735323701, 4826655296390003) := by
  decide +kernel

theorem c706 : Small.chkStep 14161802283187 1000000000000 1 (1411814 + 2000 + 1) = true := by
  decide +kernel

theorem w707 : walk 14163215895803 1413814 429693 429800 4826578735323701 4826655296390003 2000 =
  some (430350, 430361, 4827043106761840, 4827051814519186) := by
  decide +kernel

theorem c707 : Small.chkStep 14163215895803 1000000000000 1 (1413814 + 2000 + 1) = true := by
  decide +kernel

theorem w708 : walk 14164627512938 1415814 430350 430361 4827043106761840 4827051814519186 2000 =
  some (430945, 430980, 4827463064073556, 4827488708330391) := by
  decide +kernel

theorem c708 : Small.chkStep 14164627512938 1000000000000 1 (1415814 + 2000 + 1) = true := by
  decide +kernel

theorem w709 : walk 14166037140220 1417814 430945 430980 4827463064073556 4827488708330391 2000 =
  some (431566, 431576, 4827900749111184, 4827908779165224) := by
  decide +kernel

theorem c709 : Small.chkStep 14166037140220 1000000000000 1 (1417814 + 2000 + 1) = true := by
  decide +kernel

theorem w710 : walk 14167444783249 1419814 431566 431576 4827900749111184 4827908779165224 2000 =
  some (432185, 432170, 4828336415469779, 4828326848866125) := by
  decide +kernel

theorem c710 : Small.chkStep 14167444783249 1000000000000 1 (1419814 + 2000 + 1) = true := by
  decide +kernel

theorem w711 : walk 14168850447604 1421814 432185 432170 4828336415469779 4828326848866125 2000 =
  some (432817, 432752, 4828780610219851, 4828735892567317) := by
  decide +kernel

theorem c711 : Small.chkStep 14168850447604 1000000000000 1 (1421814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
