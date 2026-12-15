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

theorem w1072 : walk 14579029992382 2143814 651445 651843 4953065078764468 4953252539067531 2000 =
  some (652041, 652463, 4953342956310293, 4953541610419023) := by
  decide +kernel

theorem c1072 : Small.chkStep 14579029992382 1000000000000 1 (2143814 + 2000 + 1) = true := by
  decide +kernel

theorem w1073 : walk 14579961605094 2145814 652041 652463 4953342956310293 4953541610419023 2000 =
  some (652663, 653060, 4953632684154796, 4953819700718664) := by
  decide +kernel

theorem c1073 : Small.chkStep 14579961605094 1000000000000 1 (2145814 + 2000 + 1) = true := by
  decide +kernel

theorem w1074 : walk 14580892350711 2147814 652663 653060 4953632684154796 4953819700718664 2000 =
  some (653263, 653675, 4953911904522571, 4954105907975888) := by
  decide +kernel

theorem c1074 : Small.chkStep 14580892350711 1000000000000 1 (2147814 + 2000 + 1) = true := by
  decide +kernel

theorem w1075 : walk 14581822230847 2149814 653263 653675 4953911904522571 4954105907975888 2000 =
  some (653891, 654261, 4954203891780080, 4954378357554414) := by
  decide +kernel

theorem c1075 : Small.chkStep 14581822230847 1000000000000 1 (2149814 + 2000 + 1) = true := by
  decide +kernel

theorem w1076 : walk 14582751247109 2151814 653891 654261 4954203891780080 4954378357554414 2000 =
  some (654477, 654889, 4954476091445422, 4954670070832004) := by
  decide +kernel

theorem c1076 : Small.chkStep 14582751247109 1000000000000 1 (2151814 + 2000 + 1) = true := by
  decide +kernel

theorem w1077 : walk 14583679401101 2153814 654477 654889 4954476091445422 4954670070832004 2000 =
  some (655059, 655520, 4954746184527608, 4954962903040067) := by
  decide +kernel

theorem c1077 : Small.chkStep 14583679401101 1000000000000 1 (2153814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
