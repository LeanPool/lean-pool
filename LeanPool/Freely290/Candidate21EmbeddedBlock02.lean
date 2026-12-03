/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21FastMaskGroup000
public import LeanPool.Freely290.Candidate21FastMaskGroup001
public import LeanPool.Freely290.Candidate21FastMaskGroup018
public import LeanPool.Freely290.Candidate21FastMaskGroup020
public import LeanPool.Freely290.Candidate21FastMaskGroup021
public import LeanPool.Freely290.Candidate21FastMaskGroup023
public import LeanPool.Freely290.Candidate21FastMaskGroup024
public import LeanPool.Freely290.Candidate21FastMaskGroup026
public import LeanPool.Freely290.Candidate21FastMaskGroup028
public import LeanPool.Freely290.Candidate21FastMaskGroup029
public import LeanPool.Freely290.Candidate21FastMaskGroup030
public import LeanPool.Freely290.Candidate21FastMaskGroup031
public import LeanPool.Freely290.Candidate21FastMaskGroup033
public import LeanPool.Freely290.Candidate21FastMaskGroup034
public import LeanPool.Freely290.Candidate21FastMaskGroup036
public import LeanPool.Freely290.Candidate21FastMaskGroup037
public import LeanPool.Freely290.Candidate21FastMaskGroup044
public import LeanPool.Freely290.Candidate21FastMaskGroup049
public import LeanPool.Freely290.Candidate21FastMaskGroup052
public import LeanPool.Freely290.Candidate21FastMaskGroup059
public import LeanPool.Freely290.Candidate21FastMaskGroup066
public import LeanPool.Freely290.Candidate21FastMaskGroup080
public import LeanPool.Freely290.Candidate21FastMaskGroup089
public import LeanPool.Freely290.Candidate21FastMaskGroup094
public import LeanPool.Freely290.Candidate21FastMaskGroup097
public import LeanPool.Freely290.Candidate21FastShiftMask259
public import LeanPool.Freely290.Candidate21FastShiftMask281
public import LeanPool.Freely290.Candidate21FastShiftMask345
public import LeanPool.Freely290.Candidate21FastShiftMask375
public import LeanPool.Freely290.Candidate21FullUpgradeTargets
public import LeanPool.Freely290.Candidate21QuaternaryInclusions05
public import LeanPool.Freely290.Candidate21QuaternaryInclusions06
public import LeanPool.Freely290.Candidate21QuaternaryInclusions07

/-! # Candidate 21 embedded block 02

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

theorem candidate21EmbeddedBlock02 (t : Fin 32) (h : 64 + t.val < 540) :
    Universal (candidate21FullUpgradeQuadTarget ⟨64 + t.val, h⟩).toQuadraticForm' :=
  by
  fin_cases t
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion064Check
        candidate21FastShiftMask259_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion065Check
        candidate21GroupedFastMask261_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion066Check
        candidate21GroupedFastMask266_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion067Check
        candidate21GroupedFastMask270_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion068Check
        candidate21GroupedFastMask275_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion069Check
        candidate21GroupedFastMask280_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion070Check
        candidate21FastShiftMask281_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion071Check
        candidate21GroupedFastMask285_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion072Check
        candidate21GroupedFastMask288_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion073Check
        candidate21GroupedFastMask302_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion074Check
        candidate21GroupedFastMask305_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion075Check
        candidate21GroupedFastMask306_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion076Check
        candidate21GroupedFastMask312_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion077Check
        candidate21GroupedFastMask317_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion078Check
        candidate21GroupedFastMask321_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion079Check
        candidate21GroupedFastMask326_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion080Check
        candidate21GroupedFastMask330_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion081Check
        candidate21GroupedFastMask331_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion082Check
        candidate21GroupedFastMask338_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion083Check
        candidate21GroupedFastMask341_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion084Check
        candidate21GroupedFastMask342_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion085Check
        candidate21FastShiftMask345_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion086Check
        candidate21GroupedFastMask347_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion087Check
        candidate21GroupedFastMask352_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion088Check
        candidate21GroupedFastMask355_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion089Check
        candidate21GroupedFastMask357_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion090Check
        candidate21GroupedFastMask362_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion091Check
        candidate21GroupedFastMask366_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion092Check
        candidate21GroupedFastMask371_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion093Check
        candidate21FastShiftMask375_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion094Check
        candidate21GroupedFastMask376_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion095Check
        candidate21GroupedFastMask380_target_universal

end Freely290
