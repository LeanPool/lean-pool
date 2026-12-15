/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21BitPlane230
public import LeanPool.Freely290.Candidate21BitPlane251
public import LeanPool.Freely290.Candidate21FastMaskGroup004
public import LeanPool.Freely290.Candidate21FastMaskGroup005
public import LeanPool.Freely290.Candidate21FastMaskGroup006
public import LeanPool.Freely290.Candidate21FastMaskGroup007
public import LeanPool.Freely290.Candidate21FastMaskGroup008
public import LeanPool.Freely290.Candidate21FastMaskGroup009
public import LeanPool.Freely290.Candidate21FastMaskGroup011
public import LeanPool.Freely290.Candidate21FastMaskGroup012
public import LeanPool.Freely290.Candidate21FastMaskGroup013
public import LeanPool.Freely290.Candidate21FastMaskGroup014
public import LeanPool.Freely290.Candidate21FastMaskGroup015
public import LeanPool.Freely290.Candidate21FastMaskGroup017
public import LeanPool.Freely290.Candidate21FastMaskGroup025
public import LeanPool.Freely290.Candidate21FastMaskGroup028
public import LeanPool.Freely290.Candidate21FastMaskGroup035
public import LeanPool.Freely290.Candidate21FastMaskGroup037
public import LeanPool.Freely290.Candidate21FastMaskGroup040
public import LeanPool.Freely290.Candidate21FastMaskGroup088
public import LeanPool.Freely290.Candidate21FastMaskGroup092
public import LeanPool.Freely290.Candidate21FastMaskGroup095
public import LeanPool.Freely290.Candidate21FastMaskGroup097
public import LeanPool.Freely290.Candidate21FastShiftMask170
public import LeanPool.Freely290.Candidate21FullUpgradeTargets
public import LeanPool.Freely290.Candidate21QuaternaryInclusions02
public import LeanPool.Freely290.Candidate21QuaternaryInclusions03
public import LeanPool.Freely290.Candidate21QuaternaryInclusions04
public import LeanPool.Freely290.Candidate21QuaternaryInclusions05

/-! # Candidate 21 embedded block 01

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

theorem candidate21EmbeddedBlock01 (t : Fin 32) (h : 32 + t.val < 540) :
    Universal (candidate21FullUpgradeQuadTarget ⟨32 + t.val, h⟩).toQuadraticForm' :=
  by
  fin_cases t
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion032Check
        candidate21GroupedFastMask139_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion033Check
        candidate21GroupedFastMask140_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion034Check
        candidate21GroupedFastMask147_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion035Check
        candidate21GroupedFastMask150_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion036Check
        candidate21GroupedFastMask151_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion037Check
        candidate21GroupedFastMask154_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion038Check
        candidate21GroupedFastMask156_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion039Check
        candidate21GroupedFastMask161_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion040Check
        candidate21GroupedFastMask164_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion041Check
        candidate21GroupedFastMask166_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion042Check
        candidate21FastShiftMask170_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion043Check
        candidate21GroupedFastMask174_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion044Check
        candidate21GroupedFastMask179_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion045Check
        candidate21GroupedFastMask184_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion046Check
        candidate21GroupedFastMask185_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion047Check
        candidate21GroupedFastMask189_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion048Check
        candidate21GroupedFastMask192_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion049Check
        candidate21GroupedFastMask206_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion050Check
        candidate21GroupedFastMask209_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion051Check
        candidate21GroupedFastMask210_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion052Check
        candidate21GroupedFastMask216_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion053Check
        candidate21GroupedFastMask221_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion054Check
        candidate21GroupedFastMask225_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion055Check
        candidate21BitPlane230_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion056Check
        candidate21GroupedFastMask234_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion057Check
        candidate21GroupedFastMask235_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion058Check
        candidate21GroupedFastMask242_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion059Check
        candidate21GroupedFastMask245_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion060Check
        candidate21GroupedFastMask246_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion061Check
        candidate21GroupedFastMask249_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion062Check
        candidate21BitPlane251_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion063Check
        candidate21GroupedFastMask256_target_universal

end Freely290
