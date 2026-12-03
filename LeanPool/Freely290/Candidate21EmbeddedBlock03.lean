/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21BitPlane458
public import LeanPool.Freely290.Candidate21FastMaskGroup000
public import LeanPool.Freely290.Candidate21FastMaskGroup039
public import LeanPool.Freely290.Candidate21FastMaskGroup041
public import LeanPool.Freely290.Candidate21FastMaskGroup043
public import LeanPool.Freely290.Candidate21FastMaskGroup045
public import LeanPool.Freely290.Candidate21FastMaskGroup046
public import LeanPool.Freely290.Candidate21FastMaskGroup047
public import LeanPool.Freely290.Candidate21FastMaskGroup048
public import LeanPool.Freely290.Candidate21FastMaskGroup049
public import LeanPool.Freely290.Candidate21FastMaskGroup051
public import LeanPool.Freely290.Candidate21FastMaskGroup053
public import LeanPool.Freely290.Candidate21FastMaskGroup054
public import LeanPool.Freely290.Candidate21FastMaskGroup057
public import LeanPool.Freely290.Candidate21FastMaskGroup059
public import LeanPool.Freely290.Candidate21FastMaskGroup061
public import LeanPool.Freely290.Candidate21FastMaskGroup063
public import LeanPool.Freely290.Candidate21FastMaskGroup068
public import LeanPool.Freely290.Candidate21FastMaskGroup072
public import LeanPool.Freely290.Candidate21FastMaskGroup073
public import LeanPool.Freely290.Candidate21FastMaskGroup074
public import LeanPool.Freely290.Candidate21FastMaskGroup079
public import LeanPool.Freely290.Candidate21FastMaskGroup082
public import LeanPool.Freely290.Candidate21FastMaskGroup087
public import LeanPool.Freely290.Candidate21FastMaskGroup090
public import LeanPool.Freely290.Candidate21FastShiftMask397
public import LeanPool.Freely290.Candidate21FastShiftMask426
public import LeanPool.Freely290.Candidate21FastShiftMask508
public import LeanPool.Freely290.Candidate21FullUpgradeTargets
public import LeanPool.Freely290.Candidate21QuaternaryInclusions08
public import LeanPool.Freely290.Candidate21QuaternaryInclusions09
public import LeanPool.Freely290.Candidate21QuaternaryInclusions10

/-! # Candidate 21 embedded block 03

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

theorem candidate21EmbeddedBlock03 (t : Fin 32) (h : 96 + t.val < 540) :
    Universal (candidate21FullUpgradeQuadTarget ⟨96 + t.val, h⟩).toQuadraticForm' :=
  by
  fin_cases t
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion096Check
        candidate21GroupedFastMask383_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion097Check
        candidate21FastShiftMask397_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion098Check
        candidate21GroupedFastMask400_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion099Check
        candidate21GroupedFastMask401_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion100Check
        candidate21GroupedFastMask407_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion101Check
        candidate21GroupedFastMask412_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion102Check
        candidate21GroupedFastMask416_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion103Check
        candidate21GroupedFastMask421_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion104Check
        candidate21GroupedFastMask425_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion105Check
        candidate21FastShiftMask426_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion106Check
        candidate21GroupedFastMask432_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion107Check
        candidate21GroupedFastMask434_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion108Check
        candidate21GroupedFastMask435_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion109Check
        candidate21GroupedFastMask438_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion110Check
        candidate21GroupedFastMask439_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion111Check
        candidate21GroupedFastMask444_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion112Check
        candidate21GroupedFastMask447_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion113Check
        candidate21GroupedFastMask449_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion114Check
        candidate21GroupedFastMask454_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion115Check
        candidate21BitPlane458_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion116Check
        candidate21GroupedFastMask463_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion117Check
        candidate21GroupedFastMask468_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion118Check
        candidate21GroupedFastMask469_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion119Check
        candidate21GroupedFastMask473_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion120Check
        candidate21GroupedFastMask476_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion121Check
        candidate21GroupedFastMask490_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion122Check
        candidate21GroupedFastMask493_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion123Check
        candidate21GroupedFastMask494_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion124Check
        candidate21GroupedFastMask500_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion125Check
        candidate21GroupedFastMask504_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion126Check
        candidate21FastShiftMask508_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion127Check
        candidate21GroupedFastMask512_target_universal

end Freely290
