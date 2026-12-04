/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21BitPlane230
public import LeanPool.Freely290.Candidate21BitPlane251
public import LeanPool.Freely290.Candidate21BitPlane458
public import LeanPool.Freely290.Candidate21FastMaskGroup001
public import LeanPool.Freely290.Candidate21FastMaskGroup005
public import LeanPool.Freely290.Candidate21FastMaskGroup007
public import LeanPool.Freely290.Candidate21FastMaskGroup008
public import LeanPool.Freely290.Candidate21FastMaskGroup009
public import LeanPool.Freely290.Candidate21FastMaskGroup010
public import LeanPool.Freely290.Candidate21FastMaskGroup012
public import LeanPool.Freely290.Candidate21FastMaskGroup014
public import LeanPool.Freely290.Candidate21FastMaskGroup017
public import LeanPool.Freely290.Candidate21FastMaskGroup018
public import LeanPool.Freely290.Candidate21FastMaskGroup019
public import LeanPool.Freely290.Candidate21FastMaskGroup029
public import LeanPool.Freely290.Candidate21FastMaskGroup035
public import LeanPool.Freely290.Candidate21FastMaskGroup036
public import LeanPool.Freely290.Candidate21FastMaskGroup037
public import LeanPool.Freely290.Candidate21FastMaskGroup043
public import LeanPool.Freely290.Candidate21FastMaskGroup051
public import LeanPool.Freely290.Candidate21FastMaskGroup054
public import LeanPool.Freely290.Candidate21FastMaskGroup063
public import LeanPool.Freely290.Candidate21FastMaskGroup089
public import LeanPool.Freely290.Candidate21FastMaskGroup091
public import LeanPool.Freely290.Candidate21FastMaskGroup095
public import LeanPool.Freely290.Candidate21FastShiftMask526
public import LeanPool.Freely290.Candidate21FullUpgradeTargets
public import LeanPool.Freely290.Candidate21QuaternaryInclusions00
public import LeanPool.Freely290.Candidate21QuaternaryInclusions01
public import LeanPool.Freely290.Candidate21QuaternaryInclusions02

/-! # Candidate 21 embedded block 00

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

theorem candidate21EmbeddedBlock00 (t : Fin 32) (h : 0 + t.val < 540) :
    Universal (candidate21FullUpgradeQuadTarget ⟨0 + t.val, h⟩).toQuadraticForm' :=
  by
  fin_cases t
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion000Check
        candidate21BitPlane251_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion001Check
        candidate21GroupedFastMask156_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion002Check
        candidate21BitPlane251_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion003Check
        candidate21GroupedFastMask192_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion004Check
        candidate21GroupedFastMask177_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion005Check
        candidate21GroupedFastMask136_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion006Check
        candidate21GroupedFastMask150_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion007Check
        candidate21GroupedFastMask164_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion008Check
        candidate21GroupedFastMask179_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion009Check
        candidate21GroupedFastMask184_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion010Check
        candidate21GroupedFastMask216_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion011Check
        candidate21BitPlane230_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion012Check
        candidate21GroupedFastMask234_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion013Check
        candidate21GroupedFastMask138_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion014Check
        candidate21GroupedFastMask249_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion015Check
        candidate21GroupedFastMask266_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion016Check
        candidate21GroupedFastMask156_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion017Check
        candidate21GroupedFastMask285_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion018Check
        candidate21GroupedFastMask173_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion019Check
        candidate21GroupedFastMask330_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion020Check
        candidate21GroupedFastMask192_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion021Check
        candidate21GroupedFastMask201_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion022Check
        candidate21GroupedFastMask366_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion023Check
        candidate21GroupedFastMask213_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion024Check
        candidate21GroupedFastMask400_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion025Check
        candidate21GroupedFastMask447_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion026Check
        candidate21BitPlane458_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion027Check
        candidate21GroupedFastMask463_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion028Check
        candidate21GroupedFastMask278_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion029Check
        candidate21GroupedFastMask512_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion030Check
        candidate21FastShiftMask526_target_universal
  · exact
      matrixSubformCheck_universal candidate21QuaternaryInclusion031Check
        candidate21GroupedFastMask136_target_universal

end Freely290
