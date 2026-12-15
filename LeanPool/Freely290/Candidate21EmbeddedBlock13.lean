/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21FastMaskGroup003
public import LeanPool.Freely290.Candidate21FastMaskGroup042
public import LeanPool.Freely290.Candidate21FastMaskGroup045
public import LeanPool.Freely290.Candidate21FastMaskGroup046
public import LeanPool.Freely290.Candidate21FastMaskGroup047
public import LeanPool.Freely290.Candidate21FastMaskGroup048
public import LeanPool.Freely290.Candidate21FastMaskGroup049
public import LeanPool.Freely290.Candidate21FastMaskGroup051
public import LeanPool.Freely290.Candidate21FastMaskGroup067
public import LeanPool.Freely290.Candidate21FastMaskGroup068
public import LeanPool.Freely290.Candidate21FastMaskGroup071
public import LeanPool.Freely290.Candidate21FastMaskGroup072
public import LeanPool.Freely290.Candidate21FastMaskGroup074
public import LeanPool.Freely290.Candidate21FastMaskGroup090
public import LeanPool.Freely290.Candidate21FastShiftMask417
public import LeanPool.Freely290.Candidate21FastShiftMask418
public import LeanPool.Freely290.Candidate21FastShiftMask419
public import LeanPool.Freely290.Candidate21FastShiftMask420
public import LeanPool.Freely290.Candidate21FastShiftMask426
public import LeanPool.Freely290.Candidate21FastShiftMask427
public import LeanPool.Freely290.Candidate21FastShiftMask429
public import LeanPool.Freely290.Candidate21FastShiftMask431
public import LeanPool.Freely290.Candidate21FastShiftMask433
public import LeanPool.Freely290.Candidate21FastShiftMask436
public import LeanPool.Freely290.Candidate21FastShiftMask437
public import LeanPool.Freely290.Candidate21FastShiftMask440
public import LeanPool.Freely290.Candidate21FastShiftMask441
public import LeanPool.Freely290.Candidate21FastShiftMask443
public import LeanPool.Freely290.Candidate21FastShiftMask445
public import LeanPool.Freely290.Candidate21FullUpgradeTargets

/-! # Candidate 21 embedded block 13

Finite checks and representation data for escalation candidate 21.
-/

@[expose] public section
namespace Freely290

theorem candidate21EmbeddedBlock13 (t : Fin 32) (h : 416 + t.val < 540) :
    Universal (candidate21FullUpgradeQuadTarget ⟨416 + t.val, h⟩).toQuadraticForm' := by
  fin_cases t
  · exact candidate21GroupedFastMask416_target_universal
  · exact candidate21FastShiftMask417_target_universal
  · exact candidate21FastShiftMask418_target_universal
  · exact candidate21FastShiftMask419_target_universal
  · exact candidate21FastShiftMask420_target_universal
  · exact candidate21GroupedFastMask421_target_universal
  · exact candidate21GroupedFastMask422_target_universal
  · exact candidate21GroupedFastMask423_target_universal
  · exact candidate21GroupedFastMask424_target_universal
  · exact candidate21GroupedFastMask425_target_universal
  · exact candidate21FastShiftMask426_target_universal
  · exact candidate21FastShiftMask427_target_universal
  · exact candidate21GroupedFastMask428_target_universal
  · exact candidate21FastShiftMask429_target_universal
  · exact candidate21GroupedFastMask430_target_universal
  · exact candidate21FastShiftMask431_target_universal
  · exact candidate21GroupedFastMask432_target_universal
  · exact candidate21FastShiftMask433_target_universal
  · exact candidate21GroupedFastMask434_target_universal
  · exact candidate21GroupedFastMask435_target_universal
  · exact candidate21FastShiftMask436_target_universal
  · exact candidate21FastShiftMask437_target_universal
  · exact candidate21GroupedFastMask438_target_universal
  · exact candidate21GroupedFastMask439_target_universal
  · exact candidate21FastShiftMask440_target_universal
  · exact candidate21FastShiftMask441_target_universal
  · exact candidate21GroupedFastMask442_target_universal
  · exact candidate21FastShiftMask443_target_universal
  · exact candidate21GroupedFastMask444_target_universal
  · exact candidate21FastShiftMask445_target_universal
  · exact candidate21GroupedFastMask446_target_universal
  · exact candidate21GroupedFastMask447_target_universal

end Freely290
