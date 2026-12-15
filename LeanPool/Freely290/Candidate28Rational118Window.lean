/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Tail
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR128Via512

/-! # Candidate 28 rational 118 window

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

private def candidate28Rational118WindowC : SplitBinaryQuartic :=
  ⟨-1, -1, 0, -1, 5, -3, 10⟩
private def candidate28Rational118WindowPairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
    (3, 1), (3, 0), (2, 2), (-1, 2), (-3, 1), (4, 1), (4, 0), (1, 3), (2, 3), (0, 3),
    (3, 3)]
private def candidate28Rational118WindowTail :
    PeriodicShiftTailRepresentation candidate28Rational118WindowC.matrix :=
  candidate28Rational118Tail.toPeriodicShiftTail
private theorem candidate28Rational118WindowCost :
    ∀ r, candidate28Rational118WindowTail.cost r ≤ 16380 := by decide +kernel

theorem candidate28Rational118Window_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate28Rational118Matrix.toQuadraticForm') : Universal Q := by
  exact
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate28Rational118WindowC candidate28Rational118WindowTail
      sharedBinaryWindowBasisR128Via512 16380 12 candidate28Rational118WindowPairs
      splitPrimeWindowExceptions candidate28Rational118WindowCost
      (fun e he _ ↦ splitPrimeWindowException_mem e he) (by decide +kernel) hc f hf

end Freely290
