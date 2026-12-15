/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt146Tail
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR16

/-! # Candidate 28 fullalt 146 window

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

private def candidate28Fullalt146WindowC : SplitBinaryQuartic :=
  ⟨-1, -4, 0, 0, 5, -1, 10⟩
private def candidate28Fullalt146WindowPairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (-1, 1), (1, 2)]
private def candidate28Fullalt146WindowTail :
    PeriodicShiftTailRepresentation candidate28Fullalt146WindowC.matrix :=
  candidate28Fullalt146Tail.toPeriodicShiftTail
private theorem candidate28Fullalt146WindowCost :
    ∀ r, candidate28Fullalt146WindowTail.cost r ≤ 70 := by decide +kernel

theorem candidate28Fullalt146Window_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate28Fullalt146Matrix.toQuadraticForm') : Universal Q := by
  exact
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate28Fullalt146WindowC candidate28Fullalt146WindowTail
      sharedBinaryWindowBasisR16 70 5 candidate28Fullalt146WindowPairs
      splitPrimeWindowExceptions candidate28Fullalt146WindowCost
      (fun e he _ ↦ splitPrimeWindowException_mem e he) (by decide +kernel) hc f hf

end Freely290
