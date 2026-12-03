/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23PrimeRational534CyclicTail
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR16

/-! # Candidate 23 prime rational 534 cyclic window

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

private def candidate23PrimeRational534CyclicWindowC : SplitBinaryQuartic :=
  ⟨-2, -6, -1, -1, 5, 15, 31⟩
private def candidate23PrimeRational534CyclicWindowPairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (-1, 1), (-2, 1), (0, 1), (-3, 1)]
private def candidate23PrimeRational534CyclicWindowTail :
    PeriodicShiftTailRepresentation candidate23PrimeRational534CyclicWindowC.matrix :=
  candidate23PrimeRational534CyclicTail
private theorem candidate23PrimeRational534CyclicWindowCost :
    ∀ r, candidate23PrimeRational534CyclicWindowTail.cost r ≤ 252 := by decide +kernel

theorem candidate23PrimeRational534CyclicWindow_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate23PrimeRational534Matrix.toQuadraticForm') : Universal Q :=
  by
  exact
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate23PrimeRational534CyclicWindowC candidate23PrimeRational534CyclicWindowTail
      sharedBinaryWindowBasisR16 252 6 candidate23PrimeRational534CyclicWindowPairs
      splitPrimeWindowExceptions candidate23PrimeRational534CyclicWindowCost
      (fun e he _ ↦ splitPrimeWindowException_mem e he) (by decide +kernel) hc f hf

end Freely290
