/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD221PairCore

/-! # Candidate 28 ordinary d221 orbit 0

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinaryD221Orbit0Div {m : ℕ} (x : Fin 3 → ℤ)
    (_ : splitPrimeOrdinaryMatrix.toQuadraticForm' x = (m : ℤ))
    (_ : (m : ℤ) % 221 ∈ candidate28OrdinaryD221Good) :
    ∃ j, residueDivisibilityCheck (candidate28OrdinaryD221F0 j) 221 x = true :=
  by
  refine ⟨0, decide_eq_true ?_⟩
  have h : ∀ a b : Fin 3, candidate28OrdinaryD221F0 0 a b % 221 = 0 :=
    by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  intro a
  change (221 : ℤ) ∣ ∑ j, candidate28OrdinaryD221F0 0 a j * x j
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (h a j)) _

end Freely290
