/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD247PairCore

/-! # Candidate 26 ordinary d247 orbit 3

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinaryD247Orbit3Div {m : ℕ} (x : Fin 3 → ℤ)
    (_ : splitPrimeOrdinaryMatrix.toQuadraticForm' x = (m : ℤ))
    (_ : (m : ℤ) % 247 ∈ candidate26OrdinaryD247Good) :
    ∃ j, residueDivisibilityCheck (candidate26OrdinaryD247F3 j) 247 x = true :=
  by
  refine ⟨0, decide_eq_true ?_⟩
  have h : ∀ a b : Fin 3, candidate26OrdinaryD247F3 0 a b % 247 = 0 :=
    by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  intro a
  change (247 : ℤ) ∣ ∑ j, candidate26OrdinaryD247F3 0 a j * x j
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (h a j)) _

end Freely290
