/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD55SmallOrbitsCore
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Candidate 26 ordinary d55 small orbits line 3

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinaryD55SmallOrbitsLine3Div {m : ℕ} (x : Fin 3 → ℤ)
    (_ : splitPrimeOrdinaryMatrix.toQuadraticForm' x = (m : ℤ))
    (_ : (m : ℤ) % 55 ∈ candidate26OrdinaryD55SmallOrbitsGood) :
    ∃ j, residueDivisibilityCheck (candidate26OrdinaryD55SmallOrbitsF3 j) 55 x = true :=
  by
  refine ⟨0, decide_eq_true ?_⟩
  have h : ∀ a b : Fin 3, candidate26OrdinaryD55SmallOrbitsF3 0 a b % 55 = 0 := by
    decide +kernel
  intro a
  change (55 : ℤ) ∣ ∑ j, candidate26OrdinaryD55SmallOrbitsF3 0 a j * x j
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (h a j)) _

end Freely290
