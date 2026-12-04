/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD9SmallOrbitsCore
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Candidate 28 ordinary d9 small orbits line 1

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinaryD9SmallOrbitsLine1Div {m : ℕ} (x : Fin 3 → ℤ)
    (_ : splitPrimeOrdinaryMatrix.toQuadraticForm' x = (m : ℤ))
    (_ : (m : ℤ) % 9 ∈ candidate28OrdinaryD9SmallOrbitsGood) :
    ∃ j, residueDivisibilityCheck (candidate28OrdinaryD9SmallOrbitsF1 j) 9 x = true :=
  by
  refine ⟨0, decide_eq_true ?_⟩
  have h : ∀ a b : Fin 3, candidate28OrdinaryD9SmallOrbitsF1 0 a b % 9 = 0 := by
    decide +kernel
  intro a
  change (9 : ℤ) ∣ ∑ j, candidate28OrdinaryD9SmallOrbitsF1 0 a j * x j
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (h a j)) _

end Freely290
