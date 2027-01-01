/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FastUniformization
/-! # C153 v0.11, (D1) for the fast factor of (22) -/

@[expose] public section

open scoped Matrix.Norms.Operator NNReal lp

namespace C153.FastSmoothing

/-- The bound (D1) holds at every positive real time on the physical fast
factor of the printed four-state family, with the printed initialization.
The Fourier identity identifies the integer mass with the marked semigroup
on the full unit circle, not only at one parity point. -/
theorem four_state_fast_D1_eq22 {s t : ℝ≥0} (hs : 6 ≤ s) (ht : 0 < t) :
    ‖diffTwo (diffTwo (fastLaw s (s ^ 3) t))‖ ≤ 5 / ((s : ℝ) * t) ∧
    ∀ z : ℂ, ∀ hz : ‖z‖ = 1,
      massFourier z hz (fastLaw s (s ^ 3) t) =
        observe ((s : ℝ) / ((s : ℝ) + ((s ^ 3 : ℝ≥0) : ℝ)))
          (NormedSpace.exp (((t : ℝ) : ℂ) • fastGenerator (s : ℝ) ((s ^ 3 : ℝ≥0) : ℝ) z)) := by
  have hs₀ : 0 < s := (by norm_num : 0 < (6 : ℝ≥0)).trans_le hs
  exact ⟨four_state_fast_smoothing hs ht, fun z hz ↦
    fastLaw_fourier_eq_physical hs₀ (pow_pos hs₀ _) z hz⟩

end C153.FastSmoothing
