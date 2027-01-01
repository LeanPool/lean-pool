/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogChainRule
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogMeanOscillation
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.MomentComparison
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs

/-!
# The crossover of small moments

The crossover bounds the product of the positive and negative small
moments of a nonnegative supersolution.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

/-- The crossover: there are `0 < p₀ ≤ 1` and `C ≥ 1` such that for every structural field on
`Q`, ball `B(x, 2r) ≤ Q`, nonnegative weak supersolution `v` in `B(x, 2r)` and `δ > 0`,
`(v + δ)^(±p₀)` are integrable on `B(x, 3r/2)` and
`(⨍_{B(x, 3r/2)} (v + δ)^p₀) (⨍_{B(x, 3r/2)} (v + δ)^(-p₀)) ≤ C`. -/
theorem crossover_mean_le (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b v G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ δ : ℝ, 0 < δ →
          IntegrableOn (fun y => (v y + δ) ^ p₀)
              (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) volume ∧
          IntegrableOn (fun y => (v y + δ) ^ (-p₀))
              (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) volume ∧
          (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) *
              (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀)) ≤ C := by
  exact Z3_crossover n p κ hp hκ

end PLaplace.Positive

end
