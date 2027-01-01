/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Paths
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The imaginary-time field equals the weighted path payoff -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

namespace C19FeynmanKac

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

private def payoffEvaluation (f : X → ℝ) (x : X) :
    Matrix X X ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M *ᵥ f) x
      map_add' := fun A B => by rw [Matrix.add_mulVec]; rfl
      map_smul' := fun c A => by rw [Matrix.smul_mulVec]; rfl }

/-- The payoff from a single starting site is exactly the weighted sum over
trial lengths and all paths of those lengths. -/
theorem periodic_feynman_kac_path (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate : ℝ} (hrate : rate ≠ 0) (t : ℝ) (x : Site L) :
    HasSum (fun n : ℕ => poissonWeight (t * rate) n *
      pathPayoff (transition L V rate) f n x)
      ((NormedSpace.exp (t • generator L V) *ᵥ f) x) := by
  have hh := poisson_uniformization_hasSum (transition L V rate) (t * rate)
  rw [← smul_smul, ← generator_eq_uniformized L V hrate] at hh
  have he := hh.map (payoffEvaluation f x) (payoffEvaluation f x).continuous
  convert he using 1
  · funext n
    rw [pathPayoff_eq_power]
    change _ = ((poissonWeight (t * rate) n • (transition L V rate)^n) *ᵥ f) x
    rw [Matrix.smul_mulVec]
    rfl
  · rfl

/-- Imaginary-time evolution preserves the unit payoff in the free branch.
The proof uses exact stochastic row sums and normalization of the clock. -/
theorem periodic_free_preserves_one (L : ℕ) [NeZero L] {t rate : ℝ}
    (ht : 0 ≤ t) (hrate : 0 < rate) (x : Site L) :
    (NormedSpace.exp (t • generator L (fun _ => 0)) *ᵥ (fun _ => 1)) x = 1 := by
  have h := periodic_feynman_kac_path L (fun _ => 0) (fun _ => 1) hrate.ne' t x
  have hrow (y : Site L) : ∑ z, transition L (fun _ => 0) rate y z = 1 := by
    simp [transition_row_sum]
  simp_rw [pathPayoff_one_of_stochastic _ hrow, mul_one] at h
  exact h.unique (poissonWeight_hasSum_one (mul_nonneg ht hrate.le))

end
end C19FeynmanKac
