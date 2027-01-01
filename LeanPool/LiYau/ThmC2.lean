/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.GradientGaussian

/-!
# Theorem C: (i) ⇒ (iv)

Under (i), i.e. `LY(A, A/R₀², δ)`, Theorem B(a) gives the Gaussian gradient bound
(GGB_{R₀}) for `0 < t ≤ R₀²`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

namespace ScoreKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : ScoreKernel X)

/-- **(i) ⇒ (iv)**, with `C` depending only on `A`, `δ`, `θ`. -/
theorem i_to_GGB_unif {A δ θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) :
    ∃ C > 0, ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ → ∀ t > 0, t ≤ R0 ^ 2 → ∀ y : X,
      ∀ᵐ x ∂G.μ, Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
        C / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist x y ^ 2 / (C * t))) := by
  obtain ⟨C, hC, hgg⟩ := G.gradient_gaussian_unif hA hδ hθ hθ4 hθA
  set C' := C * Real.exp (C * A) with hC'
  have hE : 1 ≤ Real.exp (C * A) := Real.one_le_exp (by positivity)
  have hC'0 : 0 < C' := by positivity
  have hCC' : C ≤ C' := by nlinarith
  refine ⟨C', hC'0, fun R0 hR0 hLY t ht htR y => ?_⟩
  have hΛ : 0 ≤ A / R0 ^ 2 := by positivity
  filter_upwards [hgg (A / R0 ^ 2) hΛ hLY t ht y] with x hx
  refine hx.trans ?_
  have hV := G.V_pos y (Real.sqrt_pos.mpr ht)
  have hden : 0 < Real.sqrt t * G.V y (Real.sqrt t) := mul_pos (Real.sqrt_pos.mpr ht) hV
  have hΛt : C * (A / R0 ^ 2) * t ≤ C * A := by
    have : A / R0 ^ 2 * t ≤ A := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hd : dist x y ^ 2 / (C' * t) ≤ dist x y ^ 2 / (C * t) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  calc C / (Real.sqrt t * G.V y (Real.sqrt t)) *
        Real.exp (C * (A / R0 ^ 2) * t - dist x y ^ 2 / (C * t))
      ≤ C / (Real.sqrt t * G.V y (Real.sqrt t)) *
        (Real.exp (C * A) * Real.exp (-(dist x y ^ 2 / (C' * t)))) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = C' / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist x y ^ 2 / (C' * t))) := by
        rw [hC']; ring


/-- **(i) ⇒ (iv)**: there is `C > 0` such that for `0 < t ≤ R₀²`, every `y` and a.e. `x`,
`√Γ_x(p_t(x,y)) ≤ C/(√t V(y,√t)) exp(-d(x,y)²/(Ct))`. -/
theorem i_to_GGB {A δ θ R0 : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hR0 : 0 < R0) (hLY : G.LY A (A / R0 ^ 2) δ) :
    ∃ C > 0, ∀ t > 0, t ≤ R0 ^ 2 → ∀ y : X, ∀ᵐ x ∂G.μ,
      Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
        C / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist x y ^ 2 / (C * t))) := by
  obtain ⟨C, hC, h⟩ := G.i_to_GGB_unif hA hδ hθ hθ4 hθA
  exact ⟨C, hC, h R0 hR0 hLY⟩

end ScoreKernel

end LiYau
