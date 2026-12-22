/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Directions

/-! # Dilation of the smoothing profile in the Fourier integral -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform

theorem dilate (f : H → ℂ) (p : 0 < r) (ξ : H) :
    ‖𝓕 (fun x => f (r • x)) ξ‖ =
      (r ^ Module.finrank ℝ H)⁻¹ * ‖𝓕 f (r⁻¹ • ξ)‖ := by
  rw [Real.fourier_eq,Real.fourier_eq,← Real.norm_of_nonneg
    (by positivity : 0 ≤ (r ^ Module.finrank ℝ H)⁻¹),← norm_smul,
    ← Measure.integral_comp_smul_of_nonneg _ _ _ (hR := p.le)]
  simp only [real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ p.ne']

theorem near_origin {g : H → ℂ} (i : Integrable g) (b : 𝓕 g 0 ≠ 0) :
    ∃ c L : ℝ, 0 < c ∧ 1 ≤ L ∧ ∀ ξ : H, ∀ r ≥ L * (1 + ‖ξ‖),
      c ≤ ‖𝓕 g (r⁻¹ • ξ)‖ := by
  have t : Continuous (𝓕 g) := by
    apply (Real.contDiff_fourier (N := 0) _).continuous
    intro n j
    have : n = 0 := by simpa using j
    simpa [this] using i.norm
  have p := norm_pos_iff.mpr b
  obtain ⟨δ,d,h⟩ := Metric.mem_nhds_iff.mp
    (isOpen_lt continuous_const t.norm |>.mem_nhds
      (show ‖𝓕 g 0‖ / 2 < ‖𝓕 g 0‖ by linarith))
  refine ⟨_,max 1 δ⁻¹,half_pos p,le_max_left _ _,fun ξ r l => le_of_lt (h ?_)⟩
  have m := le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 δ⁻¹)
    (by positivity : 0 ≤ 1 + ‖ξ‖)) l
  have q : 0 < r := lt_of_lt_of_le (by positivity) m
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_lt_iff₀ q,mul_comm]
  rw [inv_mul_le_iff₀ d] at m
  linarith


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mass {ψ : E → ℝ} (c : Continuous ψ) (k : HasCompactSupport ψ)
    (p : ∀ x, 0 ≤ ψ x) (t : ψ 0 ≠ 0) : 𝓕 (pull e ψ) 0 ≠ 0 := by
  have b : HasCompactSupport (ψ ∘ e) := k.comp_homeomorph e.toHomeomorph
  have l := (c.comp e.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) b (fun x => p _) (x := 0) (by simpa using t)
  rw [Real.fourier_eq]
  simpa [pull,integral_complex_ofReal] using l.ne'

end Localizer
end
end LiYau.Subelliptic
