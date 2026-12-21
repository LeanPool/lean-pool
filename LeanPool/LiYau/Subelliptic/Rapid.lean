/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Powers
public import LeanPool.LiYau.FourierRegularity

/-! # Rapid decay of a localization of any weak solution under the bracket condition -/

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

variable {w ψ φ χ : E → ℝ} {δ : ℝ} (i : IntegrableOn w K (Measure.map e (volume : Measure H)))
  [Fintype ι] {T : VF E} {X : ι → VF E} {q : ι → Coeff E}

include i

theorem rapid (p : Weak K λ₀ w T X q) (b : Rank T X K)
    (h : Admissible K (seed ψ φ χ)) (k : Function.support ψ ⊆ closedBall 0 1)
    (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1) (t : 0 < δ)
    (a : Integrable (pull e (w * φ))) (d : Integrable (pull e ψ)) (y : 𝓕 (pull e ψ) 0 ≠ 0) :
    Regularity.Rapid (𝓕 (pull e (w * φ))) := by
  have := e.isAddHaarMeasure_map (volume : Measure H)
  obtain ⟨ε,g,_,o⟩ := gain i p b
  obtain ⟨c,L,m,l,z⟩ := near_origin d y
  intro N
  obtain ⟨n,f⟩ := enough_gains g N (Module.finrank ℝ H)
  obtain ⟨C,u,D₁⟩ := upper e (show lift i h ∈ space i from ⟨_,_,rfl⟩) (o n)
  let M := max L δ⁻¹
  have P : 1 ≤ M := l.trans (le_max_left _ _)
  let I := ∫ x, ‖pull e (w * φ) x‖
  have I₀ : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨max ((2*M)^n * C / c) (2^N * I),le_max_of_le_right (by positivity),fun ξ => ?_⟩
  rcases le_total 1 ‖ξ‖ with v|v
  · apply le_max_of_le_left
    let r := M * (1 + ‖ξ‖)
    obtain ⟨r₁,r₂,r₃⟩ := choose_scale t l (norm_nonneg ξ)
    have r₀ : 0 < r := lt_of_lt_of_le zero_lt_one r₁
    have H₁ := D₁ r r₁ ξ (norm_pos_iff.mp (by linarith))
    rw [convolve_norm e i h k j r₀ r₂ a d] at H₁
    exact trade P (show r = M * (1+‖ξ‖) from rfl) v m (norm_nonneg _) (z ξ r r₃) f H₁
  · apply le_max_of_le_right
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
      (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _) (by positivity)


theorem smooth (p : Weak K λ₀ w T X q) (b : Rank T X K)
    (c : ContDiff ℝ ∞ ψ) (d : ContDiff ℝ ∞ φ) (f : ContDiff ℝ ∞ χ)
    (k : Function.support ψ ⊆ closedBall 0 1) (l : Function.support φ ⊆ K)
    (m : Function.support χ ⊆ K) (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1)
    (t : 0 < δ) (o : ∀ x, 0 ≤ ψ x) (y : ψ 0 ≠ 0) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ w * φ =ᵐ[λ₀] v := by
  have a := local_int e i d.continuous l
  have u : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) k
  have G := rapid e i p b (start c d f k l m) k j t a
    (pull_int e c.continuous u) (mass e c.continuous u o y)
  obtain ⟨g,D₁,D₂⟩ := Regularity.smooth_of_rapid a G
  refine ⟨Complex.reCLM ∘ g ∘ e.symm,Complex.reCLM.contDiff.comp (D₁.comp e.symm.contDiff),?_⟩
  have r : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  apply r.ae_map_iff.mpr
  filter_upwards [D₂] with x hx
  simpa [pull] using congrArg Complex.re hx

end Localizer
end
end LiYau.Subelliptic
