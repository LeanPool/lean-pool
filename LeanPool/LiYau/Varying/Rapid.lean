/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Frequency

/-! # Rapid decay along arbitrary selections of normalized solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {n : ℕ} {r : ℝ} {z : E × E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform
open Subelliptic.Localizer (pull repeatD directions uniform_fourier repeat_frequency
  Weak near_origin enough_gains choose_scale convolve_norm trade)

variable {ψ φ χ : E → ℝ} {δ : ℝ} {w : ℝ → E → ℝ}
  [Fintype ι] {T : Fields E} {X : ι → Fields E} {q : ι → Coefficients E}

theorem rapid (i : ∀ r, IntegrableOn (w r) K λ₀)
    (p : ∀ r, Weak K λ₀ (w r) (T.val r) (fun k => (X k).val r) (fun k => (q k).val r))
    (b : Rank T X K) (m₀ : ∀ r, (∫ y in K, |w r y| ∂λ₀) ≤ 1)
    (h : Controlled K (fun _ => Localizer.seed ψ φ χ))
    (k : Function.support ψ ⊆ closedBall 0 1)
    (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1) (t : 0 < δ)
    (a : ∀ r, Integrable (pull e (w r * φ))) (d : Integrable (pull e ψ))
    {I : ℝ} (A₁ : ∀ r, (∫ x, ‖pull e (w r * φ) x‖) ≤ I)
    {c L : ℝ} (m : 0 < c) (l : 1 ≤ L)
    (z : ∀ ξ : H, ∀ r ≥ L * (1 + ‖ξ‖), c ≤ ‖𝓕 (pull e ψ) (r⁻¹ • ξ)‖) :
    Regularity.Rapid (fun ξ => 𝓕 (pull e (w (max L δ⁻¹ * (1 + ‖ξ‖)) * φ)) ξ) := by
  have := e.isAddHaarMeasure_map (volume : Measure H)
  obtain ⟨ε,g,_,o⟩ := gain i p b m₀
  intro N
  obtain ⟨n,f⟩ := enough_gains g N (Module.finrank ℝ H)
  obtain ⟨C,u,D₁⟩ := upper e (show lift i h ∈ space i from ⟨_,_,rfl⟩) (o n)
  let M := max L δ⁻¹
  have P : 1 ≤ M := l.trans (le_max_left _ _)
  have I₀ : 0 ≤ I := (integral_nonneg (fun _ => norm_nonneg _)).trans (A₁ 0)
  refine ⟨max ((2*M)^n * C / c) (2^N * I),le_max_of_le_right (by positivity),fun ξ => ?_⟩
  let r := M * (1 + ‖ξ‖)
  rcases le_total 1 ‖ξ‖ with v|v
  · apply le_max_of_le_left
    obtain ⟨r₁,r₂,r₃⟩ := choose_scale t l (norm_nonneg ξ)
    have r₀ : 0 < r := lt_of_lt_of_le zero_lt_one r₁
    have H₁ := D₁ r r₁ ξ (norm_pos_iff.mp (by linarith))
    unfold lift at H₁
    rw [convolve_norm e (i r) (h.each r) k j r₀ r₂ (a r) d] at H₁
    exact trade P (show r = M * (1+‖ξ‖) from rfl) v m (norm_nonneg _) (z ξ r r₃) f H₁
  · apply le_max_of_le_right
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
      ((Real.norm_fourier_le_integral_norm _ _).trans (A₁ r)) (norm_nonneg _) (by positivity)

end
end LiYau.Varying
