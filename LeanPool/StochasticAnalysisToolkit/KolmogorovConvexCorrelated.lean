/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.KolmogorovConvex

/-!
# Convex-set distance to a correlated Gaussian

Let `A` be an invertible linear map of `ℝ^d = ι → ℝ` (sup norm) and `Z` a standard Gaussian
vector, so that `A Z` has the correlated Gaussian law `𝒩(0, A Aᵀ)`, here written
`(Measure.pi fun _ => gaussianReal 0 1).map A`. Suppose `|∫ h dν - ∫ h d(law of A Z)| ≤ δ` for
every `1`-Lipschitz `h`. Then for every measurable convex `K`,

`|ν(K) - P(A Z ∈ K)| ≤ 2 d √(2 ‖A⁻¹‖ δ)`,

where `‖A⁻¹‖` is the operator norm of `A⁻¹` for the sup norm (the largest absolute row sum of the
matrix of `A⁻¹`). This extends the bound `2 d √(2 δ)` for the standard Gaussian
(`MeasureTheory.abs_measureReal_convex_sub_stdGaussian_le`), the case `A = id`.

## Main results

* `abs_integral_sub_le_of_lipschitzWith`: a `1`-Lipschitz bound `δ` on `|∫ h dν - ∫ h dμ|`
  gives `K δ` for `K`-Lipschitz `h`.
* `abs_integral_map_symm_sub_le`: pulling `ν` and `μ.map A` back by `A⁻¹` multiplies `δ` by
  `‖A⁻¹‖`.
* `abs_measureReal_convex_map_pi_sub_le`: for a product target `μ = ⊗ m i` with marginal
  densities `≤ C` and its image `μ.map A`, `|ν(K) - (μ.map A)(K)| ≤ 4 d √(C ‖A⁻¹‖ δ)`.
* `abs_measureReal_convex_sub_gaussian_map_le`: the correlated Gaussian case,
  `|ν(K) - (γ.map A)(K)| ≤ 2 d √(2 ‖A⁻¹‖ δ)`.

## Proof

Convex sets are preserved by linear maps and `(γ.map A).map A⁻¹ = γ`, so
`ν(K) - (γ.map A)(K) = ν'(A⁻¹ K') - γ(K')` with `K' = A⁻¹(K)` convex and `ν' = ν.map A⁻¹`.
If `g` is `1`-Lipschitz then `g ∘ A⁻¹` is `‖A⁻¹‖`-Lipschitz, so `ν'` is within `‖A⁻¹‖ δ` of `γ`
on `1`-Lipschitz test functions, and the standard Gaussian bound applies with `‖A⁻¹‖ δ` in
place of `δ`. The factor `‖A⁻¹‖` depends on the factorisation `Σ = A Aᵀ` chosen, and the
dimension dependence `d` is not optimal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A bound `δ` on `|∫ h dν - ∫ h dμ|` over the `1`-Lipschitz `h` gives the bound `K δ` over the
`K`-Lipschitz `h`. -/
theorem abs_integral_sub_le_of_lipschitzWith (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ}
    (hd : ∀ h : X → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ)
    {K : ℝ≥0} {h : X → ℝ} (hh : LipschitzWith K h) :
    |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ K * δ := by
  rcases eq_or_ne K 0 with hK | hK
  · subst hK
    have : Nonempty X := nonempty_of_isProbabilityMeasure μ
    obtain ⟨x₀⟩ := this
    have hc : h = fun _ => h x₀ := funext fun x => by
      have := hh.dist_le_mul x x₀
      simp only [NNReal.coe_zero, zero_mul] at this
      exact dist_le_zero.1 this
    rw [hc]
    simp
  · have hKpos : (0 : ℝ) < K := by positivity
    have hL : LipschitzWith 1 fun x => (K : ℝ)⁻¹ * h x := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos), NNReal.coe_one,
        one_mul, inv_mul_le_iff₀ hKpos, ← Real.dist_eq]
      exact hh.dist_le_mul x y
    have := hd _ hL
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hKpos), inv_mul_le_iff₀ hKpos] at this
    exact this

variable {ι : Type*} [Fintype ι]

/-- Pulling back by `A⁻¹`: if `ν` is within `δ` of `μ.map A` on `1`-Lipschitz test functions,
then `ν.map A⁻¹` is within `‖A⁻¹‖ δ` of `μ`. -/
theorem abs_integral_map_symm_sub_le (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {δ : ℝ}
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂(μ.map A)| ≤ δ)
    {g : (ι → ℝ) → ℝ} (hg : LipschitzWith 1 g) :
    |∫ x, g x ∂(ν.map A.symm) - ∫ x, g x ∂μ| ≤
      ‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ := by
  have hAm : Measurable A := A.continuous.measurable
  have hAsm : Measurable A.symm := A.symm.continuous.measurable
  have hgs : LipschitzWith (1 * ‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖₊) (g ∘ A.symm) :=
    hg.comp (A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ)).lipschitzWith
  rw [one_mul] at hgs
  have h1 : ∫ x, g x ∂(ν.map A.symm) = ∫ x, (g ∘ A.symm) x ∂ν :=
    integral_map hAsm.aemeasurable hg.continuous.aestronglyMeasurable
  have h2 : ∫ x, g x ∂μ = ∫ x, (g ∘ A.symm) x ∂(μ.map A) := by
    rw [integral_map hAm.aemeasurable (hg.continuous.comp A.symm.continuous).aestronglyMeasurable]
    simp
  rw [h1, h2]
  exact abs_integral_sub_le_of_lipschitzWith (μ.map A) ν hd hgs

/-- **Convex sets, linear images of product targets.** Let `μ = ⊗ m i` on `ι → ℝ` (sup norm),
where every `m i` is a probability measure with density bounded by `C`, and let `A` be an
invertible linear map. If `|∫ h dν - ∫ h d(μ.map A)| ≤ δ` for every `1`-Lipschitz `h`, then every
measurable convex `K` satisfies `|ν(K) - (μ.map A)(K)| ≤ 4 d √(C ‖A⁻¹‖ δ)`, `d = card ι`. -/
theorem abs_measureReal_convex_map_pi_sub_le (m : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)] (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hm : ∀ i, m i ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂((Measure.pi m).map A)| ≤ δ)
    {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    |ν.real K - ((Measure.pi m).map A).real K| ≤
      4 * Fintype.card ι * √(C * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ)) := by
  have hAm : Measurable A := A.continuous.measurable
  have hAsm : Measurable A.symm := A.symm.continuous.measurable
  have hK' : Convex ℝ (A ⁻¹' K) :=
    hK.linear_preimage ((A : (ι → ℝ) →L[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have hKm' : MeasurableSet (A ⁻¹' K) := hKm.preimage hAm
  have h := abs_measureReal_convex_pi_sub_le m (ν.map A.symm) hC (by positivity) hm
    (fun g hg => abs_integral_map_symm_sub_le (Measure.pi m) ν A hd hg) hK' hKm'
  have e1 : (ν.map A.symm).real (A ⁻¹' K) = ν.real K := by
    rw [measureReal_def, Measure.map_apply hAsm hKm', ← Set.preimage_comp]
    simp [measureReal_def]
  have e2 : (Measure.pi m).real (A ⁻¹' K) = ((Measure.pi m).map A).real K := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hAm hKm]
  rwa [e1, e2] at h

/-- **Convex sets, correlated Gaussian target.** Let `γ` be the standard Gaussian measure on
`ι → ℝ` (sup norm) and `A` an invertible linear map, so that `γ.map A` is the law `𝒩(0, A Aᵀ)`
of `A Z`, `Z ∼ γ`. If `|∫ h dν - ∫ h d(γ.map A)| ≤ δ` for every `1`-Lipschitz `h`, then every
measurable convex `K` satisfies `|ν(K) - (γ.map A)(K)| ≤ 2 d √(2 ‖A⁻¹‖ δ)`, `d = card ι`. -/
theorem abs_measureReal_convex_sub_gaussian_map_le (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂((Measure.pi fun _ : ι => gaussianReal 0 1).map A)| ≤ δ)
    {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    |ν.real K - ((Measure.pi fun _ : ι => gaussianReal 0 1).map A).real K| ≤
      2 * Fintype.card ι * √(2 * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ)) := by
  have h := abs_measureReal_convex_map_pi_sub_le _ A ν (by norm_num) hδ
    (fun _ => gaussianReal_zero_one_le) hd hK hKm
  have e : √(2 * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ)) =
      2 * √(1 / 2 * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ)) := by
    rw [show 2 * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ) =
        2 ^ 2 * (1 / 2 * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  linarith

end MeasureTheory
