/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Defs
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentComparison

/-!
# Moment invariance: tools

Tools for the invariance principle for moments (`SoS.MomentInvariance.isSumSq_of_bonamiBound`),
for polynomials `F` in `x = (xᵢ)_{i ∈ ι}` with coefficients in `ℝ[a]`. The weighted norms
`W_c(F) = ∑_β c^{|β|} F_β²` (`SoS.weightedSqNorm`) and the splitting `F = A + xₑ B` of a
multilinear `F`, with `B = ∂ₑ F` and `A = F - xₑ ∂ₑ F` not involving `xₑ`
(`MvPolynomial.mem_support_sub_X_mul_pderiv`, `SoS.weightedSqNorm_eq_add_pderiv`), are shared with
the product Bonami bound; the expectations of `(A + xₑ B)ⁿ` under moments that differ only at `e`
(`SoS.indepExpect_sub_eq_sum`) with the moment comparison for products; and the absorption
`N^{t-2} h² - u^{t-k} h^k`, `N = u + h` (`SoS.isSumSq_absorb`), is in `SumOfSquares/SumSq.lean`.

* **Two squares** (`SoS.MomentInvariance.isSumSq_two_sq`): for `Γ ≥ |δ|` and `η > 0`,
  `(Γ/2)(η E[U²] + η⁻¹ E[V²]) - δ E[UV]` is a sum of squares, from
  `(Γ/2)(η u² + η⁻¹ v²) - δ u v = ((Γ + δ)/(4η)) (η u - v)² + ((Γ - δ)/(4η)) (η u + v)²`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace MomentInvariance

variable {ι σ : Type*} [Fintype ι]

/-- **Two squares**: if the moments `μ i` are positive up to degree `t`, `U` and `V` have degree at
most `t` in each variable, `Γ ≥ |δ|`, and `η > 0`, then
`(Γ/2)(η E[U²] + η⁻¹ E[V²]) - δ E[UV]` is a sum of squares in `a`. -/
theorem isSumSq_two_sq {μ : ι → ℕ → ℝ} {t : ℕ} (hpos : ∀ i, IsPosMoment (μ i) t)
    {U V : MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ β ∈ U.support, ∀ i, β i ≤ t)
    (hV : ∀ β ∈ V.support, ∀ i, β i ≤ t) {Γ δ η : ℝ} (hδ : |δ| ≤ Γ) (hη : 0 < η) :
    IsSumSq (C (Γ / 2 * η) * indepExpect μ (U ^ 2) + C (Γ / 2 * η⁻¹) * indepExpect μ (V ^ 2) -
      C δ * indepExpect μ (U * V)) := by
  classical
  have hW : ∀ s : ℝ, ∀ β ∈ (η • U + s • V).support, ∀ i, β i ≤ t := fun s β hβ ↦ by
    rcases mem_union.1 (support_add hβ) with h | h
    · exact hU β (support_smul h)
    · exact hV β (support_smul h)
  have e : ∀ s : ℝ, indepExpect μ ((η • U + s • V) ^ 2) = η ^ 2 • indepExpect μ (U ^ 2) +
      (2 * η * s) • indepExpect μ (U * V) + s ^ 2 • indepExpect μ (V ^ 2) := fun s ↦ by
    have h : (η • U + s • V) ^ 2 = η ^ 2 • U ^ 2 + (2 * η * s) • (U * V) + s ^ 2 • V ^ 2 := by
      simp only [Algebra.smul_def, map_pow, map_mul, map_ofNat]
      ring
    rw [h]
    simp only [indepExpect_eq_momentExpect, momentExpect_add, momentExpect_smul]
  have h1 : 0 ≤ (Γ + δ) / (4 * η) := div_nonneg (by linarith [neg_abs_le δ]) (by positivity)
  have h2 : 0 ≤ (Γ - δ) / (4 * η) := div_nonneg (by linarith [le_abs_self δ]) (by positivity)
  have h := ((Real.isSquare_iff.2 h1).isSumSq.smul (isSumSq_indepExpect_sq hpos (hW (-1)))).add
    ((Real.isSquare_iff.2 h2).isSumSq.smul (isSumSq_indepExpect_sq hpos (hW 1)))
  rw [e, e] at h
  convert h using 1
  simp only [← smul_eq_C_mul]
  match_scalars <;> field_simp <;> ring

end MomentInvariance

end SoS
