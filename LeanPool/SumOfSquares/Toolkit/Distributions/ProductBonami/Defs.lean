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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Khintchine

/-!
# Weighted coefficient norms and the product Bonami bound

For a polynomial `F = ∑_β F_β x^β` in `x = (xᵢ)_{i ∈ ι}` with coefficients in `ℝ[a]`:

* `SoS.weightedSqNorm c F = ∑_β c^{|β|} F_β²`, a sum of squares in `a` for `c ≥ 0`
  (`SoS.isSumSq_weightedSqNorm`); `c^k W_1(F) - W_c(F)` is one for `c ≥ 1` and `F` of degree at
  most `k` (`SoS.isSumSq_sub_weightedSqNorm`). For multilinear `F` and normalized coordinates
  (`E Xᵢ = 0`, `E Xᵢ² = 1`), `W_1(F) = E[F²]`.
* `SoS.BonamiBound σ m s c`: the independent coordinates with moments `m` satisfy the weighted
  product Bonami bound with constant `c` for `s` multilinear polynomials:
  `∏_{j < s} W_c(F_j) - E[∏_{j < s} F_j²]` is a sum of squares in `a` (`SoS.indepExpect`).
* **Splitting off a coordinate**: for `F` of degree at most `1` in `xₑ`, `F = A + xₑ B` with
  `B = ∂ₑ F` and `A = F - xₑ ∂ₑ F` not involving `xₑ` (`MvPolynomial.exists_eq_add_X_mul`), and
  `W_c(A + xₑ B) = W_c(A) + c W_c(B)` for `A` not involving `xₑ` (`SoS.weightedSqNorm_add_X_mul`,
  `SoS.weightedSqNorm_eq_add_pderiv`).
* **Multilinear polynomials** `f = ∑_{S ∈ L} f_S ∏_{i ∈ S} xᵢ`: `W_c(f) = ∑_{S ∈ L} c^{|S|} f_S²`
  (`SoS.weightedSqNorm_sum_C_mul_prod_X`) and `W_c(∂ᵢ f) = ∑_{S ∈ L, i ∈ S} c^{|S| - 1} f_S²`
  (`SoS.weightedSqNorm_pderiv_sum_C_mul_prod_X`), from `W_c(∑_a r_a x^{g(a)}) = ∑_a c^{|g(a)|} r_a²`
  for distinct exponents `g(a)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι σ : Type*}

/-- The weighted squared coefficient norm `W_c(F) = ∑_β c^{|β|} F_β²` of a polynomial in `x` with
coefficients in `ℝ[a]`. -/
noncomputable def weightedSqNorm (c : ℝ) (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    MvPolynomial σ ℝ :=
  ∑ β ∈ F.support, C (c ^ β.degree) * F.coeff β ^ 2

/-- The **weighted product Bonami bound** with constant `c` for `s` functions: for all multilinear
`F_j` (degree at most `1` in each `xᵢ`) with coefficients in `ℝ[a]`,
`∏_{j < s} W_c(F_j) - E[∏_{j < s} F_j²]` is a sum of squares in `a`, where `E` is the expectation
over independent coordinates with moments `m` (`SoS.indepExpect`). -/
def BonamiBound [Fintype ι] (σ : Type*) (m : ι → ℕ → ℝ) (s : ℕ) (c : ℝ) : Prop :=
  ∀ F : Fin s → MvPolynomial ι (MvPolynomial σ ℝ), (∀ j, ∀ β ∈ (F j).support, ∀ i, β i ≤ 1) →
    IsSumSq (∏ j, weightedSqNorm c (F j) - indepExpect m (∏ j, F j ^ 2))

/-! ### Weighted norms -/

/-- `W_c(F)` may be computed over any finite set of monomials containing the support. -/
theorem weightedSqNorm_eq_of_support_subset (c : ℝ) {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    {U : Finset (ι →₀ ℕ)} (hU : F.support ⊆ U) :
    weightedSqNorm c F = ∑ β ∈ U, C (c ^ β.degree) * F.coeff β ^ 2 :=
  sum_subset hU fun β _ hβ ↦ by rw [notMem_support_iff.1 hβ, zero_pow two_ne_zero, mul_zero]

/-- `W_1(F) = ∑_β F_β²`. -/
theorem weightedSqNorm_one (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    weightedSqNorm 1 F = ∑ β ∈ F.support, F.coeff β ^ 2 := by
  simp [weightedSqNorm]

/-- `W_c(F)` is a sum of squares for `c ≥ 0`. -/
theorem isSumSq_weightedSqNorm {c : ℝ} (hc : 0 ≤ c) (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    IsSumSq (weightedSqNorm c F) :=
  IsSumSq.sum fun _ _ ↦ isSumSq_C_mul (pow_nonneg hc _) (IsSumSq.sq _)

/-- For `c ≥ 1` and `F` of degree at most `k`, `c^k W_1(F) - W_c(F)` is a sum of squares. -/
theorem isSumSq_sub_weightedSqNorm {c : ℝ} (hc : 1 ≤ c) {k : ℕ}
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : F.totalDegree ≤ k) :
    IsSumSq (C (c ^ k) * weightedSqNorm 1 F - weightedSqNorm c F) := by
  rw [weightedSqNorm_one, weightedSqNorm, mul_sum, ← sum_sub_distrib]
  refine IsSumSq.sum fun β hβ ↦ ?_
  rw [← sub_mul, ← C_sub]
  exact isSumSq_C_mul (sub_nonneg.2 (pow_le_pow_right₀ hc ((le_totalDegree hβ).trans hF)))
    (IsSumSq.sq _)

/-! ### Splitting off a coordinate -/

section Split

variable {F : MvPolynomial ι (MvPolynomial σ ℝ)} {e : ι}

/-- `W_c(A + xₑ B) = W_c(A) + c W_c(B)` for `A` not involving `xₑ`. -/
theorem weightedSqNorm_add_X_mul (c : ℝ) {A : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hA : ∀ β ∈ A.support, β e = 0) (B : MvPolynomial ι (MvPolynomial σ ℝ)) :
    weightedSqNorm c (A + X e * B) = weightedSqNorm c A + c • weightedSqNorm c B := by
  classical
  set U := B.support.image (· + Finsupp.single e 1)
  have hcA : ∀ β, β e = 0 → (A + X e * B).coeff β = A.coeff β := fun β h ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul',
      ite_eq_right (by simpa using h), add_zero]
  have hcB : ∀ γ, (A + X e * B).coeff (γ + Finsupp.single e 1) = B.coeff γ := fun γ ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_comm γ, coeff_X_mul,
      notMem_support_iff.1 fun h ↦ by simpa using hA _ h, zero_add]
  have hsub : (A + X e * B).support ⊆ A.support ∪ U := fun β hβ ↦ by
    rw [mem_support_iff] at hβ
    by_cases h0 : β e = 0
    · rw [hcA β h0] at hβ
      exact mem_union_left _ (mem_support_iff.2 hβ)
    · have h1 : β - Finsupp.single e 1 + Finsupp.single e 1 = β :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
      rw [← h1, hcB] at hβ
      exact mem_union_right _ (mem_image.2 ⟨_, mem_support_iff.2 hβ, h1⟩)
  have hdisj : Disjoint A.support U := disjoint_left.2 fun β hβA hβU ↦ by
    obtain ⟨γ, _, rfl⟩ := mem_image.1 hβU
    simpa using hA _ hβA
  rw [weightedSqNorm_eq_of_support_subset c hsub, sum_union hdisj,
    sum_image fun _ _ _ _ h ↦ add_right_cancel h]
  congr 1
  · exact sum_congr rfl fun β hβ ↦ by rw [hcA β (hA β hβ)]
  · rw [weightedSqNorm, smul_sum]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [hcB, map_add, Finsupp.degree_single, pow_succ, smul_eq_C_mul, C_mul]
    ring

/-- `W_c(F) = W_c(F - xₑ ∂ₑ F) + c W_c(∂ₑ F)` for `F` of degree at most `1` in `xₑ`. -/
theorem weightedSqNorm_eq_add_pderiv (c : ℝ) (hF : ∀ β ∈ F.support, β e ≤ 1) :
    weightedSqNorm c F =
      weightedSqNorm c (F - X e * pderiv e F) + c • weightedSqNorm c (pderiv e F) := by
  conv_lhs => rw [← sub_add_cancel F (X e * pderiv e F)]
  exact weightedSqNorm_add_X_mul c (fun β hβ ↦ (mem_support_sub_X_mul_pderiv hF hβ).1) _

end Split

/-! ### Multilinear polynomials -/

section Multilinear

/-- **Distinct exponents**: `W_c(∑_{a ∈ s} r_a x^{g(a)}) = ∑_{a ∈ s} c^{|g(a)|} r_a²` for `g`
injective on `s`. -/
private theorem weightedSqNorm_sum_monomial {α : Type*} (c : ℝ) {s : Finset α} {g : α → ι →₀ ℕ}
    (hg : Set.InjOn g s) (r : α → MvPolynomial σ ℝ) :
    weightedSqNorm c (∑ a ∈ s, monomial (g a) (r a)) =
      ∑ a ∈ s, C (c ^ (g a).degree) * r a ^ 2 := by
  classical
  have hcoeff : ∀ a ∈ s, (∑ b ∈ s, monomial (g b) (r b)).coeff (g a) = r a := fun a ha ↦ by
    rw [coeff_sum, sum_eq_single a (fun b hb hba ↦ by
      rw [coeff_monomial, ite_eq_right fun h ↦ hba (hg hb ha h)]) (fun h ↦ absurd ha h),
      coeff_monomial, ite_eq_left rfl]
  rw [weightedSqNorm_eq_of_support_subset c (U := s.image g) fun β hβ ↦ ?_, sum_image hg]
  · exact sum_congr rfl fun a ha ↦ by rw [hcoeff a ha]
  · obtain ⟨a, ha, hβa⟩ := mem_biUnion.1 (support_sum hβ)
    exact mem_image.2 ⟨a, ha, (mem_singleton.1 (support_monomial_subset hβa)).symm⟩

/-- `W_c(∑_{S ∈ L} f_S ∏_{i ∈ S} xᵢ) = ∑_{S ∈ L} c^{|S|} f_S²`. -/
theorem weightedSqNorm_sum_C_mul_prod_X (c : ℝ) (L : Finset (Finset ι))
    (f : Finset ι → MvPolynomial σ ℝ) :
    weightedSqNorm c (∑ S ∈ L, C (f S) * ∏ i ∈ S, X i : MvPolynomial ι (MvPolynomial σ ℝ)) =
      ∑ S ∈ L, C (c ^ #S) * f S ^ 2 := by
  rw [sum_C_mul_prod_X_eq_sum_monomial, weightedSqNorm_sum_monomial c
    Finsupp.sum_single_one_injective.injOn]
  simp only [Finsupp.degree_sum_single_one]

/-- `W_c(∂ᵢ ∑_{S ∈ L} f_S ∏_{j ∈ S} xⱼ) = ∑_{S ∈ L, i ∈ S} c^{|S| - 1} f_S²`. -/
theorem weightedSqNorm_pderiv_sum_C_mul_prod_X [DecidableEq ι] (c : ℝ) (L : Finset (Finset ι))
    (f : Finset ι → MvPolynomial σ ℝ) (i : ι) :
    weightedSqNorm c (pderiv i (∑ S ∈ L, C (f S) * ∏ j ∈ S, X j :
      MvPolynomial ι (MvPolynomial σ ℝ))) = ∑ S ∈ L with i ∈ S, C (c ^ (#S - 1)) * f S ^ 2 := by
  have e : pderiv i (∑ S ∈ L, C (f S) * ∏ j ∈ S, X j : MvPolynomial ι (MvPolynomial σ ℝ)) =
      ∑ S ∈ L with i ∈ S, monomial (∑ j ∈ S.erase i, Finsupp.single j 1) (f S) := by
    rw [map_sum, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, pderiv_prod_X]
    split_ifs
    · rw [prod_X_eq_monomial _ fun j ↦ j, C_mul_monomial, mul_one]
    · rw [mul_zero]
  have hinj : Set.InjOn (fun S : Finset ι ↦ (∑ j ∈ S.erase i, Finsupp.single j 1 : ι →₀ ℕ))
      (L.filter (i ∈ ·)) := fun S hS T hT h ↦ by
    rw [← insert_erase (mem_filter.1 hS).2, ← insert_erase (mem_filter.1 hT).2,
      Finsupp.sum_single_one_injective h]
  rw [e, weightedSqNorm_sum_monomial c hinj]
  exact sum_congr rfl fun S hS ↦ by
    rw [Finsupp.degree_sum_single_one, card_erase_of_mem (mem_filter.1 hS).2]

end Multilinear

end SoS
