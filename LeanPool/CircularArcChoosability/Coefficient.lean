/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Lagrange

/-!
# A coefficient formula (Tao, arXiv:2611.20947, Lemma 3.1; a case of Schauz's formula)

For `k`-element sets `B v ⊆ K` and a polynomial `F` in the variables `x_v` of total degree at
most `|V| (k - 1)`, the coefficient of `∏ x_v ^ (k - 1)` in `F` is
`∑_{c ∈ ∏ B_v} F(c) / ∏_v ∏_{a ∈ B_v ∖ {c v}} (c v - a)`.
-/

@[expose] public section

open Finset MvPolynomial

namespace CircularArcChoosability

/-- The one-variable identity, from Lagrange interpolation (`Lagrange.coeff_eq_sum`). -/
theorem sum_pow_div_prod {K : Type*} [Field K] [DecidableEq K] (B : Finset K) (n : ℕ)
    (hn : n < B.card) :
    ∑ b ∈ B, b ^ n / ∏ a ∈ B.erase b, (b - a) = if n = B.card - 1 then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := B) (v := id) (Set.injOn_id _)
    (P := Polynomial.X ^ n) (by rw [Polynomial.degree_X_pow]; exact_mod_cast hn)
  simp only [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X, id] at h
  rw [← h]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- The constant exponent vector `v ↦ m`. -/
noncomputable def constExp (σ : Type*) [Fintype σ] (m : ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => m

@[simp] theorem constExp_apply {σ : Type*} [Fintype σ] (m : ℕ) (v : σ) : constExp σ m v = m := rfl

theorem coeff_eq_sum {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [DecidableEq K]
    (k : ℕ) (hk : 1 ≤ k) (B : σ → Finset K) (hB : ∀ v, (B v).card = k)
    (F : MvPolynomial σ K) (hF : F.totalDegree ≤ Fintype.card σ * (k - 1)) :
    F.coeff (constExp σ (k - 1)) =
      ∑ c ∈ Fintype.piFinset B, eval c F / ∏ v, ∏ a ∈ (B v).erase (c v), (c v - a) := by
  set M := constExp σ (k - 1)
  -- rewrite the right side monomial by monomial
  have hR : ∀ c : σ → K, eval c F / ∏ v, ∏ a ∈ (B v).erase (c v), (c v - a) =
      ∑ N ∈ F.support, F.coeff N * ∏ v, ((c v) ^ (N v) / ∏ a ∈ (B v).erase (c v), (c v - a)) := by
    intro c
    rw [eval_eq', Finset.sum_div]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Finset.prod_div_distrib, mul_div_assoc]
  simp_rw [hR]
  rw [Finset.sum_comm]
  have key : ∀ N ∈ F.support,
      ∑ c ∈ Fintype.piFinset B,
        F.coeff N * ∏ v, ((c v) ^ (N v) / ∏ a ∈ (B v).erase (c v), (c v - a)) =
        if N = M then F.coeff M else 0 := by
    intro N hN
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum (t := B)
      (f := fun v b => b ^ (N v) / ∏ a ∈ (B v).erase b, (b - a))]
    split_ifs with hNM
    · subst hNM
      rw [Finset.prod_eq_one, mul_one]
      intro v _
      rw [sum_pow_div_prod _ _ (by simp [M, hB]; omega)]
      simp [M, hB]
    · -- some exponent is below `k - 1`
      have hdeg := le_totalDegree hN
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
      obtain ⟨v, hv⟩ : ∃ v, N v < k - 1 := by
        by_contra! hall
        apply hNM
        have hsum : ∑ v, N v = ∑ _v : σ, (k - 1) := by
          apply le_antisymm
          · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
          · exact Finset.sum_le_sum fun v _ => hall v
        have := (Finset.sum_eq_sum_iff_of_le (fun v _ => hall v)).1 hsum.symm
        ext v
        simp [M, (this v (Finset.mem_univ v)).symm]
      rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
      rw [sum_pow_div_prod _ _ (by rw [hB]; omega)]
      simp [hB]; omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.1 h

end CircularArcChoosability
