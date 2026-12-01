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

public import LeanPool.SumOfSquares.Toolkit.Basic

/-!
# Polynomials with nonnegative coefficients

For variables `x = (xᵢ)_{i ∈ ι}`, `n = |ι|`:

* **Nonnegative coefficients** (`SoS.Derives.of_coeff_nonneg`): `{xᵢ ≥ 0} ⊢ g ≥ 0` for every
  polynomial `g` with nonnegative coefficients and `deg g ≤ k`, in degree `k`, with at most
  `min(n, k)` hypotheses in each term of the proof, and size `‖g‖₁`.
* **Squared differences** (`SoS.Derives.sq_sub_mul_of_coeff_nonneg`):
  `{xᵢ ≥ 0} ⊢ (xₐ - x_b)² g ≥ 0` for every such `g`, in degree `k + 2`, with at most `min(n, k)`
  hypotheses in each term of the proof, and size `4 ‖g‖₁`.

Nonnegative coefficients are kept by sums, products, powers, and renamings
(`MvPolynomial.coeff_mul_nonneg`, `MvPolynomial.coeff_rename_nonneg`, …).

**Proof.** `b x^β = b (∏ᵢ xᵢ^{⌊βᵢ/2⌋})² ∏_{βᵢ odd} xᵢ`, a square times a product of at most
`min(n, |β|)` hypotheses.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace CoeffNonneg

variable {ι : Type*} [Fintype ι]

/-- `xᵐ = (∏ᵢ xᵢ^{⌊mᵢ/2⌋})² ∏_{mᵢ odd} xᵢ`. -/
private theorem prod_X_pow_eq (m : ι →₀ ℕ) :
    (∏ i, X i ^ m i : MvPolynomial ι ℝ) =
      (∏ i, X i ^ (m i / 2)) ^ 2 * ∏ i ∈ univ.filter (fun i ↦ m i % 2 = 1), X i := by
  rw [prod_filter, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← Nat.div_add_mod (m i) 2]
  rw [pow_add, pow_mul']
  rcases Nat.mod_two_eq_zero_or_one (m i) with h | h <;> simp [h]

/-- `2 ∑ᵢ ⌊mᵢ/2⌋ + #{i | mᵢ odd} = |m|`. -/
private theorem two_mul_sum_div_two_add_card (m : ι →₀ ℕ) :
    2 * ∑ i, m i / 2 + #(univ.filter fun i ↦ m i % 2 = 1) = m.degree := by
  rw [card_filter, mul_sum, ← sum_add_distrib, Finsupp.degree_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

/-- A monomial `c xᵐ`, `c ≥ 0`, is `≥ 0` from `xᵢ ≥ 0`, in every degree `k ≥ |m|`, with at most
`min(n, k)` hypotheses in each term of the proof and size `c`. -/
private theorem derives_monomial (m : ι →₀ ℕ) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : m.degree ≤ k) :
    Derives (System.ineqs (Set.range X)) k (min (Fintype.card ι) k) c (monomial m c) := by
  set S := univ.filter fun i ↦ m i % 2 = 1
  set Q : MvPolynomial ι ℝ := ∏ i, X i ^ (m i / 2)
  have hP := Derives.prod S (A := System.ineqs (Set.range X)) (q := fun _ ↦ 1) (b := fun i ↦ X i)
    (k := fun _ ↦ 1) (Z := fun _ ↦ 1) fun i _ ↦ by
      simpa using Derives.of_mem (A := System.ineqs (Set.range X)) (p := X i) ⟨i, rfl⟩ (k := 1)
        (by simp)
  have hQ : Q.totalDegree ≤ ∑ i, m i / 2 :=
    (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ (totalDegree_X_pow i _).le)
  have hQ2 := totalDegree_pow Q 2
  have hQn : coeffNorm1 Q ≤ 1 :=
    (coeffNorm1_prod_le _ _).trans (by simp)
  have hdeg : 2 * ∑ i, m i / 2 + #S = m.degree := two_mul_sum_div_two_add_card m
  refine ((((hP.mul_left (IsSumSq.sq Q)).C_mul hc).mono ?_ ?_).mono_width ?_).congr ?_
  · simp only [sum_const, smul_eq_mul, mul_one]
    omega
  · simpa using mul_le_of_le_one_right hc (by simpa using coeffNorm1_pow_le_of_le hQn 2)
  · simp only [sum_const, smul_eq_mul, mul_one]
    exact le_min (card_le_univ S) (by omega)
  · rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, prod_X_pow_eq]

end CoeffNonneg

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Nonnegative coefficients**: a polynomial `g` with nonnegative coefficients and `deg g ≤ k` is
`≥ 0` from the hypotheses `xᵢ ≥ 0`, in degree `k`, with at most `min(n, k)` hypotheses in each
term of the proof, and size `‖g‖₁`, `n = |ι|`.

No SoS source found; each monomial is a square times at most `min(n, k)` of the hypotheses
`xᵢ ≥ 0`. -/
theorem of_coeff_nonneg {g : MvPolynomial ι ℝ} (hg : ∀ m, 0 ≤ g.coeff m) {k : ℕ}
    (hk : g.totalDegree ≤ k) :
    Derives (System.ineqs (Set.range X)) k (min (Fintype.card ι) k) (coeffNorm1 g) g := by
  have h := Derives.sum g.support fun m hm ↦
    CoeffNonneg.derives_monomial m (hg m) ((le_totalDegree hm).trans hk)
  refine (h.mono_size (sum_congr rfl fun m _ ↦ (abs_of_nonneg (hg m)).symm).le).congr ?_
  exact g.as_sum.symm

/-- `(xₐ - x_b)² g ≥ 0` for a polynomial `g` with nonnegative coefficients and `deg g ≤ k`, from
the hypotheses `xᵢ ≥ 0`, in degree `k + 2`, with at most `min(n, k)` hypotheses in each term of the
proof, and
size `4 ‖g‖₁`, `n = |ι|`. -/
theorem sq_sub_mul_of_coeff_nonneg (a b : ι) {g : MvPolynomial ι ℝ} (hg : ∀ m, 0 ≤ g.coeff m)
    {k : ℕ} (hk : g.totalDegree ≤ k) :
    Derives (System.ineqs (Set.range X)) (k + 2) (min (Fintype.card ι) k) (4 * coeffNorm1 g)
      ((X a - X b) ^ 2 * g) := by
  have h := (of_coeff_nonneg hg hk).mul_left (IsSumSq.sq (X a - X b : MvPolynomial ι ℝ))
  refine h.mono ?_ ?_
  · have := totalDegree_pow_le_of_le 2
      (totalDegree_sub_le_of_le (totalDegree_X (R := ℝ) a).le (totalDegree_X (R := ℝ) b).le)
    omega
  · refine mul_le_mul_of_nonneg_right ((coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le
      (coeffNorm1_X a).le (coeffNorm1_X b).le) 2).trans (by norm_num)) (coeffNorm1_nonneg g)

end Derives

end SoS
