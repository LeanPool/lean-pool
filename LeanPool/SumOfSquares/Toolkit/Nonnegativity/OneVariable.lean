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
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomials in one indeterminate

Polynomials in the indeterminate `x = X 0` on `Fin 1` are univariate polynomials, by Mathlib's
`MvPolynomial.uniqueAlgEquiv`, which does not raise degrees
(`MvPolynomial.natDegree_uniqueAlgEquiv_le`, `MvPolynomial.totalDegree_uniqueAlgEquiv_symm_le`).
Two bounds on `‖·‖₁` in terms of values:

* `SoS.coeffNorm1_le_of_abs_eval_le`: if `deg g ≤ d` and `|g(x)| ≤ M` on `[0, 1]`, then
  `‖g‖₁ ≤ 8^d M`. Lagrange interpolation at the nodes `j / d`, `j = 0, …, d`: the basis
  polynomial at node `t` has `‖·‖₁ ≤ ∏_{j ≠ t} (d + j) / |t - j| ≤ C(2d, d) C(d, t)`, and these
  sum to `C(2d, d) 2^d ≤ 8^d`.
* `SoS.coeffNorm1_le_mul_one_sub_X`: if `deg s < d`, then `‖s‖₁ ≤ d ‖(1 - x) s‖₁`. Indeed
  `s - x^d s = (1 - x) s ∑_{k < d} x^k`, and `s`, `x^d s` have disjoint supports.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

/-- A univariate polynomial as a polynomial in `X 0` on `Fin 1`. -/
local notation "ofPoly" => AlgEquiv.symm (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1))

/-! ### Interpolation -/

private theorem coeffNorm1_ofPoly_basisDivisor_le (a b : ℝ) :
    coeffNorm1 (ofPoly (Lagrange.basisDivisor a b)) ≤ |a - b|⁻¹ * (1 + |b|) := by
  have e : ofPoly (Lagrange.basisDivisor a b) = C (a - b)⁻¹ * (X 0 - C b) := by
    simp [Lagrange.basisDivisor]
  rw [e, coeffNorm1_C_mul, abs_inv]
  gcongr
  exact (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_X, coeffNorm1_C])

private theorem coeffNorm1_ofPoly_basis_le (s : Finset ℕ) (v : ℕ → ℝ) (t : ℕ) :
    coeffNorm1 (ofPoly (Lagrange.basis s v t)) ≤
      ∏ j ∈ s.erase t, |v t - v j|⁻¹ * (1 + |v j|) := by
  rw [Lagrange.basis, map_prod]
  exact (coeffNorm1_prod_le _ _).trans (prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _)
    fun _ _ ↦ coeffNorm1_ofPoly_basisDivisor_le _ _)

private theorem erase_range_eq {d t : ℕ} (ht : t ≤ d) :
    (range (d + 1)).erase t = range t ∪ Ico (t + 1) (d + 1) := by
  ext j
  simp only [mem_erase, mem_range, mem_union, mem_Ico]
  omega

private theorem disjoint_range_Ico (t d : ℕ) : Disjoint (range t) (Ico (t + 1) (d + 1)) := by
  rw [disjoint_left]
  intro j hj hj'
  simp only [mem_range, mem_Ico] at hj hj'
  omega

/-- `∏_{j ≤ d, j ≠ t} |t - j| = t! (d - t)!`. -/
private theorem prod_erase_dist {d t : ℕ} (ht : t ≤ d) :
    ∏ j ∈ (range (d + 1)).erase t, ((t - j + (j - t) : ℕ) : ℝ) = t ! * (d - t)! := by
  rw [erase_range_eq ht, prod_union (disjoint_range_Ico t d)]
  congr 1
  · rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    congr 1
    omega
  · rw [prod_Ico_eq_prod_range, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr (by congr 1; omega) fun j _ ↦ ?_
    congr 1
    omega

/-- `∏_{j ≤ d, j ≠ t} (d + j) ≤ (2d)! / d!`. -/
private theorem prod_erase_add_le {d t : ℕ} (ht : t ≤ d) :
    ∏ j ∈ (range (d + 1)).erase t, (d + j) ≤ d ! * (d + d).choose d := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    ← prod_range_mul_prod_Ico _ ht, erase_range_eq ht, prod_union (disjoint_range_Ico t d)]
  refine Nat.mul_le_mul (prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ by omega) ?_
  rw [← prod_Ico_add' (fun j ↦ d + j) t d 1]
  exact (prod_congr rfl fun j _ ↦ by ring).le

/-- The norm of the Lagrange basis polynomial at node `t / d`. -/
private theorem prod_node_le {d t : ℕ} (ht : t ≤ d) :
    ∏ j ∈ (range (d + 1)).erase t, |(t : ℝ) / d - j / d|⁻¹ * (1 + |(j : ℝ) / d|) ≤
      (d + d).choose d * d.choose t := by
  have h1 : ∀ j ∈ (range (d + 1)).erase t, |(t : ℝ) / d - j / d|⁻¹ * (1 + |(j : ℝ) / d|) =
      ((d + j : ℕ) : ℝ) / ((t - j + (j - t) : ℕ) : ℝ) := by
    intro j hj
    rw [mem_erase, mem_range] at hj
    have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdist : ((t - j + (j - t) : ℕ) : ℝ) = |(t : ℝ) - j| := by
      rcases le_total j t with h | h
      · rw [abs_of_nonneg (by simpa using h), Nat.sub_eq_zero_of_le h, add_zero,
          Nat.cast_sub h]
      · rw [abs_of_nonpos (by simpa using h), Nat.sub_eq_zero_of_le h, zero_add,
          Nat.cast_sub h, neg_sub]
    rw [hdist, ← sub_div, abs_div, abs_of_pos hd,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg j) hd.le)]
    have : (t : ℝ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Ne.symm hj.1)
    field_simp
    push_cast
    ring
  rw [prod_congr rfl h1, prod_div_distrib, prod_erase_dist ht,
    div_le_iff₀ (by positivity : (0 : ℝ) < t ! * (d - t)!), ← Nat.cast_prod]
  have h2 := prod_erase_add_le ht
  have h3 := Nat.choose_mul_factorial_mul_factorial ht
  calc ((∏ j ∈ (range (d + 1)).erase t, (d + j) : ℕ) : ℝ) ≤ (d ! * (d + d).choose d : ℕ) := by
        exact_mod_cast h2
    _ = (d + d).choose d * d.choose t * (t ! * (d - t)!) := by
        rw [← h3]
        push_cast
        ring

/-- The norms of the Lagrange basis polynomials at the nodes `j / d` sum to at most `8^d`. -/
private theorem sum_prod_node_le (d : ℕ) :
    ∑ t ∈ range (d + 1), ∏ j ∈ (range (d + 1)).erase t,
      |(t : ℝ) / d - j / d|⁻¹ * (1 + |(j : ℝ) / d|) ≤ 8 ^ d := by
  calc _ ≤ ∑ t ∈ range (d + 1), ((d + d).choose d * d.choose t : ℝ) :=
        sum_le_sum fun t ht ↦ prod_node_le (Nat.lt_succ_iff.1 (mem_range.1 ht))
    _ = (d + d).choose d * 2 ^ d := by
        rw [← mul_sum]
        exact_mod_cast congrArg (fun n : ℕ ↦ ((d + d).choose d * n : ℝ)) (Nat.sum_range_choose d)
    _ ≤ 4 ^ d * 2 ^ d := by
        gcongr
        have h : (d + d).choose d ≤ 4 ^ d := by
          calc (d + d).choose d ≤ 2 ^ (d + d) := Nat.choose_le_two_pow _ _
            _ = 4 ^ d := by rw [← two_mul, pow_mul]; norm_num
        exact_mod_cast h
    _ = 8 ^ d := by rw [← mul_pow]; norm_num

/-- **Coefficients from values**: a polynomial in `X 0` of degree at most `d` with `|g(x)| ≤ M`
for `x ∈ [0, 1]` has `‖g‖₁ ≤ 8^d M`. -/
theorem coeffNorm1_le_of_abs_eval_le {g : MvPolynomial (Fin 1) ℝ} {d : ℕ}
    (hg : g.totalDegree ≤ d) {M : ℝ} (hM : ∀ x : Fin 1 → ℝ, 0 ≤ x 0 → x 0 ≤ 1 → |eval x g| ≤ M) :
    coeffNorm1 g ≤ 8 ^ d * M := by
  set p := uniqueAlgEquiv ℝ (Fin 1) g
  have hp : ∀ y, p.eval y = eval (fun _ ↦ y) g := fun _ ↦ eval₂_const_uniqueAlgEquiv
  set v : ℕ → ℝ := fun j ↦ j / d
  set s := range (d + 1)
  have hv : Set.InjOn v s := by
    intro i hi j hj hij
    simp only [s, coe_range, Set.mem_Iio] at hi hj
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · omega
    · have hd' : (d : ℝ) ≠ 0 := by positivity
      simpa [v, div_left_inj₀ hd'] using hij
  have hdeg : p.degree < #s := by
    rw [card_range]
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    exact_mod_cast Nat.lt_succ_of_le ((natDegree_uniqueAlgEquiv_le g).trans hg)
  have hnode : ∀ t ∈ s, |p.eval (v t)| ≤ M := fun t ht ↦ by
    rw [hp]
    have ht' : (t : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 ht)
    exact hM _ (by positivity) (div_le_one_of_le₀ ht' (by positivity))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hnode 0 (by simp [s]))
  have e : g = ∑ t ∈ s, C (p.eval (v t)) * ofPoly (Lagrange.basis s v t) := by
    have hgp : ofPoly p = g := AlgEquiv.symm_apply_apply _ g
    conv_lhs => rw [← hgp, Lagrange.eq_interpolate hv hdeg]
    rw [Lagrange.interpolate_apply, map_sum]
    simp
  calc coeffNorm1 g = coeffNorm1 (∑ t ∈ s, C (p.eval (v t)) *
        ofPoly (Lagrange.basis s v t)) := congrArg _ e
    _ ≤ ∑ t ∈ s, M * ∏ j ∈ s.erase t, |v t - v j|⁻¹ * (1 + |v j|) := by
        refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
        rw [coeffNorm1_C_mul]
        exact mul_le_mul (hnode t ht) (coeffNorm1_ofPoly_basis_le _ _ _) (coeffNorm1_nonneg _)
          hM0
    _ ≤ 8 ^ d * M := by
        rw [← mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (sum_prod_node_le d) hM0

/-! ### Dividing by `1 - x` -/

/-- **Dividing by `1 - x`**: a polynomial in `X 0` of degree less than `d` has
`‖s‖₁ ≤ d ‖(1 - x) s‖₁`. -/
theorem coeffNorm1_le_mul_one_sub_X {s : MvPolynomial (Fin 1) ℝ} {d : ℕ}
    (hs : s.totalDegree < d) : coeffNorm1 s ≤ d * coeffNorm1 ((1 - X 0) * s) := by
  set G : MvPolynomial (Fin 1) ℝ := ∑ k ∈ range d, X 0 ^ k
  have hG : coeffNorm1 G ≤ d := by
    simpa using coeffNorm1_sum_le_card_mul (range d) _ fun k _ ↦ (coeffNorm1_X_pow 0 k).le
  have e : s - X 0 ^ d * s = (1 - X 0) * s * G := by
    rw [mul_comm (1 - X 0) s, mul_assoc, mul_neg_geom_sum]
    ring
  have hsub : coeffNorm1 s ≤ coeffNorm1 (s - X 0 ^ d * s) := by
    have hc : ∀ m ∈ s.support, (s - X 0 ^ d * s).coeff m = s.coeff m := fun m hm ↦ by
      have hm' : m 0 < d := by
        have := le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one] at this
        exact this.trans_lt hs
      rw [← lcoeff_apply, map_sub, lcoeff_apply, lcoeff_apply, X_pow_eq_monomial,
        coeff_monomial_mul']
      simp [Finsupp.single_le_iff, not_le.2 hm']
    have hsupp : s.support ⊆ (s - X 0 ^ d * s).support := fun m hm ↦ by
      rw [mem_support_iff, hc m hm]
      exact mem_support_iff.1 hm
    calc coeffNorm1 s = ∑ m ∈ s.support, |(s - X 0 ^ d * s).coeff m| :=
          sum_congr rfl fun m hm ↦ by rw [hc m hm]
      _ ≤ coeffNorm1 (s - X 0 ^ d * s) :=
          sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ abs_nonneg _
  calc coeffNorm1 s ≤ coeffNorm1 ((1 - X 0) * s * G) := e ▸ hsub
    _ ≤ coeffNorm1 ((1 - X 0) * s) * coeffNorm1 G := coeffNorm1_mul_le _ _
    _ ≤ coeffNorm1 ((1 - X 0) * s) * d := by gcongr
    _ = d * coeffNorm1 ((1 - X 0) * s) := mul_comm _ _

end SoS
