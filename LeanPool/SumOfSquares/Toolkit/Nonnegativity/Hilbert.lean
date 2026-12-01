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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.NewtonPolytope
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic
import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Hilbert's classification of the nonnegative forms that are sums of squares

* `SoS.isSumSq_of_isSumSq_X_sq_mul`: if `X i ^ 2 * p` is a sum of squares of real polynomials,
  so is `p`: in `X i ^ 2 * p = ∑ hⱼ²`, every monomial of the left side has degree at least `2` in
  `X i`, so by half Newton polytopes (`SoS.two_mul_weight_le`) every monomial of every `hⱼ` has
  degree at least `1` in `X i`, and `hⱼ` is divisible by `X i`.
* `SoS.exists_isHomogeneous_nonneg_not_isSumSq` (and `SoS.exists_isHomogeneous_nonneg_not_derives`,
  with no proof from no hypotheses of any degree): **Hilbert's classification**, the forms that are
  not sums of squares. For `n ≥ 3` indeterminates and degree `2d ≥ 4`, except `(n, 2d) = (3, 4)`,
  some nonnegative form of degree `2d` in `n` indeterminates is not a sum of squares:
  `X 0 ^ (2(d - 3))` times the Motzkin form (`n ≥ 3`, `2d ≥ 6`), or `X 0 ^ (2(d - 2))` times the
  Choi–Lam quartic (`n ≥ 4`, `2d ≥ 4`), in the first indeterminates.
* `SoS.forall_isSumSq_iff`: **Hilbert's classification** as an iff. Every nonnegative form of
  degree `2d` in `n` indeterminates is a sum of squares if and only if `n ≤ 2`, `2d ≤ 2`, or
  `(n, 2d) = (3, 4)`.

In the cases `n ≤ 2`, `2d ≤ 2`, and `(n, 2d) = (3, 4)` every nonnegative form is a sum of squares:
binary forms (`SoS.isSumSq_binary_form`), quadratic forms (`SoS.isSumSq_of_totalDegree_le_two`),
and ternary quartics (Hilbert, `SoS.isSumSq_ternary_quartic`).

## References

* [Lau09] M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*, in
  Emerging Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149, Springer (2009).
* [Hil88] D. Hilbert, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*,
  Math. Ann. 32 (1888).
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-- In a sum of squares `X i ^ 2 * p = ∑ q ∈ L, q * q`, every `q ∈ L` is divisible by `X i`: its
monomials lie in half the Newton polytope of `X i ^ 2 * p`, so have positive degree in `X i`. -/
private theorem X_dvd_of_X_sq_mul_eq {σ : Type*} {i : σ} {p : MvPolynomial σ ℝ}
    {L : List (MvPolynomial σ ℝ)} (h : X i ^ 2 * p = (L.map fun q ↦ q * q).sum)
    {q : MvPolynomial σ ℝ} (hq : q ∈ L) : X i ∣ q := by
  classical
  refine X_dvd_iff_modMonomial_eq_zero.2 (eq_zero_iff.2 fun β ↦ ?_)
  by_cases hβ : Finsupp.single i 1 ≤ β
  · exact coeff_modMonomial_of_le _ hβ
  rw [coeff_modMonomial_of_not_le _ hβ]
  by_contra hne
  have hw := two_mul_weight_le (Pi.single i (-1)) (c := -2) (fun α hα ↦ ?_) hq
    (mem_support_iff.2 hne)
  · rw [Finsupp.weight_single_index, smul_neg, nsmul_one] at hw
    rw [Finsupp.single_le_iff] at hβ
    omega
  · rw [← h, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul'] at hα
    split_ifs at hα with h2
    · rw [Finsupp.single_le_iff] at h2
      rw [Finsupp.weight_single_index, smul_neg, nsmul_one]
      omega
    · exact absurd rfl hα

/-- If `X i ^ 2 * p` is a sum of squares of real polynomials, so is `p`. -/
theorem isSumSq_of_isSumSq_X_sq_mul {σ : Type*} {i : σ} {p : MvPolynomial σ ℝ}
    (h : IsSumSq (X i ^ 2 * p)) : IsSumSq p := by
  obtain ⟨L, hL⟩ := h.exists_list
  choose! g hg using fun q (hq : q ∈ L) ↦ X_dvd_of_X_sq_mul_eq hL hq
  have hsum : (L.map fun q ↦ q * q).sum = X i ^ 2 * ((L.map g).map fun q ↦ q * q).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
    rw [Function.comp_apply]
    calc q * q = (X i * g q) * (X i * g q) := by rw [← hg q hq]
      _ = X i ^ 2 * (g q * g q) := by ring
  rw [hsum] at hL
  rw [mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero i)) hL]
  exact IsSumSq.list_sum_mul_self _

/-- If `X i ^ (2 * k) * p` is a sum of squares of real polynomials, so is `p`. -/
private theorem isSumSq_of_isSumSq_X_pow_mul {σ : Type*} {i : σ} {p : MvPolynomial σ ℝ} (k : ℕ)
    (h : IsSumSq (X i ^ (2 * k) * p)) : IsSumSq p := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (isSumSq_of_isSumSq_X_sq_mul (i := i) ?_)
    rwa [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]

/-- The Motzkin form is homogeneous of degree `6`. -/
private theorem isHomogeneous_motzkin : motzkin.IsHomogeneous 6 := by
  refine .sub (.add (.add ?_ ?_) ?_) ?_
  · exact (isHomogeneous_X_pow _ 4).mul (isHomogeneous_X_pow _ 2)
  · exact (isHomogeneous_X_pow _ 2).mul (isHomogeneous_X_pow _ 4)
  · exact isHomogeneous_X_pow _ 6
  · exact ((isHomogeneous_C_mul_X_pow _ _ 2).mul (isHomogeneous_X_pow _ 2)).mul
      (isHomogeneous_X_pow _ 2)

/-- The Choi–Lam quartic is homogeneous of degree `4`. -/
private theorem isHomogeneous_choiLam : choiLam.IsHomogeneous 4 := by
  refine .sub (.add (.add (.add ?_ ?_) ?_) ?_) ?_
  · exact isHomogeneous_X_pow _ 4
  · exact (isHomogeneous_X_pow _ 2).mul (isHomogeneous_X_pow _ 2)
  · exact (isHomogeneous_X_pow _ 2).mul (isHomogeneous_X_pow _ 2)
  · exact (isHomogeneous_X_pow _ 2).mul (isHomogeneous_X_pow _ 2)
  · exact (((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _)).mul
      (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

/-- A nonnegative form `q` of degree `e` in `m ≤ n` indeterminates that is not a sum of squares
gives one of degree `2k + e` in `n` indeterminates: `X i ^ (2k) * q`, in the first `m` ones. -/
private theorem exists_of_le {m n e D : ℕ} (hmn : m ≤ n) {q : MvPolynomial (Fin m) ℝ} (i : Fin m)
    (hq : q.IsHomogeneous e) (hnn : ∀ x, 0 ≤ eval x q) (hns : ¬ IsSumSq q) {k : ℕ}
    (hD : 2 * k + e = D) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous D ∧ (∀ x, 0 ≤ eval x p) ∧ ¬ IsSumSq p := by
  refine ⟨rename (Fin.castLE hmn) (X i ^ (2 * k) * q), ?_, fun x ↦ ?_, fun h ↦ hns ?_⟩
  · subst hD
    exact ((isHomogeneous_X_pow i (2 * k)).mul hq).rename_isHomogeneous
  · rw [eval_rename, map_mul, map_pow, eval_X, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (hnn _)
  · have h' := h.map (killCompl (Fin.castLE_injective hmn))
    rw [killCompl_rename_app] at h'
    exact isSumSq_of_isSumSq_X_pow_mul k h'

/-- **Hilbert's classification**, the forms that are not sums of squares: for `n ≥ 3`
indeterminates and degree `2d ≥ 4`, except `(n, 2d) = (3, 4)`, some nonnegative form of degree
`2d` in `n` indeterminates is not a sum of squares.

Known; Hilbert's theorem [Lau09, Theorem 3.4] (for polynomials in `n - 1` indeterminates of
degree `2d`, which homogenize to forms in `n`), from [Hil88]. -/
theorem exists_isHomogeneous_nonneg_not_isSumSq {n d : ℕ} (h : 3 ≤ n ∧ 3 ≤ d ∨ 4 ≤ n ∧ 2 ≤ d) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous (2 * d) ∧ (∀ x, 0 ≤ eval x p) ∧
      ¬ IsSumSq p := by
  rcases h with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact exists_of_le hn 0 isHomogeneous_motzkin eval_motzkin_nonneg not_isSumSq_motzkin
      (k := d - 3) (by omega)
  · exact exists_of_le hn 0 isHomogeneous_choiLam eval_choiLam_nonneg not_isSumSq_choiLam
      (k := d - 2) (by omega)

/-- For `n ≥ 3` indeterminates and degree `2d ≥ 4`, except `(n, 2d) = (3, 4)`, some nonnegative
form of degree `2d` in `n` indeterminates has no sum-of-squares proof from no hypotheses, of any
degree and size.

Known; Hilbert's theorem [Lau09, Theorem 3.4] (for polynomials in `n - 1` indeterminates of
degree `2d`, which homogenize to forms in `n`), from [Hil88]. -/
theorem exists_isHomogeneous_nonneg_not_derives {n d : ℕ} (h : 3 ≤ n ∧ 3 ≤ d ∨ 4 ≤ n ∧ 2 ≤ d) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous (2 * d) ∧ (∀ x, 0 ≤ eval x p) ∧
      ∀ k q Z, ¬ Derives (∅ : System (Fin n)) k q Z p := by
  obtain ⟨p, hp, hnn, hns⟩ := exists_isHomogeneous_nonneg_not_isSumSq h
  exact ⟨p, hp, hnn, fun _ _ _ hd ↦ hns hd.isSumSq_of_empty⟩

/-- A nonnegative form of even degree in `n ≤ 2` indeterminates is a sum of squares: renamed into
`Fin 2`, it is a nonnegative binary form (`SoS.isSumSq_binary_form`). -/
private theorem isSumSq_of_le_two {n d : ℕ} (hn : n ≤ 2) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (2 * d)) (hnn : ∀ x, 0 ≤ eval x p) : IsSumSq p := by
  have h := (isSumSq_binary_form (hp.rename_isHomogeneous (f := Fin.castLE hn)) fun t ↦ by
    rw [eval_rename]
    exact hnn _).map (killCompl (Fin.castLE_injective hn))
  rwa [killCompl_rename_app] at h

/-- **Hilbert's classification**: every nonnegative form of degree `2d` in `n` indeterminates is
a sum of squares if and only if `n ≤ 2`, `2d ≤ 2`, or `(n, 2d) = (3, 4)`.

Known; Hilbert's theorem [Lau09, Theorem 3.4] (for polynomials in `n - 1` indeterminates of
degree `2d`, which homogenize to forms in `n`), from [Hil88]. -/
theorem forall_isSumSq_iff {n d : ℕ} :
    (∀ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous (2 * d) → (∀ x, 0 ≤ eval x p) → IsSumSq p) ↔
      n ≤ 2 ∨ d ≤ 1 ∨ n = 3 ∧ d = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnd
    obtain ⟨p, hp, hnn, hns⟩ := exists_isHomogeneous_nonneg_not_isSumSq (n := n) (d := d)
      (by omega)
    exact hns (h p hp hnn)
  · rintro (hn | hd | ⟨rfl, rfl⟩) p hp hnn
    · exact isSumSq_of_le_two hn hp hnn
    · exact isSumSq_of_totalDegree_le_two (hp.totalDegree_le.trans (by omega)) hnn
    · exact isSumSq_ternary_quartic hp hnn

end SoS
