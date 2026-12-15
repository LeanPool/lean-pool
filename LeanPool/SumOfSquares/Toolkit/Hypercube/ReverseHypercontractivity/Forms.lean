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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.ReverseHypercontractivity.Factorization
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Univariate
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The forms of the two-point inequality

For `m ≥ 1`, `σ² = 1 - 1/(2m)`, and `p± = (1 ± σ)/2`, there are six binary forms `Uᵣ(x, y)` and six
`Vᵣ(x, y)` of degree `m` (`SoS.Cube.ReverseHC.exists_forms`) with

  `∑ᵣ Uᵣ² = p₊ (y + x)^{2m} + p₋ (y - x)^{2m}`,  `∑ᵣ Vᵣ² = p₋ (y + x)^{2m} + p₊ (y - x)^{2m}`,
  `∑ᵣ Uᵣ Vᵣ = y^{2m}`.

**Proof.** Dehomogenize at `y = 1`, `x = t`: the claim is that `Q = [[A, 1], [1, B]]` is a Gram
matrix `Fᵀ F` of real polynomials of degree at most `m`, for `A = p₊ P₊ + p₋ P₋` and
`B = p₋ P₊ + p₊ P₋`, where `P± = (1 ± t)^{2m}`.

* `A` is monic of degree `2m` and positive on `ℝ`.
* `A B - 1 = (P₊ - P₋)²/(8m) + (1 - t²)^{2m} - 1`, since `p₊ p₋ = (1 - σ²)/4 = 1/(8m)`. It is
  nonnegative on `ℝ`, as `|P₊ - P₋| ≥ 4m |t|` and `(1 - t²)^{2m} ≥ 1 - 2m t²`, so
  `A B - 1 = a² + b²` with `deg a, deg b ≤ 2m` (`SoS.exists_sq_add_sq_of_nonneg`).
* So `A Q = F₀ᵀ F₀` for the rows `(A, 1)`, `(0, a)`, `(0, b)` of degree at most `2m`. Removing the
  real factor `A` (`Polynomial.exists_conjGram_eq_of_eq_map_mul`) gives a complex `G` of degree at
  most `m` with `G^⋆ G = Q`. The real and imaginary parts of the rows of `G` are real rows with
  Gram matrix `Q`, as `Q` is real; homogenize them (`Polynomial.homogenize`).
-/
@[expose] public section

namespace SoS.Cube.ReverseHC

open Polynomial Finset

/-! ### Real and imaginary parts of complex polynomials -/

/-- The real polynomial with the coefficients `f (p.coeff n)`, for `f 0 = 0`. -/
private noncomputable def coeffMap (f : ℂ → ℝ) (p : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ range (p.natDegree + 1), C (f (p.coeff n)) * X ^ n

private theorem coeff_coeffMap {f : ℂ → ℝ} (hf : f 0 = 0) (p : ℂ[X]) (k : ℕ) :
    (coeffMap f p).coeff k = f (p.coeff k) := by
  simp only [coeffMap, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), hf]

private theorem natDegree_coeffMap_le (f : ℂ → ℝ) (p : ℂ[X]) :
    (coeffMap f p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun _ hn ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hn))

/-- `p = Re p + i Im p`. -/
private theorem eq_coeffMap_re_add_im (p : ℂ[X]) :
    p = (coeffMap Complex.re p).map (algebraMap ℝ ℂ) +
      C Complex.I * (coeffMap Complex.im p).map (algebraMap ℝ ℂ) := by
  ext k
  simp only [coeff_add, coeff_map, coeff_C_mul, coeff_coeffMap Complex.zero_re,
    coeff_coeffMap Complex.zero_im, Complex.coe_algebraMap]
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

private theorem coeffMap_re_add_I_mul (S T : ℝ[X]) :
    coeffMap Complex.re (S.map (algebraMap ℝ ℂ) + C Complex.I * T.map (algebraMap ℝ ℂ)) = S := by
  ext k
  simp [coeff_coeffMap Complex.zero_re, coeff_map]

private theorem map_conj_map_ofReal (p : ℝ[X]) :
    (p.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = p.map (algebraMap ℝ ℂ) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun x ↦ Complex.conj_ofReal x

/-- `conj(p) q = (Re p Re q + Im p Im q) + i (Re p Im q - Im p Re q)`. -/
private theorem map_conj_mul (p q : ℂ[X]) :
    p.map (starRingEnd ℂ) * q =
      (coeffMap Complex.re p * coeffMap Complex.re q +
        coeffMap Complex.im p * coeffMap Complex.im q).map (algebraMap ℝ ℂ) +
      C Complex.I * (coeffMap Complex.re p * coeffMap Complex.im q -
        coeffMap Complex.im p * coeffMap Complex.re q).map (algebraMap ℝ ℂ) := by
  have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  conv_lhs => rw [eq_coeffMap_re_add_im p, eq_coeffMap_re_add_im q]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C,
    map_conj_map_ofReal, Complex.conj_I, C_neg]
  linear_combination -((coeffMap Complex.im p).map (algebraMap ℝ ℂ) *
    (coeffMap Complex.im q).map (algebraMap ℝ ℂ)) * hI

/-- If `G^⋆ G = Q` for a real `Q`, the real and imaginary parts of the rows of `G` are rows with
Gram matrix `Q`. -/
private theorem sum_coeffMap_eq {ι κ : Type*} [Fintype ι] {G : ι → κ → ℂ[X]}
    {Q : κ → κ → ℝ[X]} (h : Polynomial.conjGram G = fun i j ↦ (Q i j).map (algebraMap ℝ ℂ))
    (i j : κ) : ∑ r, (coeffMap Complex.re (G r i) * coeffMap Complex.re (G r j) +
      coeffMap Complex.im (G r i) * coeffMap Complex.im (G r j)) = Q i j := by
  have h' := congrFun (congrFun h i) j
  simp only [conjGram, map_conj_mul, sum_add_distrib, ← Polynomial.map_sum, ← mul_sum] at h'
  have := congrArg (coeffMap Complex.re) h'
  rwa [coeffMap_re_add_I_mul, ← add_zero ((Q i j).map _), ← mul_zero (C Complex.I),
    ← Polynomial.map_zero (algebraMap ℝ ℂ), coeffMap_re_add_I_mul, ← sum_add_distrib] at this

/-! ### The diagonal entries -/

/-- `A(t) = p₊ (1 + t)^{2m} + p₋ (1 - t)^{2m}` for `p± = (1 ± σ)/2`; the other diagonal entry
is `B(t) = A(-t)`, the same polynomial at `-σ`. -/
private noncomputable def polyA (m : ℕ) (σ : ℝ) : ℝ[X] :=
  C ((1 + σ) / 2) * (1 + X) ^ (2 * m) + C ((1 - σ) / 2) * (1 - X) ^ (2 * m)

private theorem eval_polyA (m : ℕ) (σ t : ℝ) :
    (polyA m σ).eval t = (1 + σ) / 2 * (1 + t) ^ (2 * m) + (1 - σ) / 2 * (1 - t) ^ (2 * m) := by
  simp [polyA]

private theorem natDegree_polyA_le (m : ℕ) (σ : ℝ) : (polyA m σ).natDegree ≤ 2 * m := by
  have h₁ : ((1 : ℝ[X]) + X).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have h₂ : ((1 : ℝ[X]) - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ h₁).trans_eq (mul_one _))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ h₂).trans_eq (mul_one _))

private theorem coeff_polyA (m : ℕ) (σ : ℝ) : (polyA m σ).coeff (2 * m) = 1 := by
  have h₁ := coeff_pow_of_natDegree_le (m := 2 * m) (n := 1) (p := (1 : ℝ[X]) + X)
    ((natDegree_add_le _ _).trans (by simp))
  have h₂ := coeff_pow_of_natDegree_le (m := 2 * m) (n := 1) (p := (1 : ℝ[X]) - X)
    ((natDegree_sub_le _ _).trans (by simp))
  have c₁ : ((1 : ℝ[X]) + X).coeff 1 = 1 := by rw [coeff_add, coeff_X_one, coeff_one]; simp
  have c₂ : ((1 : ℝ[X]) - X).coeff 1 = -1 := by rw [coeff_sub, coeff_X_one, coeff_one]; simp
  rw [mul_one, c₁, one_pow] at h₁
  rw [mul_one, c₂, (even_two_mul m).neg_one_pow] at h₂
  rw [polyA, coeff_add, coeff_C_mul, coeff_C_mul, h₁, h₂]
  ring

private theorem natDegree_polyA (m : ℕ) (σ : ℝ) : (polyA m σ).natDegree = 2 * m :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_polyA_le m σ)
    (by rw [coeff_polyA]; exact one_ne_zero)

private theorem monic_polyA (m : ℕ) (σ : ℝ) : (polyA m σ).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyA, coeff_polyA]

private theorem eval_polyA_pos {σ : ℝ} (hσ : |σ| < 1) (m : ℕ) (t : ℝ) : 0 < (polyA m σ).eval t := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hσ
  have ha : 0 < (1 + σ) / 2 := by linarith
  have hb : 0 < (1 - σ) / 2 := by linarith
  have hP := (even_two_mul m).pow_nonneg (1 + t)
  have hQ := (even_two_mul m).pow_nonneg (1 - t)
  rw [eval_polyA]
  by_cases ht : 1 + t = 0
  · have := (even_two_mul m).pow_pos (show 1 - t ≠ 0 by linarith)
    positivity
  · have := (even_two_mul m).pow_pos ht
    positivity

/-! ### The determinant -/

/-- `(1 + s)^n + (1 - s)^n ≥ 2` and `(1 + s)^n - (1 - s)^n ≥ 2ns` for `s ≥ 0`. -/
private theorem two_le_add_pow_and_le_sub_pow (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    2 ≤ (1 + s) ^ n + (1 - s) ^ n ∧ 2 * n * s ≤ (1 + s) ^ n - (1 - s) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have hD : 0 ≤ s * ((1 + s) ^ n - (1 - s) ^ n) :=
      mul_nonneg hs (le_trans (mul_nonneg (by positivity) hs) h₂)
    have hE := mul_le_mul_of_nonneg_left h₁ hs
    have e₁ : (1 + s) ^ (n + 1) + (1 - s) ^ (n + 1) =
        (1 + s) ^ n + (1 - s) ^ n + s * ((1 + s) ^ n - (1 - s) ^ n) := by ring
    have e₂ : (1 + s) ^ (n + 1) - (1 - s) ^ (n + 1) =
        (1 + s) ^ n - (1 - s) ^ n + s * ((1 + s) ^ n + (1 - s) ^ n) := by ring
    rw [e₁, e₂]
    push_cast
    constructor <;> linarith

/-- `((1 + t)^n - (1 - t)^n)² ≥ (2nt)²`. -/
private theorem sq_le_sq_pow_sub_pow (n : ℕ) (t : ℝ) :
    (2 * n * t) ^ 2 ≤ ((1 + t) ^ n - (1 - t) ^ n) ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact pow_le_pow_left₀ (mul_nonneg (by positivity) ht)
      (two_le_add_pow_and_le_sub_pow n ht).2 2
  · have h := (two_le_add_pow_and_le_sub_pow n (neg_nonneg.2 ht)).2
    rw [show (2 * n * t) ^ 2 = (2 * n * -t) ^ 2 by ring,
      show ((1 + t) ^ n - (1 - t) ^ n) ^ 2 = ((1 + -t) ^ n - (1 - -t) ^ n) ^ 2 by ring]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (neg_nonneg.2 ht)) h 2

/-- `(1 - t²)^{2m} ≥ 1 - 2m t²`. -/
private theorem one_sub_le_one_sub_sq_pow {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    1 - 2 * m * t ^ 2 ≤ (1 - t ^ 2) ^ (2 * m) := by
  rcases le_or_gt (t ^ 2) 2 with ht | ht
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t ^ 2 by linarith) (2 * m)
    rw [← sub_eq_add_neg] at h
    push_cast at h
    linarith
  · have h₀ := (even_two_mul m).pow_nonneg (1 - t ^ 2)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

/-- `A B ≥ 1` on `ℝ`: `A B - 1 = (P - Q)²/(8m) + (1 - t²)^{2m} - 1`. -/
private theorem one_le_eval_polyA_mul {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ : σ ^ 2 = 1 - 1 / (2 * m)) (t : ℝ) :
    1 ≤ (polyA m σ).eval t * (polyA m (-σ)).eval t := by
  rw [eval_polyA, eval_polyA]
  set P := (1 + t) ^ (2 * m)
  set Q := (1 - t) ^ (2 * m)
  have hPQ : P * Q = (1 - t ^ 2) ^ (2 * m) := by
    rw [← mul_pow]
    ring
  have hD := sq_le_sq_pow_sub_pow (2 * m) t
  have hE := one_sub_le_one_sub_sq_pow hm t
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ((1 + σ) / 2 * P + (1 - σ) / 2 * Q) * ((1 + -σ) / 2 * P + (1 - -σ) / 2 * Q) =
      (1 - σ ^ 2) / 4 * (P - Q) ^ 2 + P * Q := by ring
  rw [key, hσ, hPQ]
  have h8 : 2 * m * t ^ 2 ≤ (1 - (1 - 1 / (2 * m))) / 4 * (P - Q) ^ 2 := by
    rw [show (1 - (1 - 1 / (2 * (m : ℝ)))) / 4 = 1 / (8 * m) by field_simp; ring,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    push_cast at hD
    nlinarith
  linarith

/-- `A B - 1 = a² + b²` with `deg a, deg b ≤ 2m`. -/
private theorem exists_polyA_mul_sub_one {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ : σ ^ 2 = 1 - 1 / (2 * m)) :
    ∃ a b : ℝ[X], a.natDegree ≤ 2 * m ∧ b.natDegree ≤ 2 * m ∧
      polyA m σ * polyA m (-σ) - 1 = a ^ 2 + b ^ 2 := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_of_nonneg (p := polyA m σ * polyA m (-σ) - 1)
    fun t ↦ by
      rw [eval_sub, eval_mul, eval_one, sub_nonneg]
      exact one_le_eval_polyA_mul hm hσ t
  have hdeg : (a ^ 2 + b ^ 2).natDegree ≤ 4 * m := by
    rw [← hab]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
    have := natDegree_polyA_le m σ
    have := natDegree_polyA_le m (-σ)
    omega
  rw [natDegree_sq_add_sq] at hdeg
  have ha := le_max_left a.natDegree b.natDegree
  have hb := le_max_right a.natDegree b.natDegree
  exact ⟨a, b, by omega, by omega, hab⟩

/-! ### The Gram matrix -/

/-- `Q = [[A, 1], [1, B]] = G^⋆ G` for a complex `G` with three rows of degree at most `m`. -/
private theorem exists_conjGram {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : σ ^ 2 = 1 - 1 / (2 * m)) :
    ∃ G : Fin 3 → Fin 2 → ℂ[X], (∀ r j, (G r j).natDegree ≤ m) ∧
      conjGram G = fun i j ↦
        (![![polyA m σ, 1], ![1, polyA m (-σ)]] i j).map (algebraMap ℝ ℂ) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_polyA_mul_sub_one hm hσ
  have hσ1 : |σ| < 1 := by
    have : (0 : ℝ) < 1 / (2 * m) := by positivity
    exact abs_lt_of_sq_lt_sq' (by linarith) zero_le_one |> fun h ↦ abs_lt.2 h
  have hab' : (polyA m σ).map (algebraMap ℝ ℂ) * (polyA m (-σ)).map (algebraMap ℝ ℂ) =
      1 + a.map (algebraMap ℝ ℂ) ^ 2 + b.map (algebraMap ℝ ℂ) ^ 2 := by
    have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hab
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_add,
      Polynomial.map_pow] at this
    linear_combination this
  refine exists_conjGram_eq_of_eq_map_mul m (monic_polyA m σ) (natDegree_polyA m σ)
    (fun t ↦ (eval_polyA_pos hσ1 m t).ne') (d := m)
    (F := ![![(polyA m σ).map (algebraMap ℝ ℂ), 1], ![0, a.map (algebraMap ℝ ℂ)],
      ![0, b.map (algebraMap ℝ ℂ)]]) (fun r j ↦ ?_) fun i j ↦ ?_
  · have := natDegree_polyA m σ
    fin_cases r <;> fin_cases j <;> simp [natDegree_map] <;> omega
  · fin_cases i <;> fin_cases j <;> simp [conjGram, Fin.sum_univ_three, map_conj_map_ofReal]
    linear_combination -hab'

/-! ### The forms -/

private theorem homogenize_polyA (m : ℕ) (σ : ℝ) :
    (polyA m σ).homogenize (2 * m) =
      MvPolynomial.C ((1 + σ) / 2) * (MvPolynomial.X 1 + MvPolynomial.X 0) ^ (2 * m) +
        MvPolynomial.C ((1 - σ) / 2) * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (2 * m) := by
  refine homogenize_eq_of_isHomogeneous ?_ ?_
  · have h₁ := ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X ℝ 0)).pow (2 * m)
    have h₂ := ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X ℝ 0)).pow (2 * m)
    rw [one_mul] at h₁ h₂
    exact (h₁.C_mul _).add (h₂.C_mul _)
  · simp [polyA, Polynomial.algebraMap_eq]

/-- **The forms of the two-point inequality**: for `m ≥ 1` and `σ² = 1 - 1/(2m)`, with
`p± = (1 ± σ)/2`, `x = X 0`, and `y = X 1`, there are binary forms `Uᵣ`, `Vᵣ` of degree `m` with
`∑ᵣ Uᵣ² = p₊ (y + x)^{2m} + p₋ (y - x)^{2m}`, `∑ᵣ Vᵣ² = p₋ (y + x)^{2m} + p₊ (y - x)^{2m}`, and
`∑ᵣ Uᵣ Vᵣ = y^{2m}`. -/
theorem exists_forms {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : σ ^ 2 = 1 - 1 / (2 * m)) :
    ∃ U V : Fin 3 × Bool → MvPolynomial (Fin 2) ℝ,
      (∀ r, (U r).IsHomogeneous m) ∧ (∀ r, (V r).IsHomogeneous m) ∧
      ∑ x, U x ^ 2 =
          MvPolynomial.C ((1 + σ) / 2) * (MvPolynomial.X 1 + MvPolynomial.X 0) ^ (2 * m) +
            MvPolynomial.C ((1 - σ) / 2) * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (2 * m) ∧
        ∑ x, V x ^ 2 =
          MvPolynomial.C ((1 - σ) / 2) * (MvPolynomial.X 1 + MvPolynomial.X 0) ^ (2 * m) +
            MvPolynomial.C ((1 + σ) / 2) * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (2 * m) ∧
        ∑ x, U x * V x = MvPolynomial.X 1 ^ (2 * m) := by
  obtain ⟨G, hGd, hG⟩ := exists_conjGram hm hσ
  let row : Fin 2 → Fin 3 × Bool → ℝ[X] := fun j x ↦
    if x.2 then coeffMap Complex.im (G x.1 j) else coeffMap Complex.re (G x.1 j)
  have hrow : ∀ i j, ∑ x, row i x * row j x = ![![polyA m σ, 1], ![1, polyA m (-σ)]] i j :=
    fun i j ↦ by
      rw [← sum_coeffMap_eq hG i j, Fintype.sum_prod_type]
      exact sum_congr rfl fun r _ ↦ by simp [row, add_comm]
  have hdeg : ∀ j x, (row j x).natDegree ≤ m := fun j x ↦ by
    simp only [row]
    split_ifs <;> exact (natDegree_coeffMap_le _ _).trans (hGd _ _)
  have hhom : ∀ i j, ∑ x, (row i x).homogenize m * (row j x).homogenize m =
      (![![polyA m σ, 1], ![1, polyA m (-σ)]] i j).homogenize (2 * m) := fun i j ↦ by
    rw [← hrow, homogenize_finsetSum, two_mul]
    exact sum_congr rfl fun x _ ↦ (homogenize_mul _ _ (hdeg i x) (hdeg j x)).symm
  refine ⟨fun x ↦ (row 0 x).homogenize m, fun x ↦ (row 1 x).homogenize m,
    fun _ ↦ isHomogeneous_homogenize _, fun _ ↦ isHomogeneous_homogenize _, ?_, ?_, ?_⟩
  · simp only [sq]
    rw [hhom 0 0]
    exact homogenize_polyA m σ
  · simp only [sq]
    rw [hhom 1 1]
    have h := homogenize_polyA m (-σ)
    rwa [← sub_eq_add_neg, sub_neg_eq_add] at h
  · rw [hhom 0 1]
    simp

end SoS.Cube.ReverseHC
