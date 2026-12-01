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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Hobson

/-!
# Reznick's inverse form

For a form `p` of degree `d` in `n = |ι|` variables and `r ≥ 0`, Reznick's inverse form is
`F = ∑_{ℓ ≤ d/2} (-1)^ℓ |x|^{2ℓ} Δ^ℓ p / (4^ℓ ℓ! (n/2 + r + d - 1)_ℓ)` (`SoS.Reznick.invForm`),
with the falling factorial `(a)_ℓ = a (a - 1) ⋯ (a - ℓ + 1)` (`SoS.Reznick.invDenom`).

* `SoS.Reznick.expect_invForm`: `E_g[F(g) ⟨g, x⟩^{2r + d}] = (2r + d)!/(2^r r!) |x|^{2r} p(x)`.
* `SoS.Reznick.invForm_isHomogeneous`: `F` is a form of degree `d`.

**Proof.** By the squared-norm rule, `E_g[|g|^{2ℓ} Δ^ℓ p(g) ⟨g, x⟩^N] =
2^ℓ (n/2 + r + d - 1)_ℓ E_g[Δ^ℓ p(g) ⟨g, x⟩^N]` for `N = 2r + d`, and Hobson's formula expands
the right side in the `|x|^{2(r + w)} Δ^w p(x)`. The coefficient of `w ≥ 1` is a multiple of
`∑_{ℓ ≤ w} (-1)^ℓ binom(w, ℓ) = 0`, and that of `w = 0` is `N!/(2^r r!)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

open scoped Nat

namespace Reznick

variable {ι : Type*} [Fintype ι]

/-- The falling factorial `(n/2 + r + d - 1)_ℓ = ∏_{k < ℓ} (n/2 + r + d - 1 - k)`. -/
noncomputable def invDenom (n r d l : ℕ) : ℝ := ∏ k ∈ range l, ((n : ℝ) / 2 + r + d - 1 - k)

/-- **Reznick's inverse form**
`F = ∑_{ℓ ≤ d/2} (-1)^ℓ |x|^{2ℓ} Δ^ℓ p / (4^ℓ ℓ! (n/2 + r + d - 1)_ℓ)`. -/
noncomputable def invForm (p : MvPolynomial ι ℝ) (d r : ℕ) : MvPolynomial ι ℝ :=
  ∑ l ∈ range (d / 2 + 1),
    ((-1) ^ l / (4 ^ l * l ! * invDenom (Fintype.card ι) r d l)) • (normSq ^ l * (lap ^ l) p)

/-- `(n/2 + r + d - 1)_ℓ > 0` for `ℓ ≤ d/2`: each factor is at least `n/2 + r + d/2`. -/
theorem invDenom_pos (n r d : ℕ) {l : ℕ} (hl : l ≤ d / 2) : 0 < invDenom n r d l := by
  refine prod_pos fun k hk ↦ ?_
  have hk' : 2 * ((k : ℝ) + 1) ≤ d := by
    have := mem_range.mp hk
    exact_mod_cast (by omega : 2 * (k + 1) ≤ d)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  linarith

/-- Reznick's inverse form of a form of degree `d` is a form of degree `d`. -/
theorem invForm_isHomogeneous {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) (r : ℕ) :
    (invForm p d r).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun l hl ↦ ?_
  have h : 2 * l + (d - 2 * l) = d := by have := mem_range.mp hl; omega
  rw [smul_eq_C_mul]
  exact (h ▸ (isHomogeneous_normSq.pow l).mul (isHomogeneous_lap_pow hp l)).C_mul _

/-! ### The expectation of the inverse form -/

omit [Fintype ι] in
private theorem map_smul_real (c : ℝ) (q : MvPolynomial ι ℝ) :
    (c • q).map (algebraMap ℝ (MvPolynomial ι ℝ)) =
      c • q.map (algebraMap ℝ (MvPolynomial ι ℝ)) := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, algebraMap_smul]

/-- The squared-norm rule iterated: `E_g[|g|^{2ℓ} K(g)] = ∏_{i < ℓ} (n + 2i + k) E_g[K(g)]`. -/
private theorem expect_normSq_pow_mul {R : Type*} [CommRing R] [Algebra ℝ R]
    {K : MvPolynomial ι R} {k : ℕ} (hK : K.IsHomogeneous k) (l : ℕ) :
    Gaussian.expect (normSq ^ l * K) =
      (∏ i ∈ range l, ((Fintype.card ι + (2 * i + k) : ℕ) : ℝ)) • Gaussian.expect K := by
  induction l with
  | zero => rw [pow_zero, one_mul, prod_range_zero, one_smul]
  | succ l ih =>
    rw [pow_succ', mul_assoc, expect_normSq_mul ((isHomogeneous_normSq.pow l).mul hK), ih,
      smul_smul, prod_range_succ, mul_comm]

private theorem prod_eq_two_pow_mul_invDenom (n r : ℕ) {d l : ℕ} (hl : 2 * l ≤ d) :
    ∏ i ∈ range l, ((n + (2 * i + (d - 2 * l + (2 * r + d))) : ℕ) : ℝ) =
      2 ^ l * invDenom n r d l := by
  have h : (2 : ℝ) ^ l * invDenom n r d l =
      ∏ i ∈ range l, (2 * ((n : ℝ) / 2 + r + d - 1 - ((l - 1 - i : ℕ) : ℝ))) := by
    rw [prod_mul_distrib, prod_const, card_range, invDenom,
      prod_range_reflect (fun k : ℕ ↦ (n : ℝ) / 2 + r + d - 1 - k) l]
  rw [h]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have e1 : ((d - 2 * l : ℕ) : ℝ) = d - 2 * l := by rw [Nat.cast_sub hl]; push_cast; ring
  have e2 : ((l - 1 - i : ℕ) : ℝ) = l - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  push_cast [e1, e2]
  ring

private theorem hobsonCoeff_eq (r : ℕ) {d l : ℕ} (hl : 2 * l ≤ d) (j : ℕ) :
    hobsonCoeff (2 * r + d) (d - 2 * l) j =
      ((2 * r + d)! : ℝ) / (2 ^ (r + (l + j)) * (r + (l + j))! * 2 ^ j * j !) := by
  have h : (2 * r + d + 2 * j - (d - 2 * l)) / 2 = r + (l + j) := by omega
  rw [hobsonCoeff, ite_eq_left (by omega), h]

private theorem coeff_eq {D : ℝ} (hD : D ≠ 0) (N r l j : ℕ) :
    (-1) ^ l / (4 ^ l * l ! * D) * (2 ^ l * D) *
        ((N ! : ℝ) / (2 ^ (r + (l + j)) * (r + (l + j))! * 2 ^ j * j !)) =
      (-1) ^ l * ((l + j).choose l : ℝ) *
        ((N ! : ℝ) / (2 ^ (r + (l + j)) * (r + (l + j))! * 2 ^ (l + j) * (l + j)!)) := by
  have hc : ((l + j).choose l : ℝ) * j ! * l ! = (l + j)! := by
    rw [add_comm l j]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j l
  have hc0 : ((l + j).choose l : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right l j)).ne'
  rw [← hc, show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
  field_simp
  ring

/-- The `ℓ`-th term of `E_g[F(g) ⟨g, x⟩^{2r + d}]`, expanded by the squared-norm rule and
Hobson's formula. -/
private theorem expect_term {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) (r : ℕ)
    {l : ℕ} (hl : 2 * l ≤ d) :
    Gaussian.expect ((((-1) ^ l / (4 ^ l * l ! * invDenom (Fintype.card ι) r d l)) •
        (normSq ^ l * (lap ^ l) p)).map (algebraMap ℝ (MvPolynomial ι ℝ)) *
          pairing ^ (2 * r + d)) =
      ∑ j ∈ range (d / 2 - l + 1), ((-1) ^ l * ((l + j).choose l : ℝ) *
        (((2 * r + d)! : ℝ) / (2 ^ (r + (l + j)) * (r + (l + j))! * 2 ^ (l + j) * (l + j)!))) •
          (normSq ^ (r + (l + j)) * (lap ^ (l + j)) p) := by
  have hh := (isHomogeneous_lap_pow hp l).map (algebraMap ℝ (MvPolynomial ι ℝ))
  have hN : Even (2 * r + d + (d - 2 * l)) := ⟨r + d - l, by omega⟩
  have hD := (invDenom_pos (Fintype.card ι) r d (l := l) (by omega)).ne'
  rw [map_smul_real, smul_mul_assoc, Gaussian.expect_smul, map_mul, map_pow, map_normSq,
    mul_assoc (normSq ^ l), expect_normSq_pow_mul (hh.mul (isHomogeneous_pairing_pow _)),
    expect_mul_pairing_pow hh hN, prod_eq_two_pow_mul_invDenom _ _ hl, smul_smul, smul_sum,
    show (d - 2 * l) / 2 = d / 2 - l by omega]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, hobsonCoeff_eq r hl, coeff_eq hD,
    show (2 * r + d + 2 * j - (d - 2 * l)) / 2 = r + (l + j) by omega, ← map_lap_pow, diag_map,
    ← mul_apply_eq_comp (lap ^ j) (lap ^ l), ← pow_add, add_comm j l]

private theorem sum_range_sum_range_tsub {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ l ∈ range (m + 1), ∑ j ∈ range (m - l + 1), f l (l + j) =
      ∑ w ∈ range (m + 1), ∑ l ∈ range (w + 1), f l w := by
  have h : ∀ l ∈ range (m + 1),
      ∑ j ∈ range (m - l + 1), f l (l + j) = ∑ w ∈ Ico l (m + 1), f l w := by
    intro l hl
    rw [sum_Ico_eq_sum_range, show m + 1 - l = m - l + 1 by have := mem_range.mp hl; omega]
  rw [sum_congr rfl h]
  simp only [range_eq_Ico]
  exact sum_Ico_Ico_comm 0 (m + 1) f

private theorem sum_range_neg_one_pow_mul_choose (w : ℕ) :
    ∑ l ∈ range (w + 1), (-1 : ℝ) ^ l * (w.choose l : ℝ) = if w = 0 then 1 else 0 := by
  split_ifs with hw
  · simp [hw]
  · exact_mod_cast Int.alternating_sum_range_choose_of_ne hw

/-- `E_g[F(g) ⟨g, x⟩^{2r + d}] = (2r + d)!/(2^r r!) |x|^{2r} p(x)` for Reznick's inverse form `F`
of a form `p` of degree `d`. -/
theorem expect_invForm {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) (r : ℕ) :
    Gaussian.expect ((invForm p d r).map (algebraMap ℝ (MvPolynomial ι ℝ)) *
        pairing ^ (2 * r + d)) =
      (((2 * r + d)! : ℝ) / (2 ^ r * r !)) • (normSq ^ r * p) := by
  rw [invForm, map_sum, sum_mul, Gaussian.expect_sum]
  refine ((sum_congr rfl fun l hl ↦ expect_term hp r ?_).trans
    (sum_range_sum_range_tsub (d / 2) fun l w ↦ ((-1) ^ l * (w.choose l : ℝ) *
      (((2 * r + d)! : ℝ) / (2 ^ (r + w) * (r + w)! * 2 ^ w * w !))) •
        (normSq ^ (r + w) * (lap ^ w) p))).trans ?_
  · have := mem_range.mp hl
    omega
  · simp_rw [← sum_smul, ← sum_mul, sum_range_neg_one_pow_mul_choose]
    rw [sum_range_succ']
    simp

end Reznick

end SoS
