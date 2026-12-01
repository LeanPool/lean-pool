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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.PowerMean
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Maclaurin

/-!
# The inequality of arithmetic and geometric means

`{xᵢ ≥ 0} ⊢ ∏ᵢ xᵢ ≤ ((∑ᵢ xᵢ) / n)^n` for `n = |s|` variables `xᵢ = X i`, `i ∈ s`, in degree `n`,
with at most `n - 2` hypotheses in each term of the proof (none for `n ≤ 2`), and size `n (n - 1)`
(`SoS.Derives.amgm`): the case `E_n ≤ E_1^n` of Maclaurin's inequalities (`SoS.Derives.maclaurin`
with `r = 0`, `q = 1`, `p = n`), for the variables of `s` as a type.

**The tangent line inequality at nonnegative arguments** (`SoS.Derives.pow_tangent_of_nonneg`):
`{s ≥ 0, a ≥ 0} ⊢ s^{M+1} - (M+1) a^M s + M a^{M+1} ≥ 0` for `s = X 0`, `a = X 1`, in degree
`M + 1`, with at most one hypothesis in each term of the proof, none for odd `M`, and size
`2 M (M + 1)`:

  `s^{M+1} - (M+1) a^M s + M a^{M+1} = (s - a)² ∑_{j < M} (j + 1) aʲ s^{M-1-j}`.

For even `M`, each `aʲ s^{M-1-j}` is a square times `a` or `s`, since `j + (M-1-j)` is odd. For odd
`M` the polynomial is a sum of squares, nonnegative on all of `ℝ²` (`SoS.isSumSq_pow_tangent`).
The proofs below use it in any system that proves `s ≥ 0` and `a ≥ 0` linearly, with size `1`.

**The weighted power mean of nonnegative variables**: for weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and every
`p ≥ 1`, `{xᵢ ≥ 0} ⊢ (∑ᵢ wᵢ xᵢ)^p ≤ W^{p-1} ∑ᵢ wᵢ xᵢ^p`, in degree `p`, with at most one
hypothesis in each term of the proof, and size `2 p (p - 1) W^p` (`SoS.Derives.pow_mean_of_nonneg`).
For
even `p` no hypotheses are needed (`SoS.Derives.pow_mean`), and for `W = 0` it is `0`. For odd
`p = 2r + 1`, with `λᵢ = wᵢ / W` and `μ = ∑ᵢ λᵢ xᵢ`, the difference is
`W^p ∑ᵢ λᵢ (xᵢ^p - μ^p - p μ^{p-1} (xᵢ - μ))`, since `∑ᵢ λᵢ = 1`, and each tangent remainder, with
consecutive terms paired, is

  `a^p - b^p - p b^{p-1} (a - b) = ∑_{h < r} ((a - b) a^{r-1-h} bʰ)² ((2h + 1) a + (2h + 2) b)`,

squares times the hypotheses `xᵢ` and `μ = ∑ⱼ λⱼ xⱼ`, with `μ` expanded outside the squares.

**The power form** `{xᵢ ≥ 0} ⊢ n ∏ᵢ xᵢ ≤ ∑ᵢ xᵢ^n`, in degree `n`, with at most one hypothesis in
each term of the proof, and size `4 n (n - 1)` (`SoS.Derives.amgm_pow_of_nonneg`), and for even `n`
from no
hypotheses, in size `2 n (n - 1)` (`SoS.Derives.amgm_pow`). With `B_N(z) = ∑ᵢ zᵢ^N - N ∏ᵢ zᵢ`,
by recursion on `N`:

* even `N = 2m`, with the variables split into two halves `z_L`, `z_R` of `m`, with products `a`
  and `b`: `B_{2m}(z) = B_m(z_L²) + B_m(z_R²) + m (a - b)²`. At `zᵢ ↦ zᵢ²` the hypotheses
  `zᵢ² ≥ 0` of the proof of `B_m` are squares (`SoS.Derives.apply`), so this is a sum of squares;
* odd `N = M + 1`, `M ≥ 2` even, with `z_{-j}` the variables other than `zⱼ`:
  `B_N(z) = (1/M) ∑ⱼ zⱼ B_M(z_{-j}) + (1/(N M)) ∑_{i ≠ j} (M zᵢ^N + zⱼ^N - N zᵢ^M zⱼ)`, hypotheses
  times sums of squares plus tangent line inequalities with `M` even.

**The weighted power form** `{xᵢ ≥ 0} ⊢ N ∏ᵢ xᵢ^{aᵢ} ≤ ∑ᵢ aᵢ xᵢ^N`, for exponents `aᵢ ∈ ℕ` and
`N = ∑ᵢ aᵢ`, in degree `N`, with at most one hypothesis in each term of the proof, and size
`4 N (N - 1)`
(`SoS.Derives.amgm_pow_weighted_of_nonneg`), and for even `N` from no hypotheses, in size
`2 N (N - 1)` (`SoS.Derives.amgm_pow_weighted`): the power form in `N` variables, with `xᵢ`
repeated `aᵢ` times.

One hypothesis in each term of the proof is optimal for odd degree (odd `p`, odd `n ≥ 3`): a nonzero
form of
odd degree is not a sum of squares.

## References

* [A. Hurwitz, *Ueber den Vergleich des arithmetischen und des geometrischen Mittels*][Hur91]
* [V. Powers and B. Reznick, *A note on mediated simplices*][PR19]
* [P. E. Frenkel and P. Horváth, *Minkowski's inequality and sums of squares*][FH14]
* [R. Fujisawa, *Algebraic means*][Fuj18]
* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Derives

/-- `(s - a)² ∑_{j < M} (j + 1) aʲ s^{M-1-j} = s^{M+1} - (M + 1) a^M s + M a^{M+1}`. -/
private theorem tangent_eq (s a : MvPolynomial σ ℝ) (M : ℕ) :
    (s - a) ^ 2 * ∑ j ∈ range M, C ((j : ℝ) + 1) * (a ^ j * s ^ (M - 1 - j)) =
      s ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial σ ℝ) * a ^ M * s +
        (M : MvPolynomial σ ℝ) * a ^ (M + 1) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_add, pow_one, Nat.cast_one, pow_zero,
      one_mul, Nat.cast_zero, zero_mul, add_zero, sub_self]
  | succ M ih =>
    have h : ∑ j ∈ range M, C ((j : ℝ) + 1) * (a ^ j * s ^ (M + 1 - 1 - j)) =
        s * ∑ j ∈ range M, C ((j : ℝ) + 1) * (a ^ j * s ^ (M - 1 - j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [show M + 1 - 1 - j = M - 1 - j + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, mul_add, h, show M + 1 - 1 - M = 0 by omega, pow_zero, mul_one]
    have hc : C ((M : ℝ) + 1) = ((M : MvPolynomial σ ℝ) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hc]
    push_cast at ih ⊢
    linear_combination s * ih

private theorem sum_four_mul (M : ℕ) : ∑ j ∈ range M, ((j : ℝ) + 1) * 4 = 2 * M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The tangent line inequality at nonnegative arguments with at most two hypotheses in each
term of the proof, one for even `M`: each `(j + 1) (s - a)² aʲ s^{M-1-j}` is a square times
`a^{j % 2} s^{(M-1-j) % 2}` (`Derives.pow`). -/
private theorem pow_tangent_of_derives_nonneg_aux {A : System σ} {s a : MvPolynomial σ ℝ}
    (hs : Derives A 1 1 1 s) (ha : Derives A 1 1 1 a) (M : ℕ) :
    Derives A (M + 1) (min M (M % 2 + 1)) (2 * M * (M + 1))
      (s ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial σ ℝ) * a ^ M * s +
        (M : MvPolynomial σ ℝ) * a ^ (M + 1)) := by
  have hd : ((s - a) ^ 2).totalDegree ≤ 2 := (totalDegree_pow_le_of_le 2
    (totalDegree_sub_le_of_le hs.totalDegree_le ha.totalDegree_le)).trans (by simp)
  have hn : coeffNorm1 ((s - a) ^ 2) ≤ 4 := (coeffNorm1_pow_le_of_le
    (coeffNorm1_sub_le_of_le hs.coeffNorm1_le ha.coeffNorm1_le) 2).trans (by norm_num)
  have hterm : ∀ j ∈ range M, Derives A (M + 1) (min M (M % 2 + 1)) (((j : ℝ) + 1) * 4)
      (C ((j : ℝ) + 1) * ((s - a) ^ 2 * (a ^ j * s ^ (M - 1 - j)))) := fun j hj ↦ by
    rw [mem_range] at hj
    have h := ((ha.pow j).mul (hs.pow (M - 1 - j))).mul_left (IsSumSq.sq (s - a))
    refine ((h.mono (k' := M + 1) (by omega) (Z' := 4) ?_).mono_width (by omega)).C_mul
      (by positivity)
    rwa [one_pow, one_pow, mul_one, mul_one]
  have hsum := sum (range M) hterm
  rw [sum_four_mul] at hsum
  refine hsum.congr ?_
  rw [← tangent_eq, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The tangent line inequality at nonnegative arguments in any system that proves `s ≥ 0` and
`a ≥ 0`, each linearly in degree `1` and with size `1`. -/
private theorem pow_tangent_of_derives_nonneg {A : System σ} {s a : MvPolynomial σ ℝ}
    (hs : Derives A 1 1 1 s) (ha : Derives A 1 1 1 a) (M : ℕ) :
    Derives A (M + 1) (min M ((M + 1) % 2)) (2 * M * (M + 1))
      (s ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial σ ℝ) * a ^ M * s +
        (M : MvPolynomial σ ℝ) * a ^ (M + 1)) := by
  have h := pow_tangent_of_derives_nonneg_aux hs ha M
  rcases Nat.even_or_odd M with ⟨r, rfl⟩ | ⟨m, rfl⟩
  · exact h.mono_width (by omega)
  · refine of_isSumSq A ?_ h.totalDegree_le h.coeffNorm1_le
    convert isSumSq_pow_tangent s a (n := m + 1) (by omega) using 1
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
    push_cast
    ring

/-- **The tangent line inequality at nonnegative arguments**
`{s ≥ 0, a ≥ 0} ⊢ s^{M+1} - (M+1) a^M s + M a^{M+1} ≥ 0` (`y ↦ y^{M+1}` lies above its tangent at
`a`), with `s = X 0` and `a = X 1`: in degree `M + 1`, with at most `min M ((M + 1) % 2)`
hypotheses in each term of the proof (one for even `M ≥ 2`, none for odd `M`, where the polynomial
is a sum
of squares), and size `2 M (M + 1)`. Both counts are optimal: for even `M ≥ 2` the polynomial is a
nonzero form of odd degree.

Known; the case of [Hur91, (5) and (6)] with one variable equal to `s` and the others equal to `a`
(Hurwitz's proof is from nonnegative variables in every degree, and a sum of squares in even
degree). -/
theorem pow_tangent_of_nonneg (M : ℕ) :
    Derives (System.ineqs {X 0, X 1} : System (Fin 2)) (M + 1) (min M ((M + 1) % 2))
      (2 * M * (M + 1))
      (X 0 ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * X 1 ^ M * X 0 +
        (M : MvPolynomial (Fin 2) ℝ) * X 1 ^ (M + 1)) :=
  pow_tangent_of_derives_nonneg
    ((of_mem (by simp) (totalDegree_X _).le).mono_size (coeffNorm1_X _).le)
    ((of_mem (by simp) (totalDegree_X _).le).mono_size (coeffNorm1_X _).le) M

variable {ι : Type*}

/-- **The inequality of arithmetic and geometric means** `∏ᵢ xᵢ ≤ ((∑ᵢ xᵢ) / n)^n`, for `n = |s|`
variables `xᵢ = X i`, `i ∈ s`: from the hypotheses `xᵢ ≥ 0`, in degree `n`, with at most `n - 2`
hypotheses in each term of the proof (none for `n ≤ 2`), and size `n (n - 1)`.

Known; SoS proof from `xᵢ ≥ 0` in [FH14, Theorem 4] (the case `E_n ≤ E_1^n` of Maclaurin's
inequalities) and [Fuj18, §9]. -/
theorem amgm (s : Finset ι) :
    Derives (System.ineqs (X '' (s : Set ι))) s.card (s.card - 2) (s.card * (s.card - 1))
      ((C ((s.card : ℝ)⁻¹) * ∑ i ∈ s, X i) ^ s.card - ∏ i ∈ s, X i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using zero (System.ineqs (X '' ((∅ : Finset ι) : Set ι))) 0 0 (le_refl (0 : ℝ))
  -- Maclaurin's `E_n ≤ E_1^n` for the variables of the subtype `s`, where `e_n = ∏ᵢ xᵢ`.
  have he : esymm s ℝ (Fintype.card s) = ∏ i, X i := by
    rw [esymm, ← card_univ, powersetCard_self, sum_singleton]
  have h := (maclaurin (ι := s) (p := Fintype.card s) (q := 1) (r := 0) (Nat.zero_le 1)
    (by simpa using hs.card_pos)).subst (fun i ↦ (X (i : ι) : MvPolynomial ι ℝ)) (e := 1)
    (L := 1) (fun i ↦ (totalDegree_X _).le) le_rfl (fun i ↦ (coeffNorm1_X _).le)
  have hsub : System.ineqs (aeval (fun i : s ↦ (X (i : ι) : MvPolynomial ι ℝ)) ''
      Set.range (X : s → MvPolynomial s ℝ)) ⊆ System.ineqs (X '' (s : Set ι)) := by
    rw [System.ineqs_subset_iff, System.ineq_ineqs]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, i.property, by rw [aeval_X]⟩
  rw [he, System.map_ineqs, Fintype.card_coe] at h
  have hn : 1 ≤ s.card := hs.card_pos
  refine ((((of_subset hsub h).mono_degree (by omega)).mono_width (by omega)).mono_size
    (le_of_eq ?_)).congr ?_
  · push_cast [Nat.sub_zero, Nat.cast_sub hn]
    ring
  · simp only [map_sub, map_pow, map_mul, aeval_C, algebraMap_eq, map_sum, map_prod, aeval_X,
      esymm_one, esymm_zero, Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_right,
      Nat.sub_zero, pow_one, Nat.cast_one, inv_one, C_1, one_mul, one_pow, mul_one, sum_coe_sort,
      prod_coe_sort]

/-! ### The power mean of nonnegative variables -/

/-- The tangent remainder of `y ↦ y^{2r+1}` at `b`, with consecutive terms paired:
`a^{2r+1} - b^{2r+1} - (2r+1) b^{2r} (a - b) =
∑_{h < r} ((a - b) a^{r-1-h} bʰ)² ((2h+1) a + (2h+2) b)`. -/
private theorem pow_tangent_odd_eq {R : Type*} [CommRing R] (a b : R) (r : ℕ) :
    a ^ (2 * r + 1) - b ^ (2 * r + 1) - ((2 * r + 1 : ℕ) : R) * b ^ (2 * r) * (a - b) =
      ∑ h ∈ range r, ((a - b) * a ^ (r - 1 - h) * b ^ h) ^ 2 *
        (((2 * h + 1 : ℕ) : R) * a + ((2 * h + 2 : ℕ) : R) * b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : ∀ h ∈ range r, ((a - b) * a ^ (r + 1 - 1 - h) * b ^ h) ^ 2 *
        (((2 * h + 1 : ℕ) : R) * a + ((2 * h + 2 : ℕ) : R) * b) =
        a ^ 2 * (((a - b) * a ^ (r - 1 - h) * b ^ h) ^ 2 *
          (((2 * h + 1 : ℕ) : R) * a + ((2 * h + 2 : ℕ) : R) * b)) := fun h hh ↦ by
      rw [mem_range] at hh
      rw [show r + 1 - 1 - h = r - 1 - h + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, sum_congr rfl e, ← mul_sum, ← ih, show r + 1 - 1 - r = 0 by omega,
      pow_zero]
    push_cast
    ring

private theorem sum_four_mul_four_add_three (r : ℕ) :
    ∑ h ∈ range r, 4 * (4 * (h : ℝ) + 3) = 4 * r * (2 * r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The weighted power mean of nonnegative variables for an odd exponent `2r + 1`, in any system
that contains the hypotheses `xᵢ ≥ 0`. For `W = 0` the polynomial is `0`; otherwise, with
`λᵢ = wᵢ / W` and `μ = ∑ᵢ λᵢ xᵢ`, it is
`W^{2r+1} ∑ᵢ λᵢ (xᵢ^{2r+1} - μ^{2r+1} - (2r+1) μ^{2r} (xᵢ - μ))`, and each tangent remainder is
`∑_{h < r} Pᵢₕ² ((2h+1) xᵢ + (2h+2) μ)`, `Pᵢₕ = (xᵢ - μ) xᵢ^{r-1-h} μʰ`, with `‖Pᵢₕ‖₁ ≤ 2`. -/
private theorem pow_mean_odd_of_nonneg {A : System ι} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : ∀ i ∈ s, X i ∈ A.ineq) (r : ℕ) :
    Derives A (2 * r + 1) 1 (4 * r * (2 * r + 1) * (∑ i ∈ s, w i) ^ (2 * r + 1))
      (C ((∑ i ∈ s, w i) ^ (2 * r)) * ∑ i ∈ s, C (w i) * X i ^ (2 * r + 1) -
        (∑ i ∈ s, C (w i) * X i) ^ (2 * r + 1)) := by
  have hW : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hw
  rcases hW.eq_or_lt with hW0 | hWpos
  · -- All weights vanish.
    have hz : ∀ i ∈ s, C (w i) = (0 : MvPolynomial ι ℝ) := fun i hi ↦ by
      rw [(sum_eq_zero_iff_of_nonneg hw).1 hW0.symm i hi, C_0]
    have e₁ : ∑ i ∈ s, C (w i) * X i ^ (2 * r + 1) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
    have e₂ : ∑ i ∈ s, C (w i) * X i = 0 := sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
    refine (zero A _ _ (by rw [← hW0]; simp)).congr ?_
    rw [e₁, e₂]
    simp
  generalize hWdef : ∑ i ∈ s, w i = W at hW hWpos ⊢
  have hl : ∀ i ∈ s, 0 ≤ w i / W := fun i hi ↦ div_nonneg (hw i hi) hW
  have hl1 : ∑ i ∈ s, w i / W = 1 := by rw [← sum_div, hWdef, div_self hWpos.ne']
  have hwl : ∀ i, (C (w i) : MvPolynomial ι ℝ) = C W * C (w i / W) := fun i ↦ by
    rw [← C_mul, mul_div_cancel₀ _ hWpos.ne']
  have hX : ∀ i ∈ s, Derives A 1 1 1 (X i) := fun i hi ↦
    (of_mem (k := 1) (q := 1) (hA i hi) (totalDegree_X i).le).mono_size (coeffNorm1_X i).le
  -- The mean `μ = ∑ᵢ λᵢ xᵢ ≥ 0`, of size `1`.
  have hμ : Derives A 1 1 1 (∑ i ∈ s, C (w i / W) * X i) :=
    (sum s fun i hi ↦ (hX i hi).C_mul (hl i hi)).mono_size (le_of_eq (by simp only [mul_one, hl1]))
  generalize hμdef : (∑ i ∈ s, C (w i / W) * X i : MvPolynomial ι ℝ) = μ at hμ
  have hμd := hμ.totalDegree_le
  have hμn := hμ.coeffNorm1_le
  -- The terms `W^{2r+1} λᵢ Pᵢₕ² ((2h+1) xᵢ + (2h+2) μ)`.
  have hterm : ∀ i ∈ s, ∀ h ∈ range r, Derives A (2 * r + 1) 1
      (W ^ (2 * r + 1) * (w i / W) * (4 * (4 * h + 3)))
      (C (W ^ (2 * r + 1) * (w i / W)) * (((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) ^ 2 *
        (((2 * h + 1 : ℕ) : MvPolynomial ι ℝ) * X i +
          ((2 * h + 2 : ℕ) : MvPolynomial ι ℝ) * μ))) := by
    intro i hi h hh
    rw [mem_range] at hh
    have hL := (((hX i hi).C_mul (Nat.cast_nonneg (2 * h + 1))).add
      (hμ.C_mul (Nat.cast_nonneg (2 * h + 2)))).mono_size
      (le_of_eq (show ((2 * h + 1 : ℕ) : ℝ) * 1 + ((2 * h + 2 : ℕ) : ℝ) * 1 = 4 * h + 3 by
        push_cast; ring))
    rw [map_natCast, map_natCast] at hL
    have hPn : coeffNorm1 ((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) ≤ 2 :=
      (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_sub_le_of_le
        (coeffNorm1_X i).le hμn) (coeffNorm1_X_pow i _).le) (coeffNorm1_pow_le_of_le hμn h)).trans
        (by norm_num)
    have hPd : ((X i - μ) * X i ^ (r - 1 - h) * μ ^ h).totalDegree ≤ r :=
      (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_sub_le_of_le
        (totalDegree_X i).le hμd) (totalDegree_X_pow i _).le)
        (totalDegree_pow_le_of_le h hμd)).trans (by omega)
    refine ((hL.mul_left (IsSumSq.sq _)).mono (k' := 2 * r + 1) ?_ ?_).C_mul
      (mul_nonneg (pow_nonneg hW _) (hl i hi))
    · have := totalDegree_pow ((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) 2
      omega
    · exact mul_le_mul_of_nonneg_right ((coeffNorm1_pow_le_of_le hPn 2).trans (by norm_num))
        (by positivity)
  refine ((sum s fun i hi ↦ sum (range r) (hterm i hi)).mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_congr rfl fun i _ ↦ by rw [← mul_sum, sum_four_mul_four_add_three], ← sum_mul,
      ← mul_sum, hl1]
    ring
  · -- `∑_h Pᵢₕ² Lᵢₕ = xᵢ^{2r+1} - μ^{2r+1} - (2r+1) μ^{2r} (xᵢ - μ)`, then sum with `∑ᵢ λᵢ = 1`.
    have key : ∀ i ∈ s, ∑ h ∈ range r, C (W ^ (2 * r + 1) * (w i / W)) *
        (((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) ^ 2 * (((2 * h + 1 : ℕ) : MvPolynomial ι ℝ) *
          X i + ((2 * h + 2 : ℕ) : MvPolynomial ι ℝ) * μ)) =
        C (W ^ (2 * r + 1)) * (C (w i / W) * X i ^ (2 * r + 1)) -
          C (W ^ (2 * r + 1)) * μ ^ (2 * r + 1) * C (w i / W) -
          C (W ^ (2 * r + 1)) * ((2 * r + 1 : ℕ) : MvPolynomial ι ℝ) * μ ^ (2 * r) *
            (C (w i / W) * X i) +
          C (W ^ (2 * r + 1)) * ((2 * r + 1 : ℕ) : MvPolynomial ι ℝ) * μ ^ (2 * r) * μ *
            C (w i / W) := fun i _ ↦ by
      rw [← mul_sum, ← pow_tangent_odd_eq (X i) μ r, C_mul]
      ring
    rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ← mul_sum, hμdef, ← map_sum, hl1, C_1]
    have e₁ : ∑ i ∈ s, C (w i) * X i ^ (2 * r + 1) =
        C W * ∑ i ∈ s, C (w i / W) * X i ^ (2 * r + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [hwl, mul_assoc]
    have e₂ : ∑ i ∈ s, C (w i) * X i = C W * μ := by
      rw [← hμdef, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [hwl, mul_assoc]
    rw [e₁, e₂]
    simp only [map_pow]
    ring

/-- **The weighted power mean of nonnegative variables** `(∑ᵢ wᵢ xᵢ)^p ≤ W^{p-1} ∑ᵢ wᵢ xᵢ^p`,
for variables `xᵢ = X i`, `i ∈ s`, weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and every `p ≥ 1`: from the
hypotheses `xᵢ ≥ 0`, in degree `p`, with at most one hypothesis in each term of the proof, and size
`2 p (p - 1) W^p`. For even `p` no hypotheses are needed (`SoS.Derives.pow_mean`).

Extends the power mean inequality of [FH14, Theorem 4] (equal weights, with up to `n` hypotheses in
each term of the proof): weights `wᵢ ≥ 0`, with at most one hypothesis in each term of the proof. -/
theorem pow_mean_of_nonneg (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {p : ℕ}
    (hp : 1 ≤ p) :
    Derives (System.ineqs (X '' (s : Set ι))) p 1 (2 * p * (p - 1) * (∑ i ∈ s, w i) ^ p)
      (C ((∑ i ∈ s, w i) ^ (p - 1)) * ∑ i ∈ s, C (w i) * X i ^ p -
        (∑ i ∈ s, C (w i) * X i) ^ p) := by
  have hW := pow_nonneg (sum_nonneg hw) p
  rcases Nat.even_or_odd' p with ⟨t, rfl | rfl⟩
  · have h := of_subset (B := (System.ineqs (X '' (s : Set ι)))) (by simp [System.subset_def])
      (pow_mean s hw (t := t) (by omega))
    refine (h.mono_width (by omega)).mono_size ?_
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) hW
  · have h := pow_mean_odd_of_nonneg (A := System.ineqs (X '' (s : Set ι))) s hw
      (fun _ hi ↦ Set.mem_image_of_mem X hi) t
    refine (h.mono_size (le_of_eq ?_)).congr (by rw [Nat.add_sub_cancel])
    push_cast
    ring

/-! ### AM–GM for powers -/

/-- **The odd recursion**, multiplied out: for `|s| = N = M + 1`,
`M N (∑ᵢ xᵢ^N - N ∏ᵢ xᵢ) = N ∑ⱼ xⱼ (∑_{i ≠ j} xᵢ^M - M ∏_{i ≠ j} xᵢ) + ∑_{i ≠ j} Y(xᵢ, xⱼ)`, with
`Y(a, b) = b^N - N a^M b + M a^N`. -/
private theorem amgm_odd_eq {R : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (x : ι → R)
    {M : ℕ} (hs : s.card = M + 1) :
    (M : R) * ((M + 1 : ℕ) : R) * (∑ i ∈ s, x i ^ (M + 1) - ((M + 1 : ℕ) : R) * ∏ i ∈ s, x i) =
      ((M + 1 : ℕ) : R) * ∑ j ∈ s, x j *
          (∑ i ∈ s.erase j, x i ^ M - (M : R) * ∏ i ∈ s.erase j, x i) +
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (x j ^ (M + 1) - ((M + 1 : ℕ) : R) * x i ^ M * x j + (M : R) * x i ^ (M + 1)) := by
  have h₁ : ∀ j ∈ s, x j * (∑ i ∈ s.erase j, x i ^ M - (M : R) * ∏ i ∈ s.erase j, x i) =
      x j * ∑ i ∈ s, x i ^ M - x j ^ (M + 1) - (M : R) * ∏ i ∈ s, x i := fun j hj ↦ by
    rw [sum_erase_eq_sub hj, ← mul_prod_erase s x hj]
    ring
  have h₂ : ∀ i ∈ s, ∑ j ∈ s.erase i,
      (x j ^ (M + 1) - ((M + 1 : ℕ) : R) * x i ^ M * x j + (M : R) * x i ^ (M + 1)) =
      ∑ j ∈ s, x j ^ (M + 1) - x i ^ (M + 1) - ((M + 1 : ℕ) : R) * x i ^ M * ∑ j ∈ s, x j +
        ((M + 1 : ℕ) : R) * x i ^ (M + 1) + (M : R) * M * x i ^ (M + 1) := fun i hi ↦ by
    rw [sum_add_distrib, sum_sub_distrib, sum_erase_eq_sub hi, ← mul_sum, sum_erase_eq_sub hi,
      sum_const, card_erase_of_mem hi, hs, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_congr rfl h₁, sum_congr rfl h₂]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, hs,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The even step** of the power form of AM–GM: for `|s| = 2m`, with `s` split into two halves
of `m` with products `a` and `b`, `B_{2m}` is `B_m` at `xᵢ ↦ xᵢ²` on each half plus `m (a - b)²`,
for `B_n = ∑ᵢ xᵢ^n - n ∏ᵢ xᵢ`. At the squares, a proof of `B_m` from the hypotheses `xᵢ ≥ 0` is a
sum of squares, since the hypotheses become `xᵢ² ≥ 0`. -/
private theorem amgm_even_step {m : ℕ}
    (h : ∀ t : Finset ι, t.card = m → Derives (System.ineqs (X '' (t : Set ι))) m 1
      (4 * m * (m - 1)) (∑ i ∈ t, X i ^ m - C (m : ℝ) * ∏ i ∈ t, X i))
    (s : Finset ι) (hs : s.card = 2 * m) :
    Derives (∅ : System ι) (2 * m) 0 (4 * m * (2 * m - 1))
      (∑ i ∈ s, X i ^ (2 * m) - C ((2 * m : ℕ) : ℝ) * ∏ i ∈ s, X i) := by
  classical
  -- `B_m` for the squares of one half.
  have half : ∀ u : Finset ι, u.card = m → Derives (∅ : System ι) (2 * m) 0
      (4 * m * (m - 1)) (∑ i ∈ u, X i ^ (2 * m) - C (m : ℝ) * (∏ i ∈ u, X i) ^ 2) :=
    fun u hu ↦ by
    have h' := (h u hu).apply (A := (∅ : System ι)) (fun i ↦ X i ^ 2) (e := 2) (L := 1)
      (c := 1) (d := 0) (q' := 0) (fun i ↦ by rw [totalDegree_X_pow]) le_rfl
      (fun i ↦ (coeffNorm1_X_pow i 2).le) le_rfl
      (fun b hb ↦ by
        obtain ⟨i, -, rfl⟩ := hb
        rw [aeval_X, add_zero, one_mul]
        exact of_isSumSq ∅ (IsSumSq.sq (X i)) le_rfl le_rfl)
      (fun b hb ↦ by simp at hb)
    refine (h'.mono (by omega) (le_of_eq (by simp))).congr ?_
    simp only [map_sub, map_sum, map_mul, map_pow, map_prod, aeval_X, aeval_C, algebraMap_eq]
    rw [prod_pow]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (n := m) (by omega)
  have hu : (s \ t).card = m := by rw [card_sdiff_of_subset hts]; omega
  have hdeg : ∀ u : Finset ι, u.card = m → (∏ i ∈ u, (X i : MvPolynomial ι ℝ)).totalDegree ≤ m :=
    fun u hu ↦ ((totalDegree_prod_X u id).trans hu).le
  have hab : Derives (∅ : System ι) (2 * m) 0 (m * 4) (C (m : ℝ) *
      (∏ i ∈ t, (X i : MvPolynomial ι ℝ) - ∏ i ∈ s \ t, X i) ^ 2) := by
    refine (of_isSumSq (Z := 4) ∅ (IsSumSq.sq _) ?_ ?_).C_mul (Nat.cast_nonneg m)
    · exact (totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le (hdeg t htc) (hdeg _ hu))).trans
        (by omega)
    · exact (coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le (coeffNorm1_prod_X t id).le
        (coeffNorm1_prod_X (s \ t) id).le) 2).trans (by norm_num)
  refine (((half t htc).add (half _ hu)).add hab |>.mono_size (le_of_eq ?_)).congr ?_
  · ring
  · rw [← sum_sdiff hts, ← prod_sdiff hts, Nat.cast_mul, Nat.cast_ofNat,
      show (C (2 * (m : ℝ)) : MvPolynomial ι ℝ) = C (m : ℝ) + C (m : ℝ) by rw [two_mul, map_add]]
    ring

/-- **The odd step** of the power form of AM–GM: for `|s| = N = 2m + 1`, `M = 2m ≥ 2`,
`B_N = (1/M) ∑ⱼ xⱼ B_M(x without xⱼ) + (1/(N M)) ∑_{i ≠ j} Y(xᵢ, xⱼ)`, with the tangent line
inequality `Y(a, b) = b^N - N a^M b + M a^N ≥ 0` (as in `SoS.Derives.pow_tangent_of_nonneg`), at
most one hypothesis in each term of the proof since `M` is even. -/
private theorem amgm_odd_step {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ t : Finset ι, t.card = 2 * m → Derives (∅ : System ι) (2 * m) 0
      (4 * m * (2 * m - 1)) (∑ i ∈ t, X i ^ (2 * m) - C ((2 * m : ℕ) : ℝ) * ∏ i ∈ t, X i))
    (s : Finset ι) (hs : s.card = 2 * m + 1) :
    Derives (System.ineqs (X '' (s : Set ι))) (2 * m + 1) 1 (2 * (2 * m + 1) * (4 * m - 1))
      (∑ i ∈ s, X i ^ (2 * m + 1) - C ((2 * m + 1 : ℕ) : ℝ) * ∏ i ∈ s, X i) := by
  classical
  have hX : ∀ i ∈ s, Derives (System.ineqs (X '' (s : Set ι))) 1 1 1 (X i) := fun i hi ↦
    (of_mem (k := 1) (q := 1) (Set.mem_image_of_mem X hi)
      (totalDegree_X i).le).mono_size (coeffNorm1_X i).le
  have h₁ : ∀ j ∈ s, Derives (System.ineqs (X '' (s : Set ι))) (2 * m + 1) 1 (4 * m * (2 * m - 1))
      (X j * (∑ i ∈ s.erase j, X i ^ (2 * m) -
        ((2 * m : ℕ) : MvPolynomial ι ℝ) * ∏ i ∈ s.erase j, X i)) := fun j hj ↦ by
    have hB := of_subset (B := (System.ineqs (X '' (s : Set ι)))) (by simp [System.subset_def])
      (h (s.erase j) (by rw [card_erase_of_mem hj, hs]; omega))
    rw [map_natCast] at hB
    exact ((hX j hj).mul hB).mono (by omega) (by rw [one_mul])
  have h₂ : ∀ i ∈ s, ∀ j ∈ s.erase i, Derives (System.ineqs (X '' (s : Set ι))) (2 * m + 1) 1
      (2 * (2 * m : ℕ) * ((2 * m : ℕ) + 1)) (X j ^ (2 * m + 1) -
        ((2 * m + 1 : ℕ) : MvPolynomial ι ℝ) * X i ^ (2 * m) * X j +
          ((2 * m : ℕ) : MvPolynomial ι ℝ) * X i ^ (2 * m + 1)) := fun i hi j hj ↦
    (pow_tangent_of_derives_nonneg (hX j (mem_of_mem_erase hj)) (hX i hi) (2 * m)).mono_width
      (by omega)
  have hM : (0 : ℝ) < 2 * m := by positivity
  refine ((((sum s h₁).C_mul (c := ((2 * m + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)).add
    (sum s fun i hi ↦ sum (s.erase i) (h₂ i hi))).C_mul (c := 1 / ((2 * m : ℕ) * (2 * m + 1 : ℕ)))
      (by positivity) |>.mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_const, sum_congr rfl fun i hi ↦ by rw [sum_const, card_erase_of_mem hi], sum_const,
      hs]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · have hc : (C (1 / ((2 * m : ℕ) * (2 * m + 1 : ℕ) : ℝ)) : MvPolynomial ι ℝ) *
        (((2 * m : ℕ) : MvPolynomial ι ℝ) * ((2 * m + 1 : ℕ) : MvPolynomial ι ℝ)) = 1 := by
      rw [← map_natCast C, ← map_natCast C, ← C_mul, ← C_mul, one_div_mul_cancel (by positivity),
        C_1]
    rw [map_natCast, ← amgm_odd_eq s X hs, ← mul_assoc, hc, one_mul]

/-- The power form of AM–GM by recursion on the number `n` of variables: the even step from `n/2`,
the odd step from the even step at `n - 1`, from `(n - 1)/2`. -/
private theorem amgm_pow_of_card (n : ℕ) : ∀ s : Finset ι, s.card = n →
    Derives (System.ineqs (X '' (s : Set ι))) n 1 (4 * n * (n - 1))
      (∑ i ∈ s, X i ^ n - C (n : ℝ) * ∏ i ∈ s, X i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [card_eq_zero.1 hs]
      exact (zero _ _ _ (by norm_num)).congr (by simp)
    have h := amgm_even_step (fun t ht ↦ ih m (by omega) t ht) s hs
    refine ((of_subset (by simp [System.subset_def]) h).mono_width (by omega)).mono_size ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨a, rfl⟩ := card_eq_one.1 hs
      exact (zero _ _ _ (by norm_num)).congr (by simp)
    have h := amgm_odd_step hm
      (fun t ht ↦ amgm_even_step (fun u hu ↦ ih m (by omega) u hu) t ht) s hs
    refine h.mono_size ?_
    push_cast
    linarith

/-- **The inequality of arithmetic and geometric means for powers** `n ∏ᵢ xᵢ ≤ ∑ᵢ xᵢ^n`, for
`n = |s|` variables `xᵢ = X i`, `i ∈ s`: from the hypotheses `xᵢ ≥ 0`, in degree `n`, with at most
one hypothesis in each term of the proof, and size `4 n (n - 1)`. For even `n` no hypotheses are
needed
(`SoS.Derives.amgm_pow`).

Known; SoS proofs from `xᵢ ≥ 0` in [Hur91, (5) and (6)] and [KS17a, Lemma A.1], for `aᵢ = 1` and so,
by repeating variables, for every `a`; here with at most one hypothesis in each term of the proof.
-/
theorem amgm_pow_of_nonneg (s : Finset ι) :
    Derives (System.ineqs (X '' (s : Set ι))) s.card 1 (4 * s.card * (s.card - 1))
      (∑ i ∈ s, X i ^ s.card - C (s.card : ℝ) * ∏ i ∈ s, X i) :=
  amgm_pow_of_card s.card s rfl

/-- **The inequality of arithmetic and geometric means for powers** `n ∏ᵢ xᵢ ≤ ∑ᵢ xᵢ^n`, for an
even number `n = |s|` of variables `xᵢ = X i`, `i ∈ s`: from no hypotheses, in degree `n` and size
`2 n (n - 1)`.

Known; for an even total degree, without hypotheses, SoS proof in [Hur91, p. 268] (see [PR19, §2]),
for `aᵢ = 1` and so for every `a`. -/
theorem amgm_pow (s : Finset ι) (hs : Even s.card) :
    Derives (∅ : System ι) s.card 0 (2 * s.card * (s.card - 1))
      (∑ i ∈ s, X i ^ s.card - C (s.card : ℝ) * ∏ i ∈ s, X i) := by
  obtain ⟨m, hm⟩ := hs
  have h := amgm_even_step (fun t ht ↦ by rw [← ht]; exact amgm_pow_of_nonneg t) s
    (by omega : s.card = 2 * m)
  rw [show s.card = 2 * m by omega]
  refine h.mono_size (le_of_eq ?_)
  push_cast
  ring

/-- Repeating each variable `xᵢ` `aᵢ` times turns the power form of AM–GM in `N = ∑ᵢ aᵢ`
variables into the weighted one. -/
private theorem aeval_amgm_pow_sigma (s : Finset ι) (a : ι → ℕ) {N : ℕ} (hN : ∑ i ∈ s, a i = N) :
    (s.sigma fun i ↦ range (a i)).card = N ∧
      aeval (fun p : (_ : ι) × ℕ ↦ (X p.1 : MvPolynomial ι ℝ))
        (∑ p ∈ s.sigma fun i ↦ range (a i), X p ^ N -
          C (N : ℝ) * ∏ p ∈ s.sigma fun i ↦ range (a i), X p) =
        ∑ i ∈ s, C (a i : ℝ) * X i ^ N - C (N : ℝ) * ∏ i ∈ s, X i ^ a i := by
  refine ⟨by rw [card_sigma]; simpa using hN, ?_⟩
  simp only [map_sub, map_sum, map_mul, map_prod, map_pow, aeval_X, sum_sigma, prod_sigma,
    sum_const, prod_const, card_range, nsmul_eq_mul, map_natCast]

/-- **The weighted inequality of arithmetic and geometric means for powers**
`N ∏ᵢ xᵢ^{aᵢ} ≤ ∑ᵢ aᵢ xᵢ^N`, for exponents `aᵢ ∈ ℕ` with `N = ∑ᵢ aᵢ` and variables `xᵢ = X i`,
`i ∈ s`: from the hypotheses `xᵢ ≥ 0`, in degree `N`, with at most one hypothesis in each term of
the proof,
and size `4 N (N - 1)`. For even `N` no hypotheses are needed (`SoS.Derives.amgm_pow_weighted`).
At `aᵢ = 1` it is `SoS.Derives.amgm_pow_of_nonneg`.

Known; SoS proofs from `xᵢ ≥ 0` in [Hur91, (5) and (6)] and [KS17a, Lemma A.1], for `aᵢ = 1` and so,
by repeating variables, for every `a`; here with at most one hypothesis in each term of the proof.
-/
theorem amgm_pow_weighted_of_nonneg (s : Finset ι) (a : ι → ℕ) {N : ℕ}
    (hN : ∑ i ∈ s, a i = N) :
    Derives (System.ineqs (X '' (s : Set ι))) N 1 (4 * N * (N - 1))
      (∑ i ∈ s, C (a i : ℝ) * X i ^ N - C (N : ℝ) * ∏ i ∈ s, X i ^ a i) := by
  obtain ⟨hcard, e⟩ := aeval_amgm_pow_sigma s a hN
  have h := amgm_pow_of_nonneg (s.sigma fun i ↦ range (a i))
  rw [hcard] at h
  have h' := h.apply (A := System.ineqs (X '' (s : Set ι))) (fun p ↦ X p.1) (e := 1) (L := 1)
    (c := 1) (d := 0) (q' := 1) (fun p ↦ (totalDegree_X _).le) le_rfl
    (fun p ↦ (coeffNorm1_X _).le) le_rfl
    (fun b hb ↦ by
      obtain ⟨p, hp, rfl⟩ := hb
      rw [aeval_X, one_mul, add_zero]
      exact of_mem (Set.mem_image_of_mem X (mem_sigma.1 hp).1) le_rfl)
    (fun b hb ↦ by simp at hb)
  rw [e] at h'
  simpa using h'

/-- **The weighted inequality of arithmetic and geometric means for powers**
`N ∏ᵢ xᵢ^{aᵢ} ≤ ∑ᵢ aᵢ xᵢ^N`, for exponents `aᵢ ∈ ℕ` with an even sum `N = ∑ᵢ aᵢ` and variables
`xᵢ = X i`, `i ∈ s`: from no hypotheses, in degree `N` and size `2 N (N - 1)`. At `aᵢ = 1` it is
`SoS.Derives.amgm_pow`.

Known; for an even total degree, without hypotheses, SoS proof in [Hur91, p. 268] (see [PR19, §2]),
for `aᵢ = 1` and so for every `a`. -/
theorem amgm_pow_weighted (s : Finset ι) (a : ι → ℕ) {N : ℕ} (hN : ∑ i ∈ s, a i = N)
    (hNe : Even N) :
    Derives (∅ : System ι) N 0 (2 * N * (N - 1))
      (∑ i ∈ s, C (a i : ℝ) * X i ^ N - C (N : ℝ) * ∏ i ∈ s, X i ^ a i) := by
  obtain ⟨hcard, e⟩ := aeval_amgm_pow_sigma s a hN
  have h := amgm_pow (s.sigma fun i ↦ range (a i)) (hcard ▸ hNe)
  rw [hcard] at h
  have h' := h.apply (A := (∅ : System ι)) (fun p ↦ X p.1) (e := 1) (L := 1)
    (c := 1) (d := 0) (q' := 1) (fun p ↦ (totalDegree_X _).le) le_rfl
    (fun p ↦ (coeffNorm1_X _).le) le_rfl (fun b hb ↦ by simp at hb) (fun b hb ↦ by simp at hb)
  rw [e] at h'
  simpa using h'

end Derives

end SoS
