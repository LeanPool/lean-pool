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
public import LeanPool.SumOfSquares.Toolkit.Distributions.Positive
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite

/-!
# Moment comparison for products

Let `X` and `Y` have independent coordinates `Xᵢ`, `Yᵢ` (`i ∈ ι`) with moments `E[Xᵢ^k] = m i k`
and `E[Yᵢ^k] = m' i k` (`SoS.indepExpect`), normalized (`m i 0 = m' i 0 = 1`), positive on squares
up to degree `t` (`SoS.IsPosMoment`), with vanishing odd moments up to `2t` and
`E[Xᵢ^{2k}] ≤ E[Yᵢ^{2k}]` for `k ≤ t`. For a multilinear polynomial `F` with coefficients in
`ℝ[a]`:

* **Moment comparison** (`SoS.isSumSq_indepExpect_sub_of_moment_le`):
  `E[F(Y)^{2t}] - E[F(X)^{2t}]` is a sum of squares in `a`. For
  `f(x) = ∑_S f̂_S ∏_{i ∈ S} xᵢ` with indeterminates `f̂_S` (`SoS.Derives.moment_le_of_moment_le`):
  `E[f(X)^{2t}] ≤ E[f(Y)^{2t}]` from no hypotheses (`q = 0`), in degree `2t` and size
  `2 · 4^{tn} ∏ᵢ ∑_{k ≤ t} m' i (2k)`, `n = |ι|`.
* **Moment comparison with the Gaussian** (`SoS.isSumSq_indepExpect_sub_of_moment_le_gaussian`):
  if `E[Xᵢ^{2k}] ≤ (2k - 1)!! sᵢ^{2k}`, then `E[F(s g)^{2t}] - E[F(X)^{2t}]` is a sum of squares in
  `a`, for a standard Gaussian vector `g`.
* **Positivity of products** (`SoS.isSumSq_indepExpect_sq`): `E[W(X)²]` is a sum of squares in `a`
  for `W` of degree at most `t` in each variable. Hence `E[p(X)²] ≥ 0` for real `p` of degree at
  most `t` (`SoS.momentExpect_prod_sq_nonneg`), and `E[G(X)]` is a sum of squares in `a` for a sum
  of squares `G` of degree at most `2t` in `x` (`SoS.isSumSq_indepExpect_of_isSumSq`). The Gaussian
  moments are positive (`SoS.Gaussian.isPosMoment_moment1`), as are the moments of uniform signs
  (`SoS.isPosMoment_sign`) and the moments `s^k m k` of `s X` (`SoS.IsPosMoment.pow_mul`).
* **Positive moment sequences**: the `2 × 2` minors `m(j + k)² ≤ m(2j) m(2k)`
  (`SoS.IsPosMoment.sq_le_mul`); if `m 0 = 1` and `m(2t) ≤ L^{2t}`, then `m(2k) ≤ L^{2k}` for
  `k ≤ t` (`SoS.IsPosMoment.le_pow_of_le`) and `|m r| ≤ |L|^r` for `r ≤ 2t`
  (`SoS.IsPosMoment.abs_le_pow`); and `|m r| ≤ ∑_{k ≤ t} m(2k)` for `r ≤ 2t`
  (`SoS.IsPosMoment.abs_le_sum`).
* **Independence** (`SoS.indepExpect_X_pow_mul`): `E[X_eʲ W] = E[X_eʲ] E[W]` for `W` not
  involving `x_e`. Hence, for moments that differ only at `e`, the expectations of `(A + x_e B)ⁿ`
  differ by `∑ⱼ C(n, j) δⱼ E[Bʲ Aⁿ⁻ʲ]` for `A`, `B` not involving `x_e`, with `δⱼ` the difference
  of the `j`-th moments of `X_e` (`SoS.indepExpect_sub_eq_sum`). The Gaussian expectation is the
  expectation over independent coordinates with the Gaussian moments
  (`SoS.Gaussian.expect_eq_indepExpect`).
* **Sizes** (`SoS.indepExpect_fourier_pow_le`): for `f(x) = ∑_{S ∈ L} f̂_S ∏_{i ∈ S} xᵢ` with
  indeterminates `f̂_S`, `E[f(X)^N]` has degree at most `N` and `‖E[f(X)^N]‖₁ ≤ |L|^N ∏ᵢ bᵢ` when
  `|E[Xᵢ^k]| ≤ bᵢ` for `k ≤ N`.

**Proof sketch.** The coordinates are replaced one at a time, by induction on the set `D` of
replaced coordinates. Adding `e ∉ D`, `F = A + x_e B` for multilinear `A`, `B` not involving
`x_e` (`MvPolynomial.mem_support_sub_X_mul_pderiv`); as `E[x_e^j W] = E[X_e^j] E[W]` for `W` not
involving `x_e` and the odd moments vanish,
the expectations of `F^{2t}` differ by
`∑_{k ≤ t} C(2t, 2k) (m' e (2k) - m e (2k)) E[(B^k A^{t-k})²]`.
Each `E[W²]` is a sum of squares (`SoS.isSumSq_kernel`): on exponents at most `t` in each
variable, the kernel `E[x^β x^γ] = ∏ᵢ m i (βᵢ + γᵢ)` is positive semidefinite, as the product over
`i` of Gram factorizations `m i (j + k) = ∑ᵣ Bᵢ r j Bᵢ r k` of the Hankel matrices is a Gram
factorization. For the size, `E[f(X)^{2t}]` has `4^{tn}` terms
`E[x^β] ∏_l f̂_{S_l}`, and `|E[x^β]| ≤ ∏ᵢ ∑_{k ≤ t} m' i (2k)`.

## References

* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

variable {ι σ : Type*} [Fintype ι]

/-- A moment sequence `m` is **positive up to degree `t`**: `E[p(X)²] ≥ 0` for real polynomials `p`
of degree at most `t`, that is, the Hankel matrix `(m (j + k))_{j, k ≤ t}` is positive
semidefinite. -/
def IsPosMoment (m : ℕ → ℝ) (t : ℕ) : Prop :=
  ∀ c : ℕ → ℝ, 0 ≤ ∑ j ∈ range (t + 1), ∑ k ∈ range (t + 1), c j * c k * m (j + k)

/-- A moment sequence positive up to degree `t` has `m (2j) ≥ 0` for `j ≤ t`. -/
theorem IsPosMoment.two_mul_nonneg {m : ℕ → ℝ} {t : ℕ} (h : IsPosMoment m t) {j : ℕ}
    (hj : j ≤ t) : 0 ≤ m (2 * j) := by
  simpa [mem_range, Nat.lt_succ_of_le hj, two_mul] using h fun a ↦ if a = j then 1 else 0

section IsPosMoment

variable {m : ℕ → ℝ} {t : ℕ}

/-- The quadratic form of a positive Hankel matrix at `x e_j + y e_k`. -/
private theorem quad_nonneg (h : IsPosMoment m t) {j k : ℕ} (hj : j ≤ t) (hk : k ≤ t) (x y : ℝ) :
    0 ≤ m (2 * j) * (x * x) + 2 * m (j + k) * x * y + m (2 * k) * (y * y) := by
  have hc := h fun a ↦ (if a = j then x else 0) + if a = k then y else 0
  have hj' : j ∈ range (t + 1) := mem_range.2 (Nat.lt_succ_of_le hj)
  have hk' : k ∈ range (t + 1) := mem_range.2 (Nat.lt_succ_of_le hk)
  simp only [add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero, sum_add_distrib,
    sum_ite_eq', hj', hk', ite_true] at hc
  rw [add_comm k j, ← two_mul, ← two_mul] at hc
  linarith

/-- The `2 × 2` minors of a positive Hankel matrix: `m(j + k)² ≤ m(2j) m(2k)` for `j, k ≤ t`. -/
theorem IsPosMoment.sq_le_mul (h : IsPosMoment m t) {j k : ℕ} (hj : j ≤ t) (hk : k ≤ t) :
    m (j + k) ^ 2 ≤ m (2 * j) * m (2 * k) := by
  have hd := discrim_le_zero (a := m (2 * j)) (b := 2 * m (j + k)) (c := m (2 * k)) fun x ↦ by
    have := quad_nonneg h hj hk x 1
    linarith
  rw [discrim] at hd
  linarith

/-- Log-convexity of the even moments: `m(2k)^{k+1} ≤ m(2k + 2)^k` for `k + 1 ≤ t`. -/
private theorem pow_succ_le_pow (h : IsPosMoment m t) (h0 : m 0 = 1) :
    ∀ k, k + 1 ≤ t → m (2 * k) ^ (k + 1) ≤ m (2 * (k + 1)) ^ k
  | 0, _ => by simp [h0]
  | k + 1, hk => by
    have ih := pow_succ_le_pow h h0 k (by omega)
    have hmin := h.sq_le_mul (j := k) (k := k + 2) (by omega) (by omega)
    rw [show k + (k + 2) = 2 * (k + 1) by ring] at hmin
    have ha := h.two_mul_nonneg (j := k) (by omega)
    have hb := h.two_mul_nonneg (j := k + 1) (by omega)
    have hc := h.two_mul_nonneg (j := k + 2) (by omega)
    rcases hb.eq_or_lt with hb0 | hb0
    · rw [← hb0, zero_pow (by omega)]
      exact pow_nonneg hc _
    refine le_of_mul_le_mul_left ?_ (pow_pos hb0 k)
    calc m (2 * (k + 1)) ^ k * m (2 * (k + 1)) ^ (k + 1 + 1)
        = (m (2 * (k + 1)) ^ 2) ^ (k + 1) := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ (m (2 * k) * m (2 * (k + 2))) ^ (k + 1) := pow_le_pow_left₀ (sq_nonneg _) hmin _
      _ = m (2 * k) ^ (k + 1) * m (2 * (k + 2)) ^ (k + 1) := mul_pow _ _ _
      _ ≤ m (2 * (k + 1)) ^ k * m (2 * (k + 1 + 1)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right ih (pow_nonneg hc _)

/-- **Lyapunov's inequality** for moments: if `m 0 = 1` and `m(2t) ≤ L^{2t}`, then
`m(2k) ≤ L^{2k}` for `k ≤ t`. -/
theorem IsPosMoment.le_pow_of_le (h : IsPosMoment m t) (h0 : m 0 = 1) {L : ℝ}
    (hL : m (2 * t) ≤ L ^ (2 * t)) {k : ℕ} (hk : k ≤ t) : m (2 * k) ≤ L ^ (2 * k) := by
  have key : ∀ d, d ≤ t → m (2 * (t - d)) ≤ L ^ (2 * (t - d)) := by
    intro d
    induction d with
    | zero => simpa using hL
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      rw [show t - d = t - (d + 1) + 1 by omega] at ih'
      set j := t - (d + 1)
      have hlog := pow_succ_le_pow h h0 j (by omega)
      have hj := h.two_mul_nonneg (j := j) (by omega)
      have hj1 := h.two_mul_nonneg (j := j + 1) (by omega)
      have hL2 : 0 ≤ L ^ (2 * j) := by rw [_root_.pow_mul]; positivity
      refine (pow_le_pow_iff_left₀ hj hL2 (n := j + 1) (by omega)).1 ?_
      calc m (2 * j) ^ (j + 1) ≤ m (2 * (j + 1)) ^ j := hlog
        _ ≤ (L ^ (2 * (j + 1))) ^ j := pow_le_pow_left₀ hj1 ih' _
        _ = (L ^ (2 * j)) ^ (j + 1) := by rw [← _root_.pow_mul, ← _root_.pow_mul]; ring_nf
  simpa [Nat.sub_sub_self hk] using key (t - k) (Nat.sub_le t k)

/-- If `m 0 = 1` and `m(2t) ≤ L^{2t}`, then `|m r| ≤ |L|^r` for `r ≤ 2t`. -/
theorem IsPosMoment.abs_le_pow (h : IsPosMoment m t) (h0 : m 0 = 1) {L : ℝ}
    (hL : m (2 * t) ≤ L ^ (2 * t)) {r : ℕ} (hr : r ≤ 2 * t) : |m r| ≤ |L| ^ r := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [abs_of_nonneg (h.two_mul_nonneg (by omega)), (even_two_mul k).pow_abs]
    exact h.le_pow_of_le h0 hL (by omega)
  · have hmin := h.sq_le_mul (j := k) (k := k + 1) (by omega) (by omega)
    rw [show k + (k + 1) = 2 * k + 1 by ring] at hmin
    have h1 := h.le_pow_of_le h0 hL (k := k) (by omega)
    have h2 := h.le_pow_of_le h0 hL (k := k + 1) (by omega)
    have hb := h.two_mul_nonneg (j := k + 1) (by omega)
    have hL2 : 0 ≤ L ^ (2 * k) := by rw [_root_.pow_mul]; positivity
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [sq_abs, ← _root_.pow_mul, show (2 * k + 1) * 2 = 2 * k + 2 * (k + 1) by ring,
      (show Even (2 * k + 2 * (k + 1)) from ⟨2 * k + 1, by ring⟩).pow_abs, pow_add]
    exact hmin.trans (mul_le_mul h1 h2 hb hL2)

/-- `|m r| ≤ ∑_{k ≤ t} m(2k)` for `r ≤ 2t`. -/
theorem IsPosMoment.abs_le_sum (h : IsPosMoment m t) {r : ℕ} (hr : r ≤ 2 * t) :
    |m r| ≤ ∑ k ∈ range (t + 1), m (2 * k) := by
  have hnn : ∀ k ∈ range (t + 1), 0 ≤ m (2 * k) :=
    fun k hk ↦ h.two_mul_nonneg (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [abs_of_nonneg (h.two_mul_nonneg (by omega))]
    exact single_le_sum hnn (mem_range.2 (by omega))
  · have hmin := h.sq_le_mul (j := k) (k := k + 1) (by omega) (by omega)
    rw [show k + (k + 1) = 2 * k + 1 by ring] at hmin
    have ha := h.two_mul_nonneg (j := k) (by omega)
    have hb := h.two_mul_nonneg (j := k + 1) (by omega)
    have hab : |m (2 * k + 1)| ≤ m (2 * k) + m (2 * (k + 1)) := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [sq_abs]
      nlinarith
    refine hab.trans ?_
    rw [← sum_pair (f := fun k ↦ m (2 * k)) (Nat.succ_ne_self k).symm]
    exact sum_le_sum_of_subset_of_nonneg (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_range.2 (by omega)) fun k hk _ ↦ hnn k hk

end IsPosMoment

/-- The moments of uniform signs, `1` (even) and `0` (odd), are positive up to every degree:
`∑_{j, k} c_j c_k [j + k even] = ((∑_j c_j)² + (∑_j (-1)^j c_j)²)/2`. -/
theorem isPosMoment_sign (t : ℕ) : IsPosMoment (fun k ↦ if Even k then 1 else 0) t :=
  fun c ↦ by
    have e : ∑ j ∈ range (t + 1), ∑ k ∈ range (t + 1),
        c j * c k * (if Even (j + k) then (1 : ℝ) else 0) =
          ((∑ j ∈ range (t + 1), c j) ^ 2 + (∑ j ∈ range (t + 1), c j * (-1) ^ j) ^ 2) / 2 := by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · have h' : (-1 : ℝ) ^ (j + k) = 1 := h.neg_one_pow
        rw [pow_add] at h'
        linear_combination (-(c j * c k) / 2) * h'
      · have h' : (-1 : ℝ) ^ (j + k) = -1 := (Nat.not_even_iff_odd.1 h).neg_one_pow
        rw [pow_add] at h'
        linear_combination (-(c j * c k) / 2) * h'
    rw [e]
    positivity

/-! ### Expectations over independent coordinates -/

/-- **Independence**: `E[X_eʲ V] = E[X_eʲ] E[V]` for `V` not involving `X_e`. -/
theorem indepExpect_X_pow_mul {m : ι → ℕ → ℝ} {e : ι} (h0 : m e 0 = 1)
    {V : MvPolynomial ι (MvPolynomial σ ℝ)} (hV : ∀ β ∈ V.support, β e = 0) (j : ℕ) :
    indepExpect m (X e ^ j * V) = m e j • indepExpect m V := by
  classical
  have hM : ∀ β ∈ V.support,
      ∏ i, m i ((Finsupp.single e j + β) i) = m e j * ∏ i, m i (β i) := fun β hβ ↦ by
    rw [← mul_prod_erase univ (fun i ↦ m i ((Finsupp.single e j + β) i)) (mem_univ e),
      ← mul_prod_erase univ (fun i ↦ m i (β i)) (mem_univ e)]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, hV β hβ, add_zero, h0, one_mul]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hi), zero_add]
  conv_lhs => rw [V.as_sum, mul_sum]
  rw [indepExpect_eq_momentExpect, momentExpect_sum, indepExpect, smul_sum]
  refine sum_congr rfl fun β hβ ↦ ?_
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, momentExpect_monomial]
  simp only [hM β hβ, mul_smul]

/-- `E_g[F] = E[F]` for the standard Gaussian moments. -/
theorem Gaussian.expect_eq_indepExpect (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    Gaussian.expect F = indepExpect (fun _ ↦ Gaussian.moment1) F :=
  sum_congr rfl fun β _ ↦ by
    rw [Gaussian.moment, Finsupp.prod_fintype _ _ fun _ ↦ Gaussian.moment1_zero]

namespace MomentComparison

omit [Fintype ι] in
/-- `Bʲ Aᵏ` does not involve `xₑ` when `A`, `B` do not. -/
private theorem pow_mul_pow_free {R : Type*} [CommSemiring R] {A B : MvPolynomial ι R} {e : ι}
    (hAe : ∀ β ∈ A.support, β e = 0) (hBe : ∀ β ∈ B.support, β e = 0) (j k : ℕ) :
    ∀ β ∈ (B ^ j * A ^ k).support, β e = 0 :=
  degreeOf_eq_zero_iff.1 (Nat.le_zero.1 ((degreeOf_pow_mul_pow_le
    (degreeOf_eq_zero_iff.2 hAe).le (degreeOf_eq_zero_iff.2 hBe).le j k).trans (by simp)))

/-- `E[(A + xₑ B)ⁿ] = ∑ⱼ C(n, j) E[xₑʲ] E[Bʲ Aⁿ⁻ʲ]` for `A`, `B` not involving `xₑ`. -/
private theorem indepExpect_add_X_mul_pow {μ : ι → ℕ → ℝ} {e : ι} (h0 : μ e 0 = 1)
    {A B : MvPolynomial ι (MvPolynomial σ ℝ)} (hAe : ∀ β ∈ A.support, β e = 0)
    (hBe : ∀ β ∈ B.support, β e = 0) (n : ℕ) :
    indepExpect μ ((A + X e * B) ^ n) = ∑ j ∈ range (n + 1),
      ((n.choose j : ℝ) * μ e j) • indepExpect μ (B ^ j * A ^ (n - j)) := by
  have h1 : (A + X e * B) ^ n =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) • (X e ^ j * (B ^ j * A ^ (n - j))) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    ring
  rw [h1, indepExpect_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [indepExpect_smul, indepExpect_X_pow_mul h0 (pow_mul_pow_free hAe hBe j (n - j)), smul_smul]

end MomentComparison

/-- **One coordinate**: if the moments `μ'` differ from `μ` only at the coordinate `e`, then
`E'[(A + xₑ B)ⁿ] - E[(A + xₑ B)ⁿ] = ∑ⱼ C(n, j) (μ' e j - μ e j) E[Bʲ Aⁿ⁻ʲ]` for `A`, `B` not
involving `xₑ`. -/
theorem indepExpect_sub_eq_sum {μ μ' : ι → ℕ → ℝ} {e : ι} (hagree : ∀ i, i ≠ e → μ' i = μ i)
    (h0 : μ e 0 = 1) (h0' : μ' e 0 = 1) {A B : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hAe : ∀ β ∈ A.support, β e = 0) (hBe : ∀ β ∈ B.support, β e = 0) (n : ℕ) :
    indepExpect μ' ((A + X e * B) ^ n) - indepExpect μ ((A + X e * B) ^ n) =
      ∑ j ∈ range (n + 1),
        ((n.choose j : ℝ) * (μ' e j - μ e j)) • indepExpect μ (B ^ j * A ^ (n - j)) := by
  rw [MomentComparison.indepExpect_add_X_mul_pow h0' hAe hBe,
    MomentComparison.indepExpect_add_X_mul_pow h0 hAe hBe, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [indepExpect_congr (m' := μ) fun β hβ i ↦ ?_, ← sub_smul, ← mul_sub]
  by_cases hi : i = e
  · rw [hi, MomentComparison.pow_mul_pow_free hAe hBe j _ β hβ, h0, h0']
  · rw [hagree i hi]

namespace MomentComparison

/-! ### Positivity of products -/

/-- A sequence positive up to degree `t` has a Gram Hankel matrix: `m (j + k) = ∑ᵣ B r j B r k`
for `j, k ≤ t`. -/
private theorem exists_gram_hankel {m : ℕ → ℝ} {t : ℕ} (h : IsPosMoment m t) :
    ∃ B : Fin (t + 1) → ℕ → ℝ, ∀ j ≤ t, ∀ k ≤ t, m (j + k) = ∑ r, B r j * B r k := by
  have hN : ∀ x : Fin (t + 1) → ℝ,
      0 ≤ ∑ a : Fin (t + 1), ∑ b : Fin (t + 1), m (a + b : ℕ) * (x a * x b) := fun x ↦ by
    have e : ∀ g : ℕ → ℝ, ∑ j ∈ range (t + 1), g j = ∑ j : Fin (t + 1), g j :=
      fun g ↦ (Fin.sum_univ_eq_sum_range g _).symm
    have hx := h fun j ↦ if hj : j < t + 1 then x ⟨j, hj⟩ else 0
    simp only [e, Fin.is_lt, ↓reduceDIte, Fin.eta] at hx
    exact hx.trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring)
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg (K := fun a b : Fin (t + 1) ↦ m (a + b : ℕ))
    (fun a b ↦ by rw [add_comm]) hN
  refine ⟨fun r j ↦ if hj : j < t + 1 then B r ⟨j, hj⟩ else 0, fun j hj k hk ↦ ?_⟩
  simp only [Nat.lt_succ_of_le hj, Nat.lt_succ_of_le hk, ↓reduceDIte]
  exact hB ⟨j, _⟩ ⟨k, _⟩

/-- The product kernel `∏ᵢ m i (aₖ i + aₗ i)` on exponents at most `t` is positive
semidefinite. -/
private theorem sum_prod_moment_nonneg {m : ι → ℕ → ℝ} {t : ℕ} (hpos : ∀ i, IsPosMoment (m i) t)
    {κ : Type*} [Fintype κ] {a : κ → ι → ℕ} (ha : ∀ k i, a k i ≤ t) (x : κ → ℝ) :
    0 ≤ ∑ k, ∑ l, (∏ i, m i (a k i + a l i)) * (x k * x l) := by
  classical
  choose B hB using fun i ↦ exists_gram_hankel (hpos i)
  set u : (ι → Fin (t + 1)) → κ → ℝ := fun ρ k ↦ ∏ i, B i (ρ i) (a k i)
  have e : ∀ k l, ∏ i, m i (a k i + a l i) = ∑ ρ, u ρ k * u ρ l := fun k l ↦ by
    rw [prod_congr rfl fun i _ ↦ hB i _ (ha k i) _ (ha l i), Fintype.prod_sum]
    exact sum_congr rfl fun ρ _ ↦ prod_mul_distrib
  calc (0 : ℝ) ≤ ∑ ρ, (∑ k, u ρ k * x k) ^ 2 := sum_nonneg fun ρ _ ↦ sq_nonneg _
    _ = ∑ ρ, ∑ k, ∑ l, u ρ k * x k * (u ρ l * x l) := by simp_rw [sq, sum_mul_sum]
    _ = ∑ k, ∑ ρ, ∑ l, u ρ k * x k * (u ρ l * x l) := sum_comm
    _ = ∑ k, ∑ l, ∑ ρ, u ρ k * x k * (u ρ l * x l) := sum_congr rfl fun k _ ↦ sum_comm
    _ = _ := sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by
        rw [e, sum_mul]
        exact sum_congr rfl fun ρ _ ↦ by ring

end MomentComparison

/-- **Positivity of products**: if the moments `μ i` of independent coordinates are positive up
to degree `t`, then `E[W²]` is a sum of squares in `a` for every `W` of degree at most `t` in each
variable, with coefficients in `ℝ[a]`. -/
theorem isSumSq_indepExpect_sq {μ : ι → ℕ → ℝ} {t : ℕ} (hpos : ∀ i, IsPosMoment (μ i) t)
    {W : MvPolynomial ι (MvPolynomial σ ℝ)} (hW : ∀ β ∈ W.support, ∀ i, β i ≤ t) :
    IsSumSq (indepExpect μ (W ^ 2)) := by
  have e := momentExpect_sum_mul_sum (fun β ↦ ∏ i, μ i (β i))
    (fun β : W.support ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) (fun β ↦ monomial (β : ι →₀ ℕ) 1)
    (fun β ↦ W.coeff β) fun β ↦ W.coeff β
  rw [← eq_sum_C_coeff_mul_map_monomial (R := ℝ) subset_rfl, algebraMap_eq] at e
  rw [indepExpect_eq_momentExpect, sq, e]
  simp only [monomial_mul_monomial, mul_one, momentExpect_monomial, smul_eq_mul,
    Finsupp.coe_add, Pi.add_apply]
  exact isSumSq_kernel (fun a b ↦ prod_congr rfl fun i _ ↦ by rw [add_comm])
    (MomentComparison.sum_prod_moment_nonneg hpos (a := fun β : W.support ↦ ⇑(β : ι →₀ ℕ))
      fun β i ↦ hW β β.property i) _

/-- **Positivity of products** for real polynomials: if the moments `μ i` of independent
coordinates are positive up to degree `t`, then `E[p²] ≥ 0` for every real polynomial `p` of
degree at most `t`. -/
theorem momentExpect_prod_sq_nonneg {μ : ι → ℕ → ℝ} {t : ℕ} (hpos : ∀ i, IsPosMoment (μ i) t)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ t) :
    0 ≤ momentExpect (fun β ↦ ∏ i, μ i (β i)) (p ^ 2) := by
  have e := momentExpect_sum_mul_sum (fun β ↦ ∏ i, μ i (β i))
    (fun β : p.support ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) (fun β ↦ monomial (β : ι →₀ ℕ) 1)
    (fun β ↦ p.coeff β) fun β ↦ p.coeff β
  rw [← eq_sum_C_coeff_mul_map_monomial (R := ℝ) subset_rfl] at e
  rw [sq, e]
  simp only [monomial_mul_monomial, mul_one, momentExpect_monomial, smul_eq_mul,
    Finsupp.coe_add, Pi.add_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact MomentComparison.sum_prod_moment_nonneg hpos (a := fun β : p.support ↦ ⇑(β : ι →₀ ℕ))
    (fun β i ↦ ((Finsupp.le_degree i _).trans (le_totalDegree β.property)).trans hp) _

/-- **The expectation of a sum of squares**: if the moments `μ i` of independent coordinates are
positive up to degree `t`, then `E[G]` is a sum of squares in `a` for every sum of squares `G` of
degree at most `2t` in `x`, with coefficients in `ℝ[a]`. -/
theorem isSumSq_indepExpect_of_isSumSq {μ : ι → ℕ → ℝ} {t : ℕ} (hpos : ∀ i, IsPosMoment (μ i) t)
    {G : MvPolynomial ι (MvPolynomial σ ℝ)} (hG : IsSumSq G) (hdeg : G.totalDegree ≤ 2 * t) :
    IsSumSq (indepExpect μ G) :=
  isSumSq_momentExpect_of_isSumSq (fun _ hp ↦ momentExpect_prod_sq_nonneg hpos hp) hG hdeg

namespace MomentComparison

/-! ### One coordinate -/

/-- **One coordinate**: replacing the moments of the coordinate `e` by moments with the same
vanishing odd moments and larger even moments increases `E[(A + X_e B)^{2t}]` by a sum of squares,
for multilinear `A`, `B` not involving `X_e`. -/
private theorem isSumSq_step {μ μ' : ι → ℕ → ℝ} {e : ι} {t : ℕ}
    (hagree : ∀ i, i ≠ e → μ' i = μ i) (h0 : μ e 0 = 1) (h0' : μ' e 0 = 1)
    (hpos : ∀ i, IsPosMoment (μ i) t) (hodd : ∀ k, 2 * k + 1 ≤ 2 * t → μ e (2 * k + 1) = 0)
    (hodd' : ∀ k, 2 * k + 1 ≤ 2 * t → μ' e (2 * k + 1) = 0)
    (hle : ∀ k, k ≤ t → μ e (2 * k) ≤ μ' e (2 * k)) {A B : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1) (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1)
    (hAe : ∀ β ∈ A.support, β e = 0) (hBe : ∀ β ∈ B.support, β e = 0) :
    IsSumSq (indepExpect μ' ((A + X e * B) ^ (2 * t)) -
      indepExpect μ ((A + X e * B) ^ (2 * t))) := by
  rw [indepExpect_sub_eq_sum hagree h0 h0' hAe hBe]
  refine IsSumSq.sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * t := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hk : k ≤ t := by omega
    have hc : 0 ≤ ((2 * t).choose (2 * k) : ℝ) * (μ' e (2 * k) - μ e (2 * k)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hle k hk))
    have hsq : B ^ (2 * k) * A ^ (2 * t - 2 * k) = (B ^ k * A ^ (t - k)) ^ 2 := by
      rw [show 2 * t - 2 * k = 2 * (t - k) by omega, pow_mul, pow_mul]
      ring
    rw [hsq]
    refine (Real.isSquare_iff.2 hc).isSumSq.smul (isSumSq_indepExpect_sq hpos fun β hβ i ↦ ?_)
    exact (le_degreeOf_of_mem_support i hβ).trans ((degreeOf_pow_mul_pow_le
      (degreeOf_le_iff.2 fun β hβ ↦ hA β hβ i) (degreeOf_le_iff.2 fun β hβ ↦ hB β hβ i) _ _).trans
        (by omega))
  · rw [hodd k hj', hodd' k hj', sub_self, mul_zero, zero_smul]
    exact IsSumSq.zero

/-! ### Replacing the coordinates one at a time -/

/-- **Moment comparison on a set `D` of coordinates**: replacing the moments `m i` by `m' i` for
`i ∈ D` increases `E[F^{2t}]` by a sum of squares. -/
private theorem isSumSq_piecewise [DecidableEq ι] {m m' : ι → ℕ → ℝ} {t : ℕ}
    (hone : ∀ i, m i 0 = 1) (hone' : ∀ i, m' i 0 = 1)
    (hpos : ∀ i, IsPosMoment (m i) t) (hpos' : ∀ i, IsPosMoment (m' i) t)
    (hodd : ∀ i k, 2 * k + 1 ≤ 2 * t → m i (2 * k + 1) = 0)
    (hodd' : ∀ i k, 2 * k + 1 ≤ 2 * t → m' i (2 * k + 1) = 0)
    (hle : ∀ i k, k ≤ t → m i (2 * k) ≤ m' i (2 * k))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : ∀ β ∈ F.support, ∀ i, β i ≤ 1)
    (D : Finset ι) :
    IsSumSq (indepExpect (D.piecewise m' m) (F ^ (2 * t)) - indepExpect m (F ^ (2 * t))) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [piecewise_empty, sub_self]
    exact IsSumSq.zero
  | insert e D he ih =>
    have hFe : ∀ β ∈ F.support, β e ≤ 1 := fun β hβ ↦ hF β hβ e
    have h1 : D.piecewise m' m e = m e := piecewise_eq_of_notMem _ _ _ he
    have h2 : (insert e D).piecewise m' m e = m' e := piecewise_insert_self _ _ _
    have hstep := isSumSq_step (μ := D.piecewise m' m) (μ' := (insert e D).piecewise m' m)
      (fun i hi ↦ piecewise_insert_of_ne _ _ _ hi) (by rw [h1, hone]) (by rw [h2, hone'])
      (fun i ↦ piecewise_cases D m' m (fun μ ↦ IsPosMoment μ t) (hpos' i) (hpos i))
      (by rw [h1]; exact hodd e) (by rw [h2]; exact hodd' e) (by rw [h1, h2]; exact hle e)
      (le_one_of_mem_support_sub_X_mul_pderiv hF e) (le_one_of_mem_support_pderiv hF e)
      (fun β hβ ↦ (mem_support_sub_X_mul_pderiv hFe hβ).1)
      (fun β hβ ↦ (mem_support_pderiv hFe hβ).1)
    rw [sub_add_cancel] at hstep
    simpa only [sub_add_sub_cancel] using hstep.add ih

end MomentComparison

/-- **Moment comparison for products**: if the coordinates of `X` and `Y` are independent, with
moments `m i`, `m' i` normalized (`m i 0 = m' i 0 = 1`), positive up to degree `t`, with vanishing
odd moments up to `2t` and `m i (2k) ≤ m' i (2k)` for `k ≤ t`, then for a multilinear `F` with
coefficients in `ℝ[a]`, `E[F(Y)^{2t}] - E[F(X)^{2t}]` is a sum of squares in `a`. -/
theorem isSumSq_indepExpect_sub_of_moment_le {m m' : ι → ℕ → ℝ} {t : ℕ}
    (hone : ∀ i, m i 0 = 1) (hone' : ∀ i, m' i 0 = 1)
    (hpos : ∀ i, IsPosMoment (m i) t) (hpos' : ∀ i, IsPosMoment (m' i) t)
    (hodd : ∀ i k, 2 * k + 1 ≤ 2 * t → m i (2 * k + 1) = 0)
    (hodd' : ∀ i k, 2 * k + 1 ≤ 2 * t → m' i (2 * k + 1) = 0)
    (hle : ∀ i k, k ≤ t → m i (2 * k) ≤ m' i (2 * k))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : ∀ β ∈ F.support, ∀ i, β i ≤ 1) :
    IsSumSq (indepExpect m' (F ^ (2 * t)) - indepExpect m (F ^ (2 * t))) := by
  classical
  simpa only [piecewise_univ] using
    MomentComparison.isSumSq_piecewise hone hone' hpos hpos' hodd hodd' hle hF univ

/-- The moments `s^k m k` of `s X` are positive up to degree `t` when those of `X` are. -/
theorem IsPosMoment.pow_mul {m : ℕ → ℝ} {t : ℕ} (h : IsPosMoment m t) (s : ℝ) :
    IsPosMoment (fun k ↦ s ^ k * m k) t := fun c ↦
  (h fun j ↦ c j * s ^ j).trans_eq (sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by
    simp only [pow_add]
    ring)

/-- The standard Gaussian moments `E[g^k]` are positive up to every degree `t`. -/
theorem Gaussian.isPosMoment_moment1 (t : ℕ) : IsPosMoment Gaussian.moment1 t := fun c ↦ by
  have h := (Gaussian.isSumSq_expect_sq
    (∑ j ∈ range (t + 1), C (c j) * X () ^ j : MvPolynomial Unit ℝ)).nonneg
  rw [sq, sum_mul_sum, Gaussian.expect_sum] at h
  refine h.trans_eq (sum_congr rfl fun j _ ↦ ?_)
  rw [Gaussian.expect_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show C (c j) * X () ^ j * (C (c k) * X () ^ k) =
      C (c j * c k) * (X () ^ (j + k) : MvPolynomial Unit ℝ) by rw [map_mul, pow_add]; ring,
    Gaussian.expect_C_mul, Gaussian.expect_X_pow]

/-- **Moment comparison with the Gaussian**: if the coordinates of `X` are independent, with
moments `m i` normalized (`m i 0 = 1`), positive up to degree `t`, with vanishing odd moments up to
`2t` and even moments at most Gaussian, `m i (2k) ≤ (2k - 1)!! sᵢ^{2k}` for `k ≤ t`, then for a
multilinear `F` with coefficients in `ℝ[a]`, `E[F(s g)^{2t}] - E[F(X)^{2t}]` is a sum of squares
in `a`, for a standard Gaussian vector `g`: the coordinates `sᵢ gᵢ` have moments
`sᵢ^k E[g^k]`. -/
theorem isSumSq_indepExpect_sub_of_moment_le_gaussian {m : ι → ℕ → ℝ} {s : ι → ℝ} {t : ℕ}
    (hone : ∀ i, m i 0 = 1) (hpos : ∀ i, IsPosMoment (m i) t)
    (hodd : ∀ i k, 2 * k + 1 ≤ 2 * t → m i (2 * k + 1) = 0)
    (hle : ∀ i k, k ≤ t → m i (2 * k) ≤ (2 * k - 1)‼ * s i ^ (2 * k))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : ∀ β ∈ F.support, ∀ i, β i ≤ 1) :
    IsSumSq (indepExpect (fun i k ↦ s i ^ k * Gaussian.moment1 k) (F ^ (2 * t)) -
      indepExpect m (F ^ (2 * t))) :=
  isSumSq_indepExpect_sub_of_moment_le hone (fun i ↦ by simp [Gaussian.moment1_zero]) hpos
    (fun i ↦ (Gaussian.isPosMoment_moment1 t).pow_mul (s i))
    hodd (fun i k _ ↦ by simp [Gaussian.moment1])
    (fun i k hk ↦ (hle i k hk).trans_eq (by simp [Gaussian.moment1, mul_comm])) hF

/-! ### Degrees and sizes -/

/-- The degree and size of `E[f(X)^N]` for `f(x) = ∑_{S ∈ L} f̂_S ∏_{i ∈ S} xᵢ` with
indeterminates `f̂_S`, when `|μ i k| ≤ bᵢ` for `k ≤ N`: degree at most `N` and
`‖E[f(X)^N]‖₁ ≤ |L|^N ∏ᵢ bᵢ`. -/
theorem indepExpect_fourier_pow_le (μ : ι → ℕ → ℝ) (L : Finset (Finset ι)) {b : ι → ℝ} (N : ℕ)
    (hb : ∀ i k, k ≤ N → |μ i k| ≤ b i) :
    (indepExpect μ ((∑ S ∈ L, C (X S) * ∏ i ∈ S, X i :
      MvPolynomial ι (MvPolynomial (Finset ι) ℝ)) ^ N)).totalDegree ≤ N ∧
    coeffNorm1 (indepExpect μ ((∑ S ∈ L, C (X S) * ∏ i ∈ S, X i :
      MvPolynomial ι (MvPolynomial (Finset ι) ℝ)) ^ N)) ≤ (L.card : ℝ) ^ N * ∏ i, b i := by
  classical
  have e : indepExpect μ ((∑ S ∈ L, C (X S) * ∏ i ∈ S, X i :
      MvPolynomial ι (MvPolynomial (Finset ι) ℝ)) ^ N) =
        ∑ p ∈ Fintype.piFinset fun _ : Fin N ↦ L,
          (∏ i, μ i ((∑ l, ∑ j ∈ p l, Finsupp.single j 1 : ι →₀ ℕ) i)) • ∏ l, X (p l) := by
    rw [sum_pow', indepExpect_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [prod_mul_distrib, ← map_prod, prod_congr rfl fun l _ ↦ prod_X_eq_monomial (p l) fun i ↦ i,
      ← monomial_sum_one, indepExpect_eq_momentExpect, momentExpect_C_mul, momentExpect_monomial,
      mul_smul_comm, mul_one]
  have hβ : ∀ (p : Fin N → Finset ι) i,
      (∑ l, ∑ j ∈ p l, Finsupp.single j 1 : ι →₀ ℕ) i ≤ N := fun p i ↦ by
    rw [Finset.sum_apply']
    simp only [Finsupp.finset_sum_single_one_apply]
    calc ∑ l, (if i ∈ p l then 1 else 0) ≤ ∑ _l : Fin N, 1 :=
          sum_le_sum fun l _ ↦ by split_ifs <;> simp
      _ = N := by simp
  rw [e]
  constructor
  · refine totalDegree_finsetSum_le fun p _ ↦ ?_
    rw [smul_eq_C_mul]
    exact (totalDegree_C_mul_le _ _).trans ((totalDegree_prod_X _ _).trans (card_fin N)).le
  · refine (coeffNorm1_sum_le_card_mul _ _ (b := ∏ i, b i) fun p _ ↦ ?_).trans_eq ?_
    · rw [coeffNorm1_smul, coeffNorm1_prod_X, mul_one, abs_prod]
      exact prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hb i _ (hβ p i)
    · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      push_cast
      ring

namespace Derives

/-- **Moment comparison for products**: for independent coordinates with moments `m i`, `m' i`
as in `SoS.isSumSq_indepExpect_sub_of_moment_le`, `E[f(X)^{2t}] ≤ E[f(Y)^{2t}]` for the multilinear
`f(x) = ∑_S f̂_S ∏_{i ∈ S} xᵢ` with indeterminates `f̂_S = X S`, from no hypotheses, in degree `2t`
and size `2 · 4^{tn} ∏ᵢ ∑_{k ≤ t} m' i (2k)`, `n = |ι|`.

Extends the upper bound of [OZ13, Theorem 7.1] (linear forms, signs against Gaussians, under `∑ᵢ aᵢ²
≤ 1`, in degree `4t`): multilinear polynomials of any degree, from no hypotheses, in degree `2t`,
and any two product laws with vanishing odd moments and ordered even moments. -/
theorem moment_le_of_moment_le {m m' : ι → ℕ → ℝ} {t : ℕ}
    (hone : ∀ i, m i 0 = 1) (hone' : ∀ i, m' i 0 = 1)
    (hpos : ∀ i, IsPosMoment (m i) t) (hpos' : ∀ i, IsPosMoment (m' i) t)
    (hodd : ∀ i k, 2 * k + 1 ≤ 2 * t → m i (2 * k + 1) = 0)
    (hodd' : ∀ i k, 2 * k + 1 ≤ 2 * t → m' i (2 * k + 1) = 0)
    (hle : ∀ i k, k ≤ t → m i (2 * k) ≤ m' i (2 * k)) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (2 * 4 ^ (t * Fintype.card ι) * ∏ i, ∑ k ∈ range (t + 1), m' i (2 * k))
      (indepExpect m' ((∑ S : Finset ι, C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) -
        indepExpect m ((∑ S : Finset ι, C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  have hb : ∀ μ : ι → ℕ → ℝ, (∀ i, IsPosMoment (μ i) t) →
      (∀ i k, k ≤ t → μ i (2 * k) ≤ m' i (2 * k)) →
      ∀ i k, k ≤ 2 * t → |μ i k| ≤ ∑ j ∈ range (t + 1), m' i (2 * j) := fun μ hμ hμle i k hk ↦
    ((hμ i).abs_le_sum hk).trans
      (sum_le_sum fun j hj ↦ hμle i j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  have h := indepExpect_fourier_pow_le m univ (2 * t) (hb m hpos hle)
  have h' := indepExpect_fourier_pow_le m' univ (2 * t) (hb m' hpos' fun _ _ _ ↦ le_rfl)
  have h4 : ((univ : Finset (Finset ι)).card : ℝ) ^ (2 * t) = 4 ^ (t * Fintype.card ι) := by
    rw [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  rw [h4] at h h'
  refine of_isSumSq ∅ (isSumSq_indepExpect_sub_of_moment_le hone hone' hpos hpos' hodd hodd' hle
    fun β hβ ↦ le_one_of_mem_support_sum_C_mul_prod_X univ X hβ)
    ((totalDegree_sub_le_of_le h'.1 h.1).trans_eq (max_self _)) ?_
  exact (coeffNorm1_sub_le_of_le h'.2 h.2).trans_eq (by ring)

end Derives

end SoS
