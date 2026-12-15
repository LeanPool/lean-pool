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

public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.LpPoincare

/-!
# Moments of polynomials of Poincaré distributions

Let `X = (Xᵢ)_{i ∈ ι}` be given by its moments `E[X^β] = M β` (`SoS.momentExpect`), with `M 0 = 1`,
positive on squares, and with the Poincaré inequality `E[f²] - E[f]² ≤ c ∑ᵢ E[(∂ᵢ f)²]` for
polynomials of degree at most `d t`. For polynomials `P = (Pⱼ)_{j ∈ κ}` of degree at most `d` in
`x`, with coefficients in `ℝ[a]`:

* **Moments of polynomials** (`SoS.isSumSq_polyMoment`):
  `(∑_{k=1}^d (4 c t²)^k ‖E ∇^k P‖_F²)^t - E[‖P - E P‖^{2t}]` is a sum of squares in `a`
  (`SoS.meanDerivSq`).
* **Moments of a polynomial with indeterminate coefficients**
  (`SoS.Derives.poly_moment_le_of_poincare`): for `p = ∑_{α ∈ A} p_α x^α` (`SoS.genericPoly`)
  with every `|α| ≤ d` and indeterminates `p_α = X α`,
  `E[(p - E p)^{2t}] ≤ (∑_{k=1}^d (4 c t²)^k ∑_{I : [k] → ι} (E ∂_I p)²)^t`, from no hypotheses,
  in degree `2t` and size `(μ N)^{2t} (∑_{k=1}^d (4 c n d² t²)^k)^t + μ (N (1 + μ))^{2t}`,
  `μ = E[(1 + ‖X‖²)^{d t}]`, `n = |ι|`, `N = |A|`.

## Proof sketch

Write `Bₖ(P) = ‖E ∇^k P‖_F²`, a sum of squares in `a`, and `K = 2 c t²`, so `2K = 4 c t²` and
`c (1 + s²) ≤ K` for `1 ≤ s ≤ t`. By induction on the degree `n`, for every `s ≤ t`,
`(∑_{k=1}^n (2K)^k Bₖ(Q))^s - E[‖Q - E Q‖^{2s}]` is a sum of squares, for every family `Q` of
degree at most `n`; the index type changes to `κ × ι` along the Jacobian `∇Q` (`SoS.jac`), so the
induction runs over index types in one universe, reached by `ULift`. For `n = 0` or `s = 0` both
terms agree (`Q` is constant, `‖Q - E Q‖² = 0`, and `E[1] = 1`). For the step, let `m = E ∇Q` and
`V = ∇Q - m`, so `B₁(Q) = ‖m‖²`, and let `C' = 2 ‖m‖² + 2 ‖V‖²`, with
`C' - ‖∇Q‖² = ‖∇Q - 2m‖²`. Then, with `T = ∑_{k=1}^n (2K)^k Bₖ(∇Q)`:

* `(2 B₁ + 2 T)^s - E[C'^s]` is a sum of squares, by the binomial theorem and the induction
  hypothesis for `∇Q` at every power `j ≤ s`;
* `E[C'^s] - E[‖∇Q‖^{2s}]` is the expectation of the sum of squares `C'^s - ‖∇Q‖^{2s}`;
* `K^s E[‖∇Q‖^{2s}] - E[‖Q - E Q‖^{2s}]` is a sum of squares, by the Poincaré inequality in
  `L^{2s}` (`SoS.isSumSq_lpPoincare`) and `c (1 + s²) ≤ K`.

Adding, `(K (2 B₁ + 2 T))^s - E[‖Q - E Q‖^{2s}]` is a sum of squares, and
`K (2 B₁ + 2 T) = ∑_{k=1}^{n+1} (2K)^k Bₖ(Q)` since `Bₖ(∇Q) = Bₖ₊₁(Q)` (`SoS.meanDerivSq_jac`).

For the size, every moment of degree at most `2 d t` is at most `μ` in absolute value
(`SoS.abs_moment_le_momentExpect_one_add_sum_X_sq_pow`), so `‖E ∂_I p‖₁ ≤ μ d^k N` for
`I : [k] → ι` (`SoS.coeffNorm1_momentExpect_le`, `SoS.iterCoeffNorm1_iterPderiv_le`).

## References

* [R. Adamczak and P. Wolff, *Concentration inequalities for non-Lipschitz functions with bounded
  derivatives of higher order*][AW15]
* [A. Bakshi, P. K. Kothari, G. Rajendran, M. Tulsiani, and A. Vijayaraghavan, *Efficient
  certificates of anti-concentration beyond Gaussians*][BKRTV24]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

universe u v w

section Induction

variable {ι : Type u} {σ : Type v} {M : (ι →₀ ℕ) → ℝ}

/-- `E[r] = r` for a constant `r`, when `M 0 = 1`. -/
private theorem momentExpect_C_of_one (hone : M 0 = 1) (r : MvPolynomial σ ℝ) :
    momentExpect M (C r : MvPolynomial ι (MvPolynomial σ ℝ)) = r := by
  rw [momentExpect_C, hone, one_smul]

/-- `x⁰ - E[F⁰] = 0` is a sum of squares, when `M 0 = 1`. -/
private theorem isSumSq_pow_zero_sub (hone : M 0 = 1) (x : MvPolynomial σ ℝ)
    (F : MvPolynomial ι (MvPolynomial σ ℝ)) : IsSumSq (x ^ 0 - momentExpect M (F ^ 0)) := by
  rw [pow_zero, pow_zero, momentExpect_one, hone, map_one, sub_self]
  exact IsSumSq.zero

/-- `‖E ∇⁰ P‖_F² = ∑ⱼ (E Pⱼ)²`. -/
private theorem meanDerivSq_zero [Fintype ι] {κ : Type*} [Fintype κ]
    (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) :
    meanDerivSq M P 0 = ∑ j, momentExpect M (P j) ^ 2 := by
  simp only [meanDerivSq, Fintype.sum_unique]
  rfl

/-- **The binomial step**: if `a` is a sum of squares and `b^j - E[Y^j]` is one for every
`j ≤ s`, then `(a + b)^s - E[(a + Y)^s]` is a sum of squares. -/
private theorem isSumSq_add_pow_sub {a b : MvPolynomial σ ℝ} (ha : IsSumSq a)
    {Y : MvPolynomial ι (MvPolynomial σ ℝ)} {s : ℕ}
    (h : ∀ j ≤ s, IsSumSq (b ^ j - momentExpect M (Y ^ j))) :
    IsSumSq ((a + b) ^ s - momentExpect M ((C a + Y) ^ s)) := by
  rw [add_pow, add_pow, momentExpect_sum, ← sum_sub_distrib]
  refine IsSumSq.sum fun m _ ↦ ?_
  have e : C a ^ m * Y ^ (s - m) * (s.choose m : MvPolynomial ι (MvPolynomial σ ℝ)) =
      C (a ^ m * s.choose m) * Y ^ (s - m) := by
    rw [map_mul, map_pow, map_natCast]
    ring
  rw [e, momentExpect_C_mul, show a ^ m * b ^ (s - m) * (s.choose m : MvPolynomial σ ℝ) -
      a ^ m * s.choose m * momentExpect M (Y ^ (s - m)) =
      a ^ m * s.choose m * (b ^ (s - m) - momentExpect M (Y ^ (s - m))) by ring]
  exact ((ha.pow m).mul (IsSumSq.natCast _)).mul (h _ (Nat.sub_le s m))

/-- **Doubling**: if `b^j - E[Y^j]` is a sum of squares, so is `(2b)^j - E[(2Y)^j]`. -/
private theorem isSumSq_two_mul_pow_sub {b : MvPolynomial σ ℝ}
    {Y : MvPolynomial ι (MvPolynomial σ ℝ)} {j : ℕ}
    (h : IsSumSq (b ^ j - momentExpect M (Y ^ j))) :
    IsSumSq ((2 * b) ^ j - momentExpect M ((C 2 * Y) ^ j)) := by
  rw [mul_pow, mul_pow, ← map_pow, momentExpect_C_mul, ← mul_sub]
  exact ((IsSumSq.ofNat 2).pow j).mul h

/-- **The induction step**: at a power `s` with `c (1 + s²) ≤ K`, if
`(∑_{k=1}^n (2K)^k ‖E ∇^k (∇Q)‖_F²)^j - E[‖∇Q - E ∇Q‖^{2j}]` is a sum of squares for every
`j ≤ s`, then `(∑_{k=1}^{n+1} (2K)^k ‖E ∇^k Q‖_F²)^s - E[‖Q - E Q‖^{2s}]` is one, for `Qⱼ` of
degree at most `n + 1`. -/
private theorem isSumSq_polyMoment_succ [Fintype ι] {c K : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1)
    {n s : ℕ} (hK : c * (1 + (s : ℝ) ^ 2) ≤ K)
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ (n + 1) * s → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ (n + 1) * s →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {κ : Type*} [Fintype κ] (Q : κ → MvPolynomial ι (MvPolynomial σ ℝ))
    (hQ : ∀ j, (Q j).totalDegree ≤ n + 1)
    (ih : ∀ j ≤ s, IsSumSq ((∑ k ∈ range n, C ((2 * K) ^ (k + 1)) *
      meanDerivSq M (jac Q) (k + 1)) ^ j - momentExpect M (centeredSqNorm M (jac Q) ^ j))) :
    IsSumSq ((∑ k ∈ range (n + 1), C ((2 * K) ^ (k + 1)) * meanDerivSq M Q (k + 1)) ^ s -
      momentExpect M (centeredSqNorm M Q ^ s)) := by
  have hpos' : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ n * s → 0 ≤ momentExpect M (p ^ 2) :=
    fun p hp ↦ hpos p (hp.trans (Nat.mul_le_mul_right s n.le_succ))
  have hJ : ∀ ji, (jac Q ji).totalDegree ≤ n := fun ji ↦
    (totalDegree_jac_le hQ ji).trans_eq (Nat.add_sub_cancel n 1)
  have hB : meanDerivSq M Q 1 = ∑ ji, momentExpect M (jac Q ji) ^ 2 :=
    (meanDerivSq_jac Q 0).symm.trans (meanDerivSq_zero _)
  have hBsq : IsSumSq (meanDerivSq M Q 1) := by
    rw [hB]
    exact IsSumSq.sum_sq _ _
  have hW : gradSqNorm Q = ∑ ji, jac Q ji ^ 2 := gradSqNorm_eq Q
  have hWsq : IsSumSq (gradSqNorm Q) := by
    rw [hW]
    exact IsSumSq.sum_sq _ _
  -- `C' = 2 ‖E ∇Q‖² + 2 ‖∇Q - E ∇Q‖²` and `C' - ‖∇Q‖² = ‖∇Q - 2 E ∇Q‖²`.
  have hCW : IsSumSq (C (2 * meanDerivSq M Q 1) + C 2 * centeredSqNorm M (jac Q) -
      gradSqNorm Q) := by
    have e : C (2 * meanDerivSq M Q 1) + C 2 * centeredSqNorm M (jac Q) - gradSqNorm Q =
        ∑ ji, (jac Q ji - 2 * C (momentExpect M (jac Q ji))) ^ 2 := by
      rw [hB, hW, centeredSqNorm]
      simp only [map_mul, map_sum, map_pow, map_ofNat, mul_sum, ← sum_add_distrib,
        ← sum_sub_distrib]
      exact sum_congr rfl fun ji _ ↦ by ring
    rw [e]
    exact IsSumSq.sum_sq _ _
  have hWdeg : (gradSqNorm Q).totalDegree ≤ 2 * n := by
    rw [hW]
    exact LpPoincare.totalDegree_sum_sq_le hJ
  have hCdeg : (C (2 * meanDerivSq M Q 1) + C 2 * centeredSqNorm M (jac Q)).totalDegree ≤
      2 * n :=
    (totalDegree_add_le_of_le (totalDegree_C _).le ((totalDegree_C_mul_le _ _).trans
      (LpPoincare.totalDegree_sum_sq_le (F := fun ji ↦ jac Q ji - C (momentExpect M (jac Q ji)))
        fun ji ↦ (totalDegree_sub_C_le _ _).trans (hJ ji)))).trans_eq (by simp)
  have hdeg : ∀ F : MvPolynomial ι (MvPolynomial σ ℝ), F.totalDegree ≤ 2 * n →
      (F ^ s).totalDegree ≤ 2 * (n * s) := fun F hF ↦
    (totalDegree_pow_le_of_le s hF).trans_eq (by ring)
  have hWs : IsSumSq (momentExpect M (gradSqNorm Q ^ s)) :=
    isSumSq_momentExpect_of_isSumSq hpos' (hWsq.pow s) (hdeg _ hWdeg)
  -- The binomial theorem and the induction hypothesis.
  have h1 := isSumSq_add_pow_sub ((IsSumSq.ofNat (R := MvPolynomial σ ℝ) 2).mul hBsq)
    fun j hj ↦ isSumSq_two_mul_pow_sub (ih j hj)
  -- `E[C'^s] - E[‖∇Q‖^{2s}]`.
  have h2 : IsSumSq (momentExpect M ((C (2 * meanDerivSq M Q 1) +
      C 2 * centeredSqNorm M (jac Q)) ^ s) - momentExpect M (gradSqNorm Q ^ s)) := by
    rw [← momentExpect_sub]
    exact isSumSq_momentExpect_of_isSumSq hpos' (isSumSq_pow_sub_pow hWsq hCW s)
      ((totalDegree_sub_le_of_le (hdeg _ hCdeg) (hdeg _ hWdeg)).trans_eq (max_self _))
  -- The Poincaré inequality in `L^{2s}`.
  have hH : 0 ≤ c * (1 + (s : ℝ) ^ 2) := by positivity
  have h3 : IsSumSq (C (K ^ s) * momentExpect M (gradSqNorm Q ^ s) -
      momentExpect M (centeredSqNorm M Q ^ s)) := by
    have := (isSumSq_C_mul (sub_nonneg.2 (pow_le_pow_left₀ hH hK s)) hWs).add
      (isSumSq_lpPoincare hc hone hpos hpoinc Q hQ)
    convert this using 1
    rw [map_sub]
    ring
  have e : ∑ k ∈ range (n + 1), C ((2 * K) ^ (k + 1)) * meanDerivSq M Q (k + 1) =
      C K * (2 * meanDerivSq M Q 1 + 2 * ∑ k ∈ range n, C ((2 * K) ^ (k + 1)) *
        meanDerivSq M (jac Q) (k + 1)) := by
    have hT : C K * (2 * ∑ k ∈ range n, C ((2 * K) ^ (k + 1)) *
        meanDerivSq M (jac Q) (k + 1)) =
        ∑ k ∈ range n, C ((2 * K) ^ (k + 1 + 1)) * meanDerivSq M Q (k + 1 + 1) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [meanDerivSq_jac]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [sum_range_succ', mul_add, hT, zero_add, pow_one, map_mul, map_ofNat]
    ring
  rw [e]
  have hKs : 0 ≤ K ^ s := pow_nonneg (hH.trans hK) s
  convert ((isSumSq_C_mul hKs h1).add (isSumSq_C_mul hKs h2)).add h3 using 1
  rw [mul_pow, ← map_pow]
  ring

/-- **The bound by induction on the degree**: if `c (1 + s²) ≤ K` whenever `1 ≤ s ≤ t`, then for
`n ≤ d`, polynomials `Qⱼ` of degree at most `n` (indexed by a type in a universe closed under
products with `ι`), and `s ≤ t`, `(∑_{k=1}^n (2K)^k ‖E ∇^k Q‖_F²)^s - E[‖Q - E Q‖^{2s}]` is a sum
of squares. -/
private theorem isSumSq_polyMoment_range [Fintype ι] {c K : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1)
    {d t : ℕ} (hK : ∀ s : ℕ, 1 ≤ s → s ≤ t → c * (1 + (s : ℝ) ^ 2) ≤ K)
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d * t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ d * t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2)) :
    ∀ n ≤ d, ∀ (κ : Type (max w u)) [Fintype κ] (Q : κ → MvPolynomial ι (MvPolynomial σ ℝ)),
      (∀ j, (Q j).totalDegree ≤ n) → ∀ s ≤ t,
      IsSumSq ((∑ k ∈ range n, C ((2 * K) ^ (k + 1)) * meanDerivSq M Q (k + 1)) ^ s -
        momentExpect M (centeredSqNorm M Q ^ s)) := by
  intro n
  induction n with
  | zero =>
    intro _ κ _ Q hQ s _
    have h0 : centeredSqNorm M Q = 0 := sum_eq_zero fun j _ ↦ by
      rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hQ j)), momentExpect_C_of_one hone,
        sub_self, zero_pow two_ne_zero]
    have hz : (0 : MvPolynomial ι (MvPolynomial σ ℝ)) ^ s = C (0 ^ s) := by
      rw [map_pow, map_zero]
    rw [h0, sum_range_zero, hz, momentExpect_C_of_one hone, sub_self]
    exact IsSumSq.zero
  | succ n ih =>
    intro hn κ _ Q hQ s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs1
    · exact isSumSq_pow_zero_sub hone _ _
    have hns := Nat.mul_le_mul hn hs
    exact isSumSq_polyMoment_succ hc hone (hK s hs1 hs) (fun p hp ↦ hpos p (hp.trans hns))
      (fun f hf ↦ hpoinc f (hf.trans hns)) Q hQ fun j hj ↦ ih (by omega) (κ × ι) (jac Q)
        (fun ji ↦ (totalDegree_jac_le hQ ji).trans_eq (Nat.add_sub_cancel n 1)) j (hj.trans hs)

/-- **Moments of polynomials**, with the universes of `ι` and `κ` named (for the induction along
`ULift`, with `K = 2 c t²`): `(∑_{k=1}^d (4 c t²)^k ‖E ∇^k P‖_F²)^t - E[‖P - E P‖^{2t}]` is a sum
of squares. -/
private theorem isSumSq_polyMoment_ulift [Fintype ι] {κ : Type w} [Fintype κ] {c : ℝ}
    (hc : 0 ≤ c) (hone : M 0 = 1) {d t : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d * t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ d * t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) (hP : ∀ j, (P j).totalDegree ≤ d) :
    IsSumSq ((∑ k ∈ Icc 1 d, C ((4 * c * (t : ℝ) ^ 2) ^ k) * meanDerivSq M P k) ^ t -
      momentExpect M (centeredSqNorm M P ^ t)) := by
  have hK : ∀ s : ℕ, 1 ≤ s → s ≤ t → c * (1 + (s : ℝ) ^ 2) ≤ 2 * c * (t : ℝ) ^ 2 := by
    intro s hs1 hst
    have h1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hs1)
    have h2 : (s : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg s) (by exact_mod_cast hst) 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc]
  have h := isSumSq_polyMoment_range hc hone hK hpos hpoinc d le_rfl (ULift.{u} κ)
    (fun j ↦ P j.down) (fun j ↦ hP j.down) t le_rfl
  have e1 : ∀ k, meanDerivSq M (fun j : ULift.{u} κ ↦ P j.down) k = meanDerivSq M P k :=
    fun k ↦ Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl
  have e2 : centeredSqNorm M (fun j : ULift.{u} κ ↦ P j.down) = centeredSqNorm M P :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl
  have e3 : ∑ k ∈ Icc 1 d, C ((4 * c * (t : ℝ) ^ 2) ^ k) * meanDerivSq M P k =
      ∑ k ∈ range d, C ((2 * (2 * c * (t : ℝ) ^ 2)) ^ (k + 1)) * meanDerivSq M P (k + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, show 4 * c * (t : ℝ) ^ 2 = 2 * (2 * c * (t : ℝ) ^ 2) by ring]
  simp only [e1, e2] at h
  rwa [e3]

end Induction

variable {ι σ κ : Type*} [Fintype ι] [Fintype κ] {M : (ι →₀ ℕ) → ℝ}

/-- **Moments of polynomials of Poincaré distributions**: for polynomials `Pⱼ` of degree at most
`d` in `x` with coefficients in `ℝ[a]`,
`(∑_{k=1}^d (4 c t²)^k ‖E ∇^k P‖_F²)^t - E[‖P - E P‖^{2t}]` is a sum of squares in `a`. -/
theorem isSumSq_polyMoment {c : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1) {d t : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d * t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ d * t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) (hP : ∀ j, (P j).totalDegree ≤ d) :
    IsSumSq ((∑ k ∈ Icc 1 d, C ((4 * c * (t : ℝ) ^ 2) ^ k) * meanDerivSq M P k) ^ t -
      momentExpect M (centeredSqNorm M P ^ t)) :=
  isSumSq_polyMoment_ulift hc hone hpos hpoinc P hP

/-! ### Sizes for a polynomial with indeterminate coefficients -/

/-- `∑_{k=1}^d K^k ‖E ∇^k p‖_F²` has degree at most `2`, for `p = ∑_{α ∈ A} p_α x^α`. -/
private theorem totalDegree_sum_meanDerivSq_genericPoly_le (A : Finset (ι →₀ ℕ)) (d : ℕ)
    (K : ℝ) : (∑ k ∈ Icc 1 d, C (K ^ k) *
      ∑ I : Fin k → ι, momentExpect M (iterPderiv I (genericPoly A)) ^ 2).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_C_mul_le _ _).trans
    (totalDegree_finsetSum_le fun I _ ↦ (totalDegree_pow_le_of_le 2 (totalDegree_momentExpect_le
      (totalDegree_coeff_iterPderiv_le I (totalDegree_coeff_genericPoly_le A)))).trans_eq
      (mul_one 2))

/-- `‖∑_{k=1}^d (4 c t²)^k ‖E ∇^k p‖_F²‖₁ ≤ (B |A|)² ∑_{k=1}^d (4 c n d² t²)^k` for
`p = ∑_{α ∈ A} p_α x^α` with every `|α| ≤ d`, when `|M β| ≤ B` for `|β| ≤ D` and `d ≤ D`,
`n = |ι|`. -/
private theorem coeffNorm1_sum_meanDerivSq_genericPoly_le {A : Finset (ι →₀ ℕ)} {d : ℕ}
    (hA : ∀ α ∈ A, α.degree ≤ d) {B : ℝ} {D : ℕ} (hB : ∀ β : ι →₀ ℕ, β.degree ≤ D → |M β| ≤ B)
    (hd : d ≤ D) {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    coeffNorm1 (∑ k ∈ Icc 1 d, C ((4 * c * (t : ℝ) ^ 2) ^ k) *
      ∑ I : Fin k → ι, momentExpect M (iterPderiv I (genericPoly A)) ^ 2) ≤
        (B * A.card) ^ 2 * ∑ k ∈ Icc 1 d, (4 * c * Fintype.card ι * d ^ 2 * (t : ℝ) ^ 2) ^ k := by
  have hp := totalDegree_genericPoly_le hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hE : ∀ {k : ℕ} (I : Fin k → ι),
      coeffNorm1 (momentExpect M (iterPderiv I (genericPoly A))) ≤ B * (d ^ k * A.card) :=
    fun I ↦ (coeffNorm1_momentExpect_le hB ((totalDegree_iterPderiv_le I hp).trans hd)).trans
      (mul_le_mul_of_nonneg_left ((iterCoeffNorm1_iterPderiv_le I hp).trans
        (mul_le_mul_of_nonneg_left (iterCoeffNorm1_genericPoly_le A) (by positivity))) hB0)
  calc _ ≤ ∑ k ∈ Icc 1 d, (4 * c * (t : ℝ) ^ 2) ^ k *
        ((Fintype.card ι : ℝ) ^ k * (B * (d ^ k * A.card)) ^ 2) := by
        refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
        rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((coeffNorm1_sum_le_card_mul _ _ fun I _ ↦
          coeffNorm1_pow_le_of_le (hE I) 2).trans_eq ?_) (by positivity)
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    _ = (B * A.card) ^ 2 * ∑ k ∈ Icc 1 d, (4 * c * Fintype.card ι * d ^ 2 * (t : ℝ) ^ 2) ^ k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring

namespace Derives

/-- **Moments of a polynomial with indeterminate coefficients** under a Poincaré distribution:
for `X` with moments `E[X^β] = M β`, `M 0 = 1`, positive on squares, and with the Poincaré
inequality `E[f²] - E[f]² ≤ c ∑ᵢ E[(∂ᵢ f)²]` for polynomials `f` of degree at most `d t`, and
`p = ∑_{α ∈ A} p_α x^α` (`SoS.genericPoly`) with every `|α| ≤ d` and indeterminates `p_α = X α`,
`E[(p - E p)^{2t}] ≤ (∑_{k=1}^d (4 c t²)^k ∑_{I : [k] → ι} (E ∂_I p)²)^t` (`SoS.iterPderiv`),
from no hypotheses, in degree `2t` and size
`(μ N)^{2t} (∑_{k=1}^d (4 c n d² t²)^k)^t + μ (N (1 + μ))^{2t}`, `μ = E[(1 + ‖X‖²)^{d t}]`,
`n = |ι|`, `N = |A|`.

No SoS source found; for the first bound, an SoS form of [AW15, Theorem 3.3] with
explicit constants; the bound for quadratic forms claimed in the proof of [BKRTV24, Lemma 9.7]
fails for large `t` (see the Tightness appendix). -/
theorem poly_moment_le_of_poincare {c : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1) {d t : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d * t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ d * t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {A : Finset (ι →₀ ℕ)} (hA : ∀ α ∈ A, α.degree ≤ d) :
    Derives (∅ : System (ι →₀ ℕ)) (2 * t) 0
      ((momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) * A.card) ^ (2 * t) *
          (∑ k ∈ Icc 1 d, (4 * c * Fintype.card ι * d ^ 2 * (t : ℝ) ^ 2) ^ k) ^ t +
        momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) *
          (A.card * (1 + momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)))) ^
            (2 * t))
      ((∑ k ∈ Icc 1 d, C ((4 * c * (t : ℝ) ^ 2) ^ k) *
          ∑ I : Fin k → ι, momentExpect M (iterPderiv I (genericPoly A)) ^ 2) ^ t -
        momentExpect M ((genericPoly A - C (momentExpect M (genericPoly A))) ^ (2 * t))) := by
  have hμ : ∀ β : ι →₀ ℕ, β.degree ≤ 2 * (d * t) →
      |M β| ≤ momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) :=
    fun β hβ ↦ abs_moment_le_momentExpect_one_add_sum_X_sq_pow hpos hβ
  have hsos := isSumSq_polyMoment hc hone hpos hpoinc (fun _ : Unit ↦ genericPoly A)
    fun _ ↦ totalDegree_genericPoly_le hA
  simp only [meanDerivSq, centeredSqNorm, Fintype.sum_unique, ← pow_mul] at hsos
  refine of_isSumSq ∅ hsos ((totalDegree_sub_le_of_le ((totalDegree_pow_le_of_le t
    (totalDegree_sum_meanDerivSq_genericPoly_le A d _)).trans_eq (mul_comm t 2))
    (totalDegree_momentExpect_genericPoly_sub_pow_le A (2 * t))).trans_eq (max_self _)) ?_
  have hY : coeffNorm1 ((∑ k ∈ Icc 1 d, C ((4 * c * (t : ℝ) ^ 2) ^ k) *
      ∑ I : Fin k → ι, momentExpect M (iterPderiv I (genericPoly A)) ^ 2) ^ t) ≤
      ((momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) * A.card) ^ 2 *
        ∑ k ∈ Icc 1 d, (4 * c * Fintype.card ι * d ^ 2 * (t : ℝ) ^ 2) ^ k) ^ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · exact coeffNorm1_pow_le_of_le (coeffNorm1_sum_meanDerivSq_genericPoly_le hA hμ
        (by nlinarith) hc t) t
  refine (coeffNorm1_sub_le_of_le hY
    (coeffNorm1_momentExpect_genericPoly_sub_pow_le hA hμ (le_of_eq (by ring)))).trans_eq ?_
  rw [mul_pow, ← pow_mul]

end Derives

end SoS
