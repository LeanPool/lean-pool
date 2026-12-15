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

public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance.Hybrid
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami

/-!
# The invariance principle for moments

Let `X` and `Y` have independent coordinates `Xᵢ`, `Yᵢ` (`i ∈ ι`, `n = |ι|`) with moments
`E[Xᵢ^k] = mX i k` and `E[Yᵢ^k] = mY i k` (`SoS.indepExpect`), normalized (`m i 0 = 1`,
`m i 1 = 0`, `m i 2 = 1`), positive up to degree `t ≥ 2` (`SoS.IsPosMoment`), with
`m i (2t) ≤ L^{2t}` and `|mY i r - mX i r| ≤ Γᵣ` for `3 ≤ r ≤ 2t`. For the multilinear
`f(x) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} xᵢ`, `d ≥ 1`, with indeterminates `f̂_S = X S`, let
`N = ∑_{|S| ≤ d} f̂_S²`, `I = ∑_{|S| ≤ d} |S| f̂_S²`, and `Infᵢ = ∑_{S ∋ i, |S| ≤ d} f̂_S²`; let
`R = √(2(2t - 1)L²)`, `α = ½ C(2t, 3) Γ₃ R^{2td-3}`, `β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`,
`θ > 0`, `K = ∑_{k ≤ d} C(n, k)`, and `P_X = ∏ᵢ ∑_{k ≤ t} mX i (2k)`, `P_Y` alike.

* **The invariance principle for moments** (`SoS.Derives.moment_invariance`):
  `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + α θ I N^{t-1} + (β + α θ⁻¹) (∑ᵢ Infᵢ²) N^{t-2}`: from no
  hypotheses (`q = 0`), in degree `2t` and size `n K^t (α (θ + θ⁻¹) + β) + K^{2t} (P_X + P_Y)`.
* **Matching third moments** (`SoS.Derives.moment_invariance_of_third_moment_eq`): if moreover
  `mX i 3 = mY i 3`, then `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + β (∑ᵢ Infᵢ²) N^{t-2}`: from no
  hypotheses, in degree `2t` and size `n K^t β + K^{2t} (P_X + P_Y)`.
* **Signs against Gaussians** (`SoS.Derives.moment_invariance_sign_gaussian`): for uniform signs
  `X` and standard Gaussians `Y`, `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + C_{t,d} (∑ᵢ Infᵢ²) N^{t-2}` with
  `C_{t,d} = ∑_{2 ≤ k ≤ t} C(2t, 2k) ((2k - 1)!! - 1) (2t - 1)^{td-k}`: from no hypotheses, in
  degree `2t` and size `n K^t C_{t,d} + K^{2t} ((t + 1)^n + (∑_{k ≤ t} (2k - 1)!!)^n)`. On the
  hypercube (`SoS.Derives.moment_invariance_cube_gaussian`):
  `E_g f(g)^{2t} ≤ E_x f(x)^{2t} + C_{t,d} (∑ᵢ Infᵢ²) N^{t-2}` for `f = ∑_{|S| ≤ d} f̂_S χ_S`,
  `E_x` the average over the `2^n` points of `ι → Bool`, and `E_g` the Gaussian expectation
  (`SoS.Gaussian.expect`), in the same degree and size. As `C_{2,d} = 2 · 9^{d-1}`, at `t = 2`
  this is the bound of `SoS.Derives.fourth_moment_invariance`.

The hypotheses are symmetric in `X` and `Y`, so exchanging them gives the reverse bounds. At real
coefficients with `Infᵢ ≤ τ N` for all `i`, `θ = √τ` and `I ≤ d N` give
`|E[f(Y)^{2t}] - E[f(X)^{2t}]| ≤ d (2 α √τ + β τ) N^t`.

**Proof sketch.** Every hybrid law, taking each coordinate from `X` or from `Y`, satisfies the
product Bonami bound for `t` functions with constant `c = R² = 2(2t - 1)L²`
(`SoS.bonamiBound_of_moment_le`), and `c ≥ 1`, as `1 = m i 2 ≤ L²` by the log-convexity of the
even moments (`SoS.IsPosMoment.le_pow_of_le`). The general forms
`SoS.MomentInvariance.derives_of_bonamiBound` and
`SoS.MomentInvariance.derives_of_bonamiBound_of_third_moment_eq` then apply, by replacing the
coordinates one at a time. For signs against Gaussians, the odd moments vanish and
`m i (2k) ≤ (2k - 1)!!`, so `c = 2t - 1` (`SoS.bonamiBound_of_moment_le_gaussian`, `L = 1`); the
discrepancies are `Γ_{2k} = (2k - 1)!! - 1` and `Γ_{2k+1} = 0`, so `β = C_{t,d}`. The hypercube
average is the expectation with the moments of uniform signs, and `E_g` that with the Gaussian
moments.

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  invariance and optimality*][MOO10]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

variable {ι : Type*} [Fintype ι]

namespace MomentInvariance

/-- Every hybrid of two normalized laws with `m i (2t) ≤ L^{2t}` satisfies the product Bonami
bound with `c = 2(2t - 1)L²`. -/
private theorem bonamiBound_hybrid {mX mY : ι → ℕ → ℝ} {t : ℕ} {L : ℝ} (hX0 : ∀ i, mX i 0 = 1)
    (hX1 : ∀ i, mX i 1 = 0) (hY0 : ∀ i, mY i 0 = 1) (hY1 : ∀ i, mY i 1 = 0)
    (hposX : ∀ i, IsPosMoment (mX i) t) (hposY : ∀ i, IsPosMoment (mY i) t)
    (hleX : ∀ i, mX i (2 * t) ≤ L ^ (2 * t)) (hleY : ∀ i, mY i (2 * t) ≤ L ^ (2 * t))
    (μ : ι → ℕ → ℝ) (hμ : ∀ i, μ i = mX i ∨ μ i = mY i) :
    BonamiBound (Finset ι) μ t (2 * (2 * t - 1) * L ^ 2) := by
  have h : ∀ i, μ i 0 = 1 ∧ μ i 1 = 0 ∧ IsPosMoment (μ i) t ∧ μ i (2 * t) ≤ L ^ (2 * t) :=
    fun i ↦ by
      rcases hμ i with h | h <;> rw [h]
      exacts [⟨hX0 i, hX1 i, hposX i, hleX i⟩, ⟨hY0 i, hY1 i, hposY i, hleY i⟩]
  exact bonamiBound_of_moment_le (fun i ↦ (h i).1) (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2.1)
    fun i ↦ (h i).2.2.2

/-- `1 ≤ 2(2t - 1)L²` for `t ≥ 1` when a law positive up to degree `t` has `m 0 = m 2 = 1` and
`m(2t) ≤ L^{2t}`. -/
private theorem one_le_of_moment_le {m : ℕ → ℝ} {t : ℕ} {L : ℝ} (h0 : m 0 = 1) (h2 : m 2 = 1)
    (hpos : IsPosMoment m t) (hle : m (2 * t) ≤ L ^ (2 * t)) (ht : 1 ≤ t) :
    1 ≤ 2 * (2 * t - 1) * L ^ 2 := by
  have hL := hpos.le_pow_of_le h0 hle ht
  rw [mul_one, h2] at hL
  have ht' : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  nlinarith [sq_nonneg L]

/-- `∑_{4 ≤ r ≤ 2t} g r = ∑_{2 ≤ k ≤ t} g (2k)` for `g` vanishing at odd `r`. -/
private theorem sum_Icc_four_eq {g : ℕ → ℝ} (t : ℕ) (hg : ∀ r, ¬Even r → g r = 0) :
    ∑ r ∈ Icc 4 (2 * t), g r = ∑ k ∈ Icc 2 t, g (2 * k) := by
  calc ∑ r ∈ Icc 4 (2 * t), g r = ∑ r ∈ (Icc 2 t).image (2 * ·), g r := by
        refine (sum_subset (fun r hr ↦ ?_) fun r hr hr' ↦ hg r fun ⟨k, hk⟩ ↦ hr' ?_).symm
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 hr
          rw [mem_Icc] at hk ⊢
          omega
        · rw [mem_Icc] at hr
          exact mem_image.2 ⟨k, mem_Icc.2 (by omega), by omega⟩
    _ = ∑ k ∈ Icc 2 t, g (2 * k) := sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left two_pos h

/-- The constant for signs against Gaussians: with `Γᵣ = (r - 1)!! - 1` for even `r` and `0` for
odd `r`, `∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ √(2t - 1)^{2td-r} = C_{t,d}`. -/
private theorem sum_sign_gaussian (t d : ℕ) :
    ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * (if Even r then ((r - 1)‼ : ℝ) - 1 else 0) *
        √(2 * t - 1) ^ (2 * t * d - r) =
      ∑ k ∈ Icc 2 t, ((2 * t).choose (2 * k) : ℝ) * (((2 * k - 1)‼ : ℝ) - 1) *
        (2 * t - 1) ^ (t * d - k) := by
  rw [sum_Icc_four_eq t fun r hr ↦ by rw [ite_eq_right hr, mul_zero, zero_mul]]
  refine sum_congr rfl fun k hk ↦ ?_
  have ht : (2 : ℝ) ≤ t := by exact_mod_cast (mem_Icc.1 hk).1.trans (mem_Icc.1 hk).2
  rw [ite_eq_left (even_two_mul k), show 2 * t * d - 2 * k = 2 * (t * d - k) by
    rw [mul_assoc, mul_tsub], pow_mul, Real.sq_sqrt (by linarith)]

/-- The laws of uniform signs and of standard Gaussians: normalized, positive up to every degree,
with vanishing odd moments and `m (2k) ≤ (2k - 1)!!`. -/
private theorem sign_or_gaussian {μ : ℕ → ℝ} (t : ℕ)
    (hμ : μ = (fun k ↦ if Even k then 1 else 0) ∨ μ = Gaussian.moment1) :
    μ 0 = 1 ∧ IsPosMoment μ t ∧ (∀ k, 2 * k + 1 ≤ 2 * t → μ (2 * k + 1) = 0) ∧
      ∀ k, k ≤ t → μ (2 * k) ≤ (2 * k - 1)‼ * 1 ^ (2 * k) := by
  rcases hμ with rfl | rfl
  · refine ⟨by simp, isPosMoment_sign t, fun k _ ↦ by simp, fun k _ ↦ ?_⟩
    beta_reduce
    rw [ite_eq_left (even_two_mul k), one_pow, mul_one]
    exact Nat.one_le_cast.2 (Nat.doubleFactorial_pos _)
  · exact ⟨Gaussian.moment1_zero, Gaussian.isPosMoment_moment1 t,
      fun k _ ↦ by simp [Gaussian.moment1], fun k _ ↦ by simp [Gaussian.moment1]⟩

/-- The hypercube average of `f(x)^N` for `f = ∑_{S ∈ L} f̂_S χ_S` is the expectation of
`(∑_{S ∈ L} f̂_S ∏_{i ∈ S} xᵢ)^N` with the moments of uniform signs. -/
private theorem cube_average_eq [DecidableEq ι] (L : Finset (Finset ι)) (N : ℕ) :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, (∑ S ∈ L, C (Cube.chi S x) * X S) ^ N =
      indepExpect (fun _ k ↦ if Even k then 1 else 0)
        ((∑ S ∈ L, C (X S) * ∏ i ∈ S, X i : MvPolynomial ι (MvPolynomial (Finset ι) ℝ)) ^ N) := by
  have hx : ∀ x : ι → Bool, (∑ S ∈ L, C (Cube.chi S x) * X S : MvPolynomial (Finset ι) ℝ) ^ N =
      ((∑ S ∈ L, C (X S) * ∏ i ∈ S, X i) ^ N).eval₂ (RingHom.id _)
        fun i ↦ C (Cube.sgn (x i)) := fun x ↦ by
    simp [eval₂_sum, eval₂_prod, Cube.chi, mul_comm]
  simp_rw [hx]
  exact Khintchine.sum_eval₂_sgn _

end MomentInvariance

namespace Derives

open MomentInvariance

/-- **The invariance principle for moments**: let the coordinates of `X` and `Y` be independent,
with moments `mX i`, `mY i` normalized (`m i 0 = 1`, `m i 1 = 0`, `m i 2 = 1`), positive up to
degree `t ≥ 2`, with `m i (2t) ≤ L^{2t}` and `|mY i r - mX i r| ≤ Γᵣ` for `3 ≤ r ≤ 2t`. For the
multilinear `f(x) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} xᵢ`, `d ≥ 1`, with indeterminates `f̂_S = X S`,
`N = ∑_{|S| ≤ d} f̂_S²`, `I = ∑_{|S| ≤ d} |S| f̂_S²`, and `Infᵢ = ∑_{S ∋ i, |S| ≤ d} f̂_S²`, and for
`R = √(2(2t - 1)L²)`, `α = ½ C(2t, 3) Γ₃ R^{2td-3}`, `β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`, and
`θ > 0`, `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + α θ I N^{t-1} + (β + α θ⁻¹) (∑ᵢ Infᵢ²) N^{t-2}`: from no
hypotheses, in degree `2t` and size `n K^t (α (θ + θ⁻¹) + β) + K^{2t} (P_X + P_Y)`, with
`n = |ι|`, `K = ∑_{k ≤ d} C(n, k)`, and `P_X = ∏ᵢ ∑_{k ≤ t} mX i (2k)`, `P_Y` alike.

Extends the lower bound of [OZ13, Theorem 7.1] (linear forms, signs against Gaussians, under `∑ᵢ aᵢ²
≤ 1`, with error `∑ᵢ aᵢ⁴` times a factor depending on the moment, in degree `4t`): degree `d`,
product laws with matching low moments, explicit constants, from no hypotheses, in degree `2t`. It
is an SoS form, for moments, of the invariance principle [MOO10, Theorem 3.18]. -/
theorem moment_invariance [DecidableEq ι] {mX mY : ι → ℕ → ℝ} {Γ : ℕ → ℝ} {t d : ℕ} {L θ : ℝ}
    (hX0 : ∀ i, mX i 0 = 1) (hX1 : ∀ i, mX i 1 = 0) (hX2 : ∀ i, mX i 2 = 1)
    (hY0 : ∀ i, mY i 0 = 1) (hY1 : ∀ i, mY i 1 = 0) (hY2 : ∀ i, mY i 2 = 1)
    (hposX : ∀ i, IsPosMoment (mX i) t) (hposY : ∀ i, IsPosMoment (mY i) t)
    (hleX : ∀ i, mX i (2 * t) ≤ L ^ (2 * t)) (hleY : ∀ i, mY i (2 * t) ≤ L ^ (2 * t))
    (hΓ : ∀ i r, 3 ≤ r → r ≤ 2 * t → |mY i r - mX i r| ≤ Γ r) (ht : 2 ≤ t) (hd : 1 ≤ d)
    (hθ : 0 < θ) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (Fintype.card ι * (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ t *
          (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - 3) *
              (θ + θ⁻¹) +
            ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r *
              √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - r)) +
        (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ (2 * t) *
          (∏ i, ∑ k ∈ range (t + 1), mX i (2 * k) + ∏ i, ∑ k ∈ range (t + 1), mY i (2 * k)))
      (indepExpect mX ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) +
        C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - 3) * θ) *
          (∑ S with S.card ≤ d, C (S.card : ℝ) * X S ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 1) +
        C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r *
              √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - r) +
            ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - 3) *
              θ⁻¹) *
          (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 2) -
        indepExpect mY ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- No coordinates: both laws agree, and `I = ∑ᵢ Infᵢ² = 0`.
    obtain rfl : mY = mX := Subsingleton.elim _ _
    have hI : (∑ S with S.card ≤ d, C (S.card : ℝ) * X S ^ 2 : MvPolynomial (Finset ι) ℝ) = 0 :=
      sum_eq_zero fun S _ ↦ by
        rw [S.eq_empty_of_isEmpty, card_empty, Nat.cast_zero, map_zero, zero_mul]
    refine (Derives.zero _ _ _ ?_).congr ?_
    · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_add, univ_eq_empty,
        prod_empty]
      positivity
    · rw [hI]
      simp
  · exact derives_of_bonamiBound hX0 hY0 (fun i ↦ (hX1 i).trans (hY1 i).symm)
      (fun i ↦ (hX2 i).trans (hY2 i).symm) hposX hposY hΓ
      (one_le_of_moment_le (hX0 i₀) (hX2 i₀) (hposX i₀) (hleX i₀) (by omega))
      (bonamiBound_hybrid hX0 hX1 hY0 hY1 hposX hposY hleX hleY) ht hd hθ

/-- **The invariance principle for moments with matching third moments**: if moreover
`mX i 3 = mY i 3`, then with `f`, `N`, `Infᵢ`, `β`, `n`, `K`, `P_X`, and `P_Y` as in
`SoS.Derives.moment_invariance`, `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + β (∑ᵢ Infᵢ²) N^{t-2}`, from no
hypotheses, in degree `2t` and size `n K^t β + K^{2t} (P_X + P_Y)`; the discrepancies need only
`|mY i r - mX i r| ≤ Γᵣ` for `4 ≤ r ≤ 2t`.

Extends the lower bound of [OZ13, Theorem 7.1] (linear forms, signs against Gaussians, under `∑ᵢ aᵢ²
≤ 1`, with error `∑ᵢ aᵢ⁴` times a factor depending on the moment, in degree `4t`): degree `d`,
product laws with matching low moments, explicit constants, from no hypotheses, in degree `2t`. It
is an SoS form, for moments, of the invariance principle [MOO10, Theorem 3.18]. -/
theorem moment_invariance_of_third_moment_eq [DecidableEq ι] {mX mY : ι → ℕ → ℝ} {Γ : ℕ → ℝ}
    {t d : ℕ} {L : ℝ} (hX0 : ∀ i, mX i 0 = 1) (hX1 : ∀ i, mX i 1 = 0) (hX2 : ∀ i, mX i 2 = 1)
    (hY0 : ∀ i, mY i 0 = 1) (hY1 : ∀ i, mY i 1 = 0) (hY2 : ∀ i, mY i 2 = 1)
    (h3 : ∀ i, mX i 3 = mY i 3) (hposX : ∀ i, IsPosMoment (mX i) t)
    (hposY : ∀ i, IsPosMoment (mY i) t) (hleX : ∀ i, mX i (2 * t) ≤ L ^ (2 * t))
    (hleY : ∀ i, mY i (2 * t) ≤ L ^ (2 * t))
    (hΓ : ∀ i r, 4 ≤ r → r ≤ 2 * t → |mY i r - mX i r| ≤ Γ r) (ht : 2 ≤ t) (hd : 1 ≤ d) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (Fintype.card ι * (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ t *
          ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r *
            √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - r) +
        (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ (2 * t) *
          (∏ i, ∑ k ∈ range (t + 1), mX i (2 * k) + ∏ i, ∑ k ∈ range (t + 1), mY i (2 * k)))
      (indepExpect mX ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) +
        C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r *
            √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - r)) *
          (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 2) -
        indepExpect mY ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  have hβ : ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Function.update Γ 3 0 r *
      √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - r) = ∑ r ∈ Icc 4 (2 * t),
        ((2 * t).choose r : ℝ) * Γ r * √(2 * (2 * t - 1) * L ^ 2) ^ (2 * t * d - r) :=
    sum_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (by linarith [(mem_Icc.1 hr).1] : r ≠ 3)]
  have h := moment_invariance hX0 hX1 hX2 hY0 hY1 hY2 hposX hposY hleX hleY
    (Γ := Function.update Γ 3 0) (θ := 1) (fun i r hr hr' ↦ ?_) ht hd one_pos
  · simp only [Function.update_self, mul_zero, zero_mul, map_zero, add_zero, zero_add, hβ] at h
    exact h
  · rcases eq_or_lt_of_le hr with rfl | hr
    · rw [Function.update_self, h3, sub_self, abs_zero]
    · rw [Function.update_of_ne (by omega)]
      exact hΓ i r hr hr'

/-- **The invariance principle for moments, signs against Gaussians**: for independent uniform
signs `X` (moments `1` and `0`) and standard Gaussians `Y` (`SoS.Gaussian.moment1`), and the
multilinear `f(x) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} xᵢ`, `d ≥ 1`, with indeterminates `f̂_S = X S`,
`N = ∑_{|S| ≤ d} f̂_S²`, and `Infᵢ = ∑_{S ∋ i, |S| ≤ d} f̂_S²`,
`E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + C_{t,d} (∑ᵢ Infᵢ²) N^{t-2}` for `t ≥ 2` and
`C_{t,d} = ∑_{2 ≤ k ≤ t} C(2t, 2k) ((2k - 1)!! - 1) (2t - 1)^{td-k}`: from no hypotheses, in
degree `2t` and size `n K^t C_{t,d} + K^{2t} ((t + 1)^n + (∑_{k ≤ t} (2k - 1)!!)^n)`, with
`n = |ι|` and `K = ∑_{k ≤ d} C(n, k)`.

Extends the lower bound of [OZ13, Theorem 7.1] (linear forms, signs against Gaussians, under `∑ᵢ aᵢ²
≤ 1`, with error `∑ᵢ aᵢ⁴` times a factor depending on the moment, in degree `4t`): degree `d`,
product laws with matching low moments, explicit constants, from no hypotheses, in degree `2t`. It
is an SoS form, for moments, of the invariance principle [MOO10, Theorem 3.18]. -/
theorem moment_invariance_sign_gaussian [DecidableEq ι] {t d : ℕ} (ht : 2 ≤ t) (hd : 1 ≤ d) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (Fintype.card ι * (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ t *
          ∑ k ∈ Icc 2 t, ((2 * t).choose (2 * k) : ℝ) * (((2 * k - 1)‼ : ℝ) - 1) *
            (2 * t - 1) ^ (t * d - k) +
        (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ (2 * t) *
          (((t : ℝ) + 1) ^ Fintype.card ι +
            (∑ k ∈ range (t + 1), ((2 * k - 1)‼ : ℝ)) ^ Fintype.card ι))
      (indepExpect (fun _ k ↦ if Even k then 1 else 0)
          ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) +
        C (∑ k ∈ Icc 2 t, ((2 * t).choose (2 * k) : ℝ) * (((2 * k - 1)‼ : ℝ) - 1) *
            (2 * t - 1) ^ (t * d - k)) *
          (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 2) -
        indepExpect (fun _ ↦ Gaussian.moment1)
          ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  have hB : ∀ μ : ι → ℕ → ℝ,
      (∀ i, μ i = (fun k ↦ if Even k then 1 else 0) ∨ μ i = Gaussian.moment1) →
        BonamiBound (Finset ι) μ t (2 * t - 1) := fun μ hμ ↦ by
    have h := bonamiBound_of_moment_le_gaussian (σ := Finset ι) (L := 1)
      (fun i ↦ (sign_or_gaussian t (hμ i)).1) (fun i ↦ (sign_or_gaussian t (hμ i)).2.1)
      (fun i ↦ (sign_or_gaussian t (hμ i)).2.2.1) fun i ↦ (sign_or_gaussian t (hμ i)).2.2.2
    rwa [one_pow, mul_one] at h
  have h := derives_of_bonamiBound_of_third_moment_eq (mX := fun _ k ↦ if Even k then 1 else 0)
    (mY := fun _ ↦ Gaussian.moment1) (Γ := fun r ↦ if Even r then ((r - 1)‼ : ℝ) - 1 else 0)
    (fun _ ↦ by simp) (fun _ ↦ Gaussian.moment1_zero) (fun _ ↦ by simp [Gaussian.moment1])
    (fun _ ↦ by simp [Gaussian.moment1]) (fun _ ↦ by simp [Gaussian.moment1, Nat.even_iff])
    (fun _ ↦ isPosMoment_sign t) (fun _ ↦ Gaussian.isPosMoment_moment1 t) (fun i r _ _ ↦ ?_)
    ?_ hB ht hd
  · have hX : ∏ _i : ι, ∑ k ∈ range (t + 1), (if Even (2 * k) then (1 : ℝ) else 0) =
        ((t : ℝ) + 1) ^ Fintype.card ι := by
      simp
    have hY : ∏ _i : ι, ∑ k ∈ range (t + 1), Gaussian.moment1 (2 * k) =
        (∑ k ∈ range (t + 1), ((2 * k - 1)‼ : ℝ)) ^ Fintype.card ι := by
      simp [Gaussian.moment1]
    rwa [sum_sign_gaussian, hX, hY] at h
  · unfold Gaussian.moment1
    split_ifs
    · exact (abs_of_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 (Nat.doubleFactorial_pos _)))).le
    · simp
  · have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith

/-- **The invariance principle for moments on the hypercube**: for a function
`f = ∑_{|S| ≤ d} f̂_S χ_S` of degree at most `d ≥ 1` on the cube `ι → Bool`, with indeterminate
coefficients `f̂_S = X S`, and the same multilinear polynomial
`f(g) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} gᵢ` on Gaussian space,
`E_g f(g)^{2t} ≤ E_x f(x)^{2t} + C_{t,d} (∑ᵢ Infᵢ[f]²) N^{t-2}` for `t ≥ 2`, `E_x` the average
over the `2^n` points, `N = ∑_{|S| ≤ d} f̂_S²`, `Infᵢ[f] = ∑_{S ∋ i} f̂_S²`, and `C_{t,d}` as in
`SoS.Derives.moment_invariance_sign_gaussian`: from no hypotheses, in degree `2t` and the same
size. At `t = 2`, `C_{2,d} = 2 · 9^{d-1}`.

Extends the lower bound of [OZ13, Theorem 7.1] (linear forms, signs against Gaussians, under `∑ᵢ aᵢ²
≤ 1`, with error `∑ᵢ aᵢ⁴` times a factor depending on the moment, in degree `4t`): degree `d`,
product laws with matching low moments, explicit constants, from no hypotheses, in degree `2t`. It
is an SoS form, for moments, of the invariance principle [MOO10, Theorem 3.18]. -/
theorem moment_invariance_cube_gaussian [DecidableEq ι] {t d : ℕ} (ht : 2 ≤ t) (hd : 1 ≤ d) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (Fintype.card ι * (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ t *
          ∑ k ∈ Icc 2 t, ((2 * t).choose (2 * k) : ℝ) * (((2 * k - 1)‼ : ℝ) - 1) *
            (2 * t - 1) ^ (t * d - k) +
        (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ (2 * t) *
          (((t : ℝ) + 1) ^ Fintype.card ι +
            (∑ k ∈ range (t + 1), ((2 * k - 1)‼ : ℝ)) ^ Fintype.card ι))
      (C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ x : ι → Bool, (∑ S with S.card ≤ d, C (Cube.chi S x) * X S) ^ (2 * t) +
        C (∑ k ∈ Icc 2 t, ((2 * t).choose (2 * k) : ℝ) * (((2 * k - 1)‼ : ℝ) - 1) *
            (2 * t - 1) ^ (t * d - k)) *
          (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 2) -
        Gaussian.expect
          ((∑ S with S.card ≤ d, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  rw [cube_average_eq, Gaussian.expect_eq_indepExpect]
  exact moment_invariance_sign_gaussian ht hd

end Derives

end SoS
