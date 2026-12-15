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
# Power means and the almost triangle inequality

The inequality is stated as a weighted power mean: for weights `wᵢ ≥ 0` with `W = ∑ᵢ wᵢ` and
`t ≥ 1`,

  `(∑ᵢ wᵢ yᵢ)^{2t} ≤ W^{2t-1} ∑ᵢ wᵢ yᵢ^{2t}`,

in degree `2t` and size `2 W^{2t}`, from no hypotheses (`SoS.Derives.pow_mean`). This is Jensen's
inequality for `y ↦ y^{2t}` and the probability weights `wᵢ / W`. Special cases:

* `wᵢ = 1`: `(∑ᵢ yᵢ)^{2t} ≤ r^{2t-1} ∑ᵢ yᵢ^{2t}` for `r` terms, size `2 r^{2t}`
  (`SoS.Derives.almost_triangle`).
* the weighted almost triangle inequality, at the points `yᵢ = xᵢ / wᵢ` for weights `wᵢ > 0` with
  `∑ᵢ wᵢ = 1`: `(∑ᵢ xᵢ)^{2t} ≤ ∑ᵢ wᵢ^{1-2t} xᵢ^{2t}`, size `2 ∑ᵢ wᵢ^{1-2t}`
  (`SoS.Derives.almost_triangle_weighted`). Two terms with `w = (1/(1+δ), δ/(1+δ))` give
  `(x + y)^{2t} ≤ (1 + δ)^{2t-1} x^{2t} + (1 + 1/δ)^{2t-1} y^{2t}`, and `wᵢ = 1/r` gives the
  previous case.

For squares the exponent can be any `p ≥ 1`, odd included:
`(∑ᵢ wᵢ yᵢ²)^p ≤ W^{p-1} ∑ᵢ wᵢ yᵢ^{2p}`, in degree `2p` and size `2 W^p`
(`SoS.Derives.pow_mean_sq`); its case `wᵢ = 1` is `(∑ᵢ yᵢ²)^p ≤ r^{p-1} ∑ᵢ yᵢ^{2p}`, size
`2 r^p`. Together, `pow_mean` and `pow_mean_sq` compare any power means `M_r ≤ M_{rp}` with `p`
an integer: `pow_mean` for even `p` at any points, `pow_mean_sq` for even `r` at the points
`y^{r/2}`.

The facts are stated over indeterminates, from the empty system, and used by substitution
(`SoS.Derives.subst`) into any system (`SoS.Derives.of_subset`).

**Proof.** With `S = ∑ᵢ wᵢ yᵢ` and `P_m = ∑ᵢ wᵢ yᵢ^m`, by induction on `t`:

  `W^{2t+1} P_{2t+2} - S^{2t+2} = W^{2t} (W P_{2t+2} - P₂ P_{2t}) + W P₂ (W^{2t-1} P_{2t} - S^{2t})
    + S^{2t} (W P₂ - S²)`.

The last factor is Lagrange's identity. The first is Chebyshev's sum inequality,
`2 (W ∑ᵢ wᵢ aᵢ bᵢ - (∑ᵢ wᵢ aᵢ)(∑ᵢ wᵢ bᵢ)) = ∑ᵢ ∑ⱼ wᵢ wⱼ (aᵢ - aⱼ)(bᵢ - bⱼ)`
(`Finset.two_mul_chebyshev`), for `aᵢ = yᵢ²`, `bᵢ = yᵢ^{2t}`; each `(u - v)(u^t - v^t)` with
`u = yᵢ²`, `v = yⱼ²` is `(u - v)² ∑_{a + b = t - 1} u^a v^b`, a sum of squares, so the induction
works for every `t`. For squares, with `S = ∑ᵢ wᵢ yᵢ²` and `P_m = ∑ᵢ wᵢ yᵢ^{2m}`, the same step is
`W^p P_{p+1} - S^{p+1} = W^{p-1} (W P_{p+1} - S P_p) + S (W^{p-1} P_p - S^p)`, with `aᵢ = yᵢ²`,
`bᵢ = yᵢ^{2p}`.

## References

* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
* [P. E. Frenkel and P. Horváth, *Minkowski's inequality and sums of squares*][FH14]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

/-! ### Chebyshev's sum inequality -/

/-- `(x² - y²)((x²)^m - (y²)^m) = ∑_{a < m} ((x² - y²) x^a y^{m-1-a})²` is a sum of squares. -/
theorem isSumSq_sq_sub_mul_pow_sub {R : Type*} [CommRing R] (x y : R) (m : ℕ) :
    IsSumSq ((x ^ 2 - y ^ 2) * ((x ^ 2) ^ m - (y ^ 2) ^ m)) := by
  have key : ∀ i ∈ range m, ((x ^ 2 - y ^ 2) * x ^ i * y ^ (m - 1 - i)) ^ 2 =
      (x ^ 2) ^ i * (y ^ 2) ^ (m - 1 - i) * (x ^ 2 - y ^ 2) ^ 2 := fun i _ ↦ by ring
  rw [← geom_sum₂_mul (x ^ 2) (y ^ 2) m, show ∀ A B : R, B * (A * B) = A * B ^ 2 from
    fun A B ↦ by ring, sum_mul, ← sum_congr rfl key]
  exact IsSumSq.sum_sq _ _

/-- **Chebyshev's sum inequality**, with weights `wᵢ ≥ 0`: if every `(aᵢ - aⱼ)(bᵢ - bⱼ)` is a
sum of squares, so is `W ∑ᵢ wᵢ aᵢ bᵢ - (∑ᵢ wᵢ aᵢ)(∑ᵢ wᵢ bᵢ)`, `W = ∑ᵢ wᵢ`. -/
theorem isSumSq_chebyshev {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (a b : ι → MvPolynomial σ ℝ) (hab : ∀ i ∈ s, ∀ j ∈ s, IsSumSq ((a i - a j) * (b i - b j))) :
    IsSumSq (C (∑ i ∈ s, w i) * ∑ i ∈ s, C (w i) * (a i * b i) -
      (∑ i ∈ s, C (w i) * a i) * ∑ i ∈ s, C (w i) * b i) := by
  have h : 2 * (C (∑ i ∈ s, w i) * ∑ i ∈ s, C (w i) * (a i * b i) -
      (∑ i ∈ s, C (w i) * a i) * ∑ i ∈ s, C (w i) * b i) =
      ∑ i ∈ s, ∑ j ∈ s, C (w i) * C (w j) * ((a i - a j) * (b i - b j)) := by
    rw [map_sum]
    exact two_mul_chebyshev s (fun i ↦ C (w i)) a b
  have e : C (∑ i ∈ s, w i) * ∑ i ∈ s, C (w i) * (a i * b i) -
      (∑ i ∈ s, C (w i) * a i) * ∑ i ∈ s, C (w i) * b i =
      C (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, C (w i) * C (w j) * ((a i - a j) * (b i - b j)) := by
    rw [← h, ← mul_assoc, C_half_mul_two, one_mul]
  rw [e]
  exact (isSumSq_C (by norm_num)).mul (IsSumSq.sum fun i hi ↦ IsSumSq.sum fun j hj ↦
    ((isSumSq_C (hw i hi)).mul (isSumSq_C (hw j hj))).mul (hab i hi j hj))

/-! ### The weighted power mean -/

/-- The induction of the power mean, for abstract `V = W`, `S`, `P_m`. -/
private theorem isSumSq_pow_mean_of {V S : MvPolynomial σ ℝ} {P : ℕ → MvPolynomial σ ℝ}
    (hV : IsSumSq V) (hP : IsSumSq (P 2)) (hL : IsSumSq (V * P 2 - S ^ 2))
    (hC : ∀ n, IsSumSq (V * P (2 * n + 4) - P 2 * P (2 * n + 2))) (m : ℕ) :
    IsSumSq (V ^ (2 * m + 1) * P (2 * m + 2) - S ^ (2 * m + 2)) := by
  induction m with
  | zero => simpa using hL
  | succ n ih =>
    have e : V ^ (2 * (n + 1) + 1) * P (2 * (n + 1) + 2) - S ^ (2 * (n + 1) + 2) =
        V ^ (2 * n + 2) * (V * P (2 * n + 4) - P 2 * P (2 * n + 2)) +
        V * P 2 * (V ^ (2 * n + 1) * P (2 * n + 2) - S ^ (2 * n + 2)) +
        S ^ (2 * n + 2) * (V * P 2 - S ^ 2) := by
      rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
      ring
    have hsq : ∀ Y : MvPolynomial σ ℝ, IsSumSq (Y ^ (2 * n + 2)) := fun Y ↦ by
      rw [show 2 * n + 2 = (n + 1) * 2 by ring, pow_mul]
      exact IsSumSq.sq _
    rw [e]
    exact (((hsq V).mul (hC n)).add ((hV.mul hP).mul ih)).add ((hsq S).mul hL)

/-- **The weighted power mean** `(∑ᵢ wᵢ fᵢ)^{2t} ≤ W^{2t-1} ∑ᵢ wᵢ fᵢ^{2t}` is a sum of squares, for
weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, `t ≥ 1`. -/
theorem isSumSq_pow_mean {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (f : ι → MvPolynomial σ ℝ) {t : ℕ} (ht : 1 ≤ t) :
    IsSumSq (C ((∑ i ∈ s, w i) ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * t) -
      (∑ i ∈ s, C (w i) * f i) ^ (2 * t)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by ring, map_pow]
  refine isSumSq_pow_mean_of (P := fun n ↦ ∑ i ∈ s, C (w i) * f i ^ n)
    (isSumSq_C (sum_nonneg hw))
    (IsSumSq.sum fun i hi ↦ (isSumSq_C (hw i hi)).mul (IsSumSq.sq _)) ?_ (fun n ↦ ?_) m
  · have := isSumSq_chebyshev s hw f f fun i _ j _ ↦ by rw [← sq]; exact IsSumSq.sq _
    simpa only [← sq] using this
  · have := isSumSq_chebyshev s hw (fun i ↦ f i ^ 2) (fun i ↦ f i ^ (2 * n + 2)) fun i _ j _ ↦ by
      have := isSumSq_sq_sub_mul_pow_sub (f i) (f j) (n + 1)
      rwa [← pow_mul, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring] at this
    have e : ∀ i, f i ^ 2 * f i ^ (2 * n + 2) = f i ^ (2 * n + 4) := fun i ↦ by ring
    simpa only [e] using this

/-- The induction of the power mean of squares, for abstract `V = W` and `P_m`, `S = P₁`. -/
private theorem isSumSq_pow_mean_sq_of {V : MvPolynomial σ ℝ} {P : ℕ → MvPolynomial σ ℝ}
    (hV : IsSumSq V) (hP : IsSumSq (P 1)) (hC : ∀ m, IsSumSq (V * P (m + 1) - P 1 * P m)) (m : ℕ) :
    IsSumSq (V ^ m * P (m + 1) - P 1 ^ (m + 1)) := by
  have hVm : ∀ m, IsSumSq (V ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => simpa [pow_succ] using ih.mul hV
  induction m with
  | zero => simp
  | succ m ih =>
    have e : V ^ (m + 1) * P (m + 1 + 1) - P 1 ^ (m + 1 + 1) =
        V ^ m * (V * P (m + 1 + 1) - P 1 * P (m + 1)) + P 1 * (V ^ m * P (m + 1) - P 1 ^ (m + 1)) :=
      by ring
    rw [e]
    exact ((hVm m).mul (hC (m + 1))).add (hP.mul ih)

/-- **The weighted power mean of squares** `(∑ᵢ wᵢ fᵢ²)^p ≤ W^{p-1} ∑ᵢ wᵢ fᵢ^{2p}` is a sum of
squares, for weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and every `p ≥ 1`. -/
theorem isSumSq_pow_mean_sq {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (f : ι → MvPolynomial σ ℝ) {p : ℕ} (hp : 1 ≤ p) :
    IsSumSq (C ((∑ i ∈ s, w i) ^ (p - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * p) -
      (∑ i ∈ s, C (w i) * f i ^ 2) ^ p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h := isSumSq_pow_mean_sq_of (P := fun n ↦ ∑ i ∈ s, C (w i) * f i ^ (2 * n))
    (isSumSq_C (sum_nonneg hw))
    (IsSumSq.sum fun i hi ↦ (isSumSq_C (hw i hi)).mul (by rw [mul_one]; exact IsSumSq.sq _))
    (fun n ↦ ?_) m
  · simpa only [Nat.add_sub_cancel, map_pow, mul_one] using h
  · have := isSumSq_chebyshev s hw (fun i ↦ f i ^ 2) (fun i ↦ f i ^ (2 * n)) fun i _ j _ ↦ by
      have := isSumSq_sq_sub_mul_pow_sub (f i) (f j) n
      rwa [← pow_mul, ← pow_mul] at this
    have e : ∀ i, f i ^ 2 * f i ^ (2 * n) = f i ^ (2 * (n + 1)) := fun i ↦ by ring
    simpa only [e, mul_one] using this

/-- **The weighted almost triangle inequality** `(∑ᵢ fᵢ)^{2t} ≤ ∑ᵢ wᵢ^{1-2t} fᵢ^{2t}` is a sum
of squares, for weights `wᵢ > 0` with `∑ᵢ wᵢ = 1` and `t ≥ 1`: the weighted power mean at the
points `fᵢ / wᵢ`. -/
theorem isSumSq_almost_triangle_weighted {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1) (f : ι → MvPolynomial σ ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    IsSumSq (∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * f i ^ (2 * t) - (∑ i ∈ s, f i) ^ (2 * t)) := by
  have h := isSumSq_pow_mean s (fun i hi ↦ (hw i hi).le) (fun i ↦ C (w i)⁻¹ * f i) ht
  beta_reduce at h
  have hr : ∀ i ∈ s, w i * (w i)⁻¹ ^ (2 * t) = (w i)⁻¹ ^ (2 * t - 1) := fun i hi ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      pow_succ]
    linear_combination (w i)⁻¹ ^ (2 * m + 1) * mul_inv_cancel₀ (hw i hi).ne'
  have e₁ : ∑ i ∈ s, C (w i) * (C (w i)⁻¹ * f i) = ∑ i ∈ s, f i := sum_congr rfl fun i hi ↦ by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hw i hi).ne', C_1, one_mul]
  have e₂ : ∑ i ∈ s, C (w i) * (C (w i)⁻¹ * f i) ^ (2 * t) =
      ∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * f i ^ (2 * t) := sum_congr rfl fun i hi ↦ by
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, hr i hi]
  rwa [e₁, e₂, hw1, one_pow, C_1, one_mul] at h

/-! ### Degrees and sizes -/

private theorem totalDegree_pow_mean_aux {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ℝ)
    (f : ι → MvPolynomial σ ℝ) {e : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ e) (t : ℕ) :
    (C a * ∑ i ∈ s, C (w i) * f i ^ (2 * t) - (∑ i ∈ s, C (w i) * f i) ^ (2 * t)).totalDegree ≤
      2 * t * e := by
  have hterm : ∀ n, ∀ i ∈ s, (C (w i) * f i ^ n).totalDegree ≤ n * e := fun n i hi ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le n (hf i hi))
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le (hterm _))
  · exact totalDegree_pow_le_of_le _
      (totalDegree_finsetSum_le fun i hi ↦ by simpa using hterm 1 i hi)

private theorem coeffNorm1_pow_mean_aux {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → MvPolynomial σ ℝ) {L : ℝ} (hf : ∀ i ∈ s, coeffNorm1 (f i) ≤ L)
    {t : ℕ} (ht : 1 ≤ t) :
    coeffNorm1 (C ((∑ i ∈ s, w i) ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * t) -
      (∑ i ∈ s, C (w i) * f i) ^ (2 * t)) ≤ 2 * ((∑ i ∈ s, w i) * L) ^ (2 * t) := by
  set W := ∑ i ∈ s, w i
  have hW : 0 ≤ W := sum_nonneg hw
  have hP : coeffNorm1 (∑ i ∈ s, C (w i) * f i ^ (2 * t)) ≤ W * L ^ (2 * t) := by
    refine (coeffNorm1_sum_le _ _).trans ?_
    rw [show W * L ^ (2 * t) = ∑ i ∈ s, w i * L ^ (2 * t) from sum_mul _ _ _]
    refine sum_le_sum fun i hi ↦ ?_
    rw [coeffNorm1_C_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left ((coeffNorm1_pow_le _ _).trans
      (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hf i hi) _)) (hw i hi)
  have hS : coeffNorm1 (∑ i ∈ s, C (w i) * f i) ≤ W * L := by
    refine (coeffNorm1_sum_le _ _).trans ?_
    rw [show W * L = ∑ i ∈ s, w i * L from sum_mul _ _ _]
    refine sum_le_sum fun i hi ↦ ?_
    rw [coeffNorm1_C_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
  have h₁ : coeffNorm1 (C (W ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * t)) ≤
      (W * L) ^ (2 * t) := by
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hW _)]
    calc W ^ (2 * t - 1) * coeffNorm1 (∑ i ∈ s, C (w i) * f i ^ (2 * t))
        ≤ W ^ (2 * t - 1) * (W * L ^ (2 * t)) :=
          mul_le_mul_of_nonneg_left hP (pow_nonneg hW _)
      _ = (W * L) ^ (2 * t) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ, show 2 * t - 1 + 1 = 2 * t by omega]
  have h₂ : coeffNorm1 ((∑ i ∈ s, C (w i) * f i) ^ (2 * t)) ≤ (W * L) ^ (2 * t) :=
    (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) hS _)
  exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (two_mul _).symm

/-! ### The toolkit facts -/

namespace Derives

variable {ι : Type*}

/-- **The weighted power mean inequality** `(∑ᵢ wᵢ Xᵢ)^{2t} ≤ W^{2t-1} ∑ᵢ wᵢ Xᵢ^{2t}`, for
weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, `t ≥ 1` (Jensen's inequality for `y ↦ y^{2t}` and the weights
`wᵢ / W`): from no hypotheses, in degree `2t` and size `2 W^{2t}`.

Extends [KS17a, Lemma A.2] (an SoS proof for `wᵢ = 1` and two terms), [HL18, Fact A.6] at `wᵢ = 1`
(an SoS proof for `n` terms and exponents a power of `2`, in a degree linear in the exponent with an
unspecified constant), and [BK20, Fact 3.18] (`wᵢ = 1` and `n` terms, stated without proof): an
SoS proof for `n` terms and every even exponent `2t`, in degree `2t`, and weights `wᵢ ≥ 0`. -/
theorem pow_mean (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℕ} (ht : 1 ≤ t) :
    Derives (∅ : System ι) (2 * t) 0 (2 * (∑ i ∈ s, w i) ^ (2 * t))
      (C ((∑ i ∈ s, w i) ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * X i ^ (2 * t) -
        (∑ i ∈ s, C (w i) * X i) ^ (2 * t)) := by
  refine of_isSumSq ∅ (isSumSq_pow_mean s hw X ht) ?_ ?_
  · exact (totalDegree_pow_mean_aux s w _ X (e := 1) (fun i _ ↦ (totalDegree_X i).le)
      t).trans (by rw [mul_one])
  · exact (coeffNorm1_pow_mean_aux s hw X (fun i _ ↦ (coeffNorm1_X i).le) ht).trans
      (by rw [mul_one])

/-- **The weighted power mean inequality for squares** `(∑ᵢ wᵢ Xᵢ²)^p ≤ W^{p-1} ∑ᵢ wᵢ Xᵢ^{2p}`,
for weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and every `p ≥ 1`, odd `p` included: from no hypotheses, in
degree `2p` and size `2 W^p`.

Extends, for squares, the power mean inequality of [FH14, Theorem 4] at `xᵢ²`, a sum of squares by
[FH14, Lemma 1] (equal weights): weights `wᵢ ≥ 0`. -/
theorem pow_mean_sq (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {p : ℕ} (hp : 1 ≤ p) :
    Derives (∅ : System ι) (2 * p) 0 (2 * (∑ i ∈ s, w i) ^ p)
      (C ((∑ i ∈ s, w i) ^ (p - 1)) * ∑ i ∈ s, C (w i) * X i ^ (2 * p) -
        (∑ i ∈ s, C (w i) * X i ^ 2) ^ p) := by
  set W := ∑ i ∈ s, w i
  have hW : 0 ≤ W := sum_nonneg hw
  refine of_isSumSq ∅ (isSumSq_pow_mean_sq s hw X hp) ?_ ?_
  · have hterm : ∀ n, ∀ i ∈ s, (C (w i) * X i ^ n : MvPolynomial ι ℝ).totalDegree ≤ n :=
      fun n i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow i n).le
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le (hterm _))) ?_)
    exact (totalDegree_pow_le_of_le p (totalDegree_finsetSum_le (hterm 2))).trans_eq
      (mul_comm p 2)
  · have hsum : ∀ n, coeffNorm1 (∑ i ∈ s, C (w i) * X i ^ n : MvPolynomial ι ℝ) ≤ W := fun n ↦ by
      refine (coeffNorm1_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_))
      rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hw i hi)]
    have h₁ : coeffNorm1 (C (W ^ (p - 1)) * ∑ i ∈ s, C (w i) * X i ^ (2 * p) :
        MvPolynomial ι ℝ) ≤ W ^ p := by
      rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hW _)]
      calc W ^ (p - 1) * coeffNorm1 (∑ i ∈ s, C (w i) * X i ^ (2 * p) : MvPolynomial ι ℝ)
          ≤ W ^ (p - 1) * W := mul_le_mul_of_nonneg_left (hsum _) (pow_nonneg hW _)
        _ = W ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
    have h₂ : coeffNorm1 ((∑ i ∈ s, C (w i) * X i ^ 2 : MvPolynomial ι ℝ) ^ p) ≤ W ^ p :=
      (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hsum 2) _)
    exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (two_mul _).symm

/-- **The almost triangle inequality** `(∑ᵢ Xᵢ)^{2t} ≤ r^{2t-1} ∑ᵢ Xᵢ^{2t}`, for `r = |s|` terms
and `t ≥ 1`: from no hypotheses, in degree `2t` and size `2 r^{2t}`. The case `wᵢ = 1` of
`SoS.Derives.pow_mean`.

Extends [KS17a, Lemma A.2] (an SoS proof for `wᵢ = 1` and two terms), [HL18, Fact A.6] at `wᵢ = 1`
(an SoS proof for `n` terms and exponents a power of `2`, in a degree linear in the exponent with an
unspecified constant), and [BK20, Fact 3.18] (`wᵢ = 1` and `n` terms, stated without proof): an
SoS proof for `n` terms and every even exponent `2t`, in degree `2t`. -/
theorem almost_triangle (s : Finset ι) {t : ℕ} (ht : 1 ≤ t) :
    Derives (∅ : System ι) (2 * t) 0 (2 * (s.card : ℝ) ^ (2 * t))
      (C ((s.card : ℝ) ^ (2 * t - 1)) * ∑ i ∈ s, X i ^ (2 * t) - (∑ i ∈ s, X i) ^ (2 * t)) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, C_1, one_mul] using
    pow_mean s (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) ht

/-- **The weighted almost triangle inequality** `(∑ᵢ Xᵢ)^{2t} ≤ ∑ᵢ wᵢ^{1-2t} Xᵢ^{2t}`, for weights
`wᵢ > 0` with `∑ᵢ wᵢ = 1` and `t ≥ 1`: from no hypotheses, in degree `2t` and size
`2 ∑ᵢ wᵢ^{1-2t}`. The weighted power mean at the points `Xᵢ / wᵢ`. For two terms and
`w = (1/(1+δ), δ/(1+δ))`, `δ > 0`:
`(X₀ + X₁)^{2t} ≤ (1 + δ)^{2t-1} X₀^{2t} + (1 + 1/δ)^{2t-1} X₁^{2t}`.

Extends [KS17a, Lemma A.2] (an SoS proof for `wᵢ = 1` and two terms), [HL18, Fact A.6] at `wᵢ = 1`
(an SoS proof for `n` terms and exponents a power of `2`, in a degree linear in the exponent with an
unspecified constant), and [BK20, Fact 3.18] (`wᵢ = 1` and `n` terms, stated without proof): an
SoS proof for `n` terms and every even exponent `2t`, in degree `2t`, and weights `wᵢ ≥ 0`. -/
theorem almost_triangle_weighted (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hw1 : ∑ i ∈ s, w i = 1) {t : ℕ} (ht : 1 ≤ t) :
    Derives (∅ : System ι) (2 * t) 0 (2 * ∑ i ∈ s, (w i)⁻¹ ^ (2 * t - 1))
      (∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * X i ^ (2 * t) - (∑ i ∈ s, X i) ^ (2 * t)) := by
  have hsos := isSumSq_almost_triangle_weighted s hw hw1 X ht
  refine of_isSumSq ∅ hsos ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow i _).le) ?_)
    exact (totalDegree_pow_le_of_le _ (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_X i).le)).trans_eq (mul_one _)
  · have hc : ∀ i ∈ s, 0 ≤ (w i)⁻¹ ^ (2 * t - 1) := fun i hi ↦
      pow_nonneg (inv_nonneg.2 (hw i hi).le) _
    -- `r^{2t} ≤ ∑ᵢ wᵢ^{1-2t}`: the sum of squares is nonnegative at `X = 1`.
    have hev : (s.card : ℝ) ^ (2 * t) ≤ ∑ i ∈ s, (w i)⁻¹ ^ (2 * t - 1) := by
      have hs := hsos
      have := (hs.map (eval fun _ ↦ (1 : ℝ))).nonneg
      simp only [map_sub, map_sum, map_mul, map_pow, eval_C, eval_X, one_pow, mul_one,
        sum_const, nsmul_eq_mul] at this
      linarith
    have h₁ : coeffNorm1 (∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * X i ^ (2 * t) :
        MvPolynomial ι ℝ) ≤ ∑ i ∈ s, (w i)⁻¹ ^ (2 * t - 1) := by
      refine (coeffNorm1_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_))
      rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hc i hi)]
    have h₂ : coeffNorm1 ((∑ i ∈ s, X i : MvPolynomial ι ℝ) ^ (2 * t)) ≤ (s.card : ℝ) ^ (2 * t) :=
      (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _)
        ((coeffNorm1_sum_le _ _).trans (by simp [coeffNorm1_X])) _)
    linarith [coeffNorm1_sub_le_of_le h₁ h₂]

end Derives

end SoS
