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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube
public import LeanPool.SumOfSquares.Toolkit.Distributions.Basic
public import LeanPool.SumOfSquares.Nat
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Khintchine's inequality

For independent random variables `Xᵢ`, `i ∈ ι`, with moments `E[Xᵢ^k] = m i k`, the expectation
of a polynomial in the `Xᵢ` replaces each monomial `x^β` by `∏ᵢ m i (βᵢ)` (`SoS.indepExpect`); its
coefficients may be polynomials in other indeterminates. It is the expectation from the product
moments (`SoS.indepExpect_eq_momentExpect`), so it is additive and linear (`SoS.indepExpect_sum`,
`SoS.indepExpect_smul`, `SoS.indepExpect_sub`), and it only depends on the moments at the
exponents of `F` (`SoS.indepExpect_congr`). The average over the hypercube of `F` at the signs
`(-1)^{xᵢ}` is its expectation with the moments of uniform signs, `1` (even) and `0` (odd)
(`SoS.Khintchine.sum_eval₂_sgn`).

* **Khintchine's inequality for independent symmetric variables**
  (`SoS.Derives.khintchine_of_moment_le`): if the odd moments vanish and the even moments are at
  most Gaussian, `0 ≤ E[Xᵢ^{2k}] ≤ (2k - 1)!! sᵢ^{2k}`, then
  `E (∑ᵢ aᵢ Xᵢ)^{2t} ≤ (2t - 1)!! (∑ᵢ sᵢ² aᵢ²)^t` for indeterminates `aᵢ`, from no hypotheses,
  in degree `2t` and size `(2t - 1)!! (∑ᵢ sᵢ²)^t`. Moments `E[Xᵢ^{2k}] ≤ (Kk)^k sᵢ^{2k}` give it
  with `sᵢ² ↦ e K sᵢ²`, since `k^k ≤ e^k k!` and `k! ≤ (2k - 1)!!`.
* **Khintchine's inequality** (`SoS.Derives.khintchine`), the case of uniform signs, with its sharp
  constants for even moments: `E_x (∑ᵢ aᵢ (-1)^{xᵢ})^{2t} ≤ (2t - 1)!! (∑ᵢ aᵢ²)^t`, the average
  over the `2^n` points of the hypercube `ι → Bool`, `n = |ι|`, from no hypotheses, in degree `2t`
  and size `(2t - 1)!! n^t`.

**Proof.** By the multinomial theorem, `E (∑ᵢ aᵢ Xᵢ)^{2t} = ∑_{|β| = t} (2t)!/(2β)! ∏ᵢ m i (2βᵢ)
a^{2β}`, since every other monomial has an odd exponent and a vanishing moment, and
`(∑ᵢ sᵢ² aᵢ²)^t = ∑_{|β| = t} t!/β! ∏ᵢ sᵢ^{2βᵢ} a^{2β}`. As `(2k)! = 2^k k! (2k - 1)!!`,
`(2t)!/(2β)! ∏ᵢ (2βᵢ - 1)!! = (2t - 1)!! t!/β!`, so the difference has nonnegative coefficients,
each on a square `a^{2β}`. The signs `(-1)^{xᵢ}` have moments `1` (even) and `0` (odd).

## References

* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
* [S. B. Hopkins and J. Li, *Mixture models, robustness, and sum of squares proofs*][HL18]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

/-- The **expectation over independent coordinates** `E[F(X)]` of a polynomial `F` in variables
`Xᵢ`, `i ∈ ι`, with moments `E[Xᵢ^k] = m i k`: each monomial `x^β` is replaced by
`∏ᵢ m i (βᵢ)`. The coefficients of `F` may be polynomials in other indeterminates. -/
noncomputable def indepExpect {ι σ : Type*} [Fintype ι] (m : ι → ℕ → ℝ)
    (F : MvPolynomial ι (MvPolynomial σ ℝ)) : MvPolynomial σ ℝ :=
  ∑ β ∈ F.support, (∏ i, m i (β i)) • F.coeff β

section IndepExpect

variable {ι σ : Type*} [Fintype ι]

/-- `SoS.indepExpect` is `SoS.momentExpect` for the product moments `β ↦ ∏ᵢ m i (βᵢ)`. -/
theorem indepExpect_eq_momentExpect (m : ι → ℕ → ℝ) (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    indepExpect m F = momentExpect (fun β ↦ ∏ i, m i (β i)) F := rfl

/-- `E[∑ₖ Fₖ] = ∑ₖ E[Fₖ]`. -/
theorem indepExpect_sum {α : Type*} (m : ι → ℕ → ℝ) (s : Finset α)
    (F : α → MvPolynomial ι (MvPolynomial σ ℝ)) :
    indepExpect m (∑ a ∈ s, F a) = ∑ a ∈ s, indepExpect m (F a) :=
  momentExpect_sum _ s F

/-- `E[r F] = r E[F]` for a real `r`. -/
theorem indepExpect_smul (m : ι → ℕ → ℝ) (r : ℝ) (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    indepExpect m (r • F) = r • indepExpect m F :=
  momentExpect_smul _ r F

/-- `E[F - G] = E[F] - E[G]`. -/
theorem indepExpect_sub (m : ι → ℕ → ℝ) (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    indepExpect m (F - G) = indepExpect m F - indepExpect m G :=
  momentExpect_sub _ F G

/-- Expectations agree for moments agreeing on the exponents of `F`. -/
theorem indepExpect_congr {m m' : ι → ℕ → ℝ} {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    (h : ∀ β ∈ F.support, ∀ i, m i (β i) = m' i (β i)) : indepExpect m F = indepExpect m' F :=
  sum_congr rfl fun β hβ ↦ by rw [prod_congr rfl fun i _ ↦ h β hβ i]

end IndepExpect

namespace Khintchine

variable {ι σ : Type*} [Fintype ι]

/-! ### Factorial arithmetic -/

/-- `(2t)!/(2β)! ∏ᵢ (2βᵢ - 1)!! = (2t - 1)!! t!/β!` for `t = |β|`. -/
private theorem multinomial_two_mul_mul_prod (β : ι → ℕ) :
    Nat.multinomial univ (fun i ↦ 2 * β i) * ∏ i, (2 * β i - 1)‼ =
      (2 * ∑ i, β i - 1)‼ * Nat.multinomial univ β := by
  have h1 := Nat.multinomial_spec univ fun i ↦ 2 * β i
  have h2 := Nat.multinomial_spec univ β
  rw [← mul_sum, Nat.factorial_two_mul, ← h2] at h1
  simp_rw [Nat.factorial_two_mul, prod_mul_distrib, prod_pow_eq_pow_sum] at h1
  refine Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (∑ i, β i) * ∏ i, (β i)!) ?_
  linear_combination h1

/-! ### Expectations -/

/-- The expectation of a monomial `c x^k` is `∏ᵢ m i (kᵢ) c`. -/
private theorem indepExpect_C_mul_prod (m : ι → ℕ → ℝ) (c : MvPolynomial σ ℝ) (k : ι → ℕ) :
    indepExpect m (C c * ∏ i, X i ^ k i) = (∏ i, m i (k i)) • c := by
  classical
  have h : (C c * ∏ i, X i ^ k i : MvPolynomial ι (MvPolynomial σ ℝ)) =
      monomial (Finsupp.equivFunOnFinite.symm k) c := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rfl
  rw [h, indepExpect, support_monomial]
  split_ifs with hc
  · simp [hc]
  · simp

variable [DecidableEq ι]

/-- A multi-index of size `n` has entries at most `n`. -/
private theorem le_of_mem_piAntidiag {n : ℕ} {k : ι → ℕ} (hk : k ∈ piAntidiag univ n) (i : ι) :
    k i ≤ n :=
  (single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (mem_univ i)).trans_eq (mem_piAntidiag.1 hk).1

/-- **The multinomial theorem** under the expectation:
`E (∑ᵢ aᵢ Xᵢ)^r = ∑_{|k| = r} r!/k! ∏ᵢ m i (kᵢ) a^k`. -/
private theorem indepExpect_sum_pow (m : ι → ℕ → ℝ) (r : ℕ) :
    indepExpect m ((∑ i, C (X i) * X i : MvPolynomial ι (MvPolynomial ι ℝ)) ^ r) =
      ∑ k ∈ piAntidiag univ r,
        C ((Nat.multinomial univ k : ℝ) * ∏ i, m i (k i)) * ∏ i, X i ^ k i := by
  rw [sum_pow_eq_sum_piAntidiag, indepExpect_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h : ((Nat.multinomial univ k : ℕ) : MvPolynomial ι (MvPolynomial ι ℝ)) *
      ∏ i, (C (X i) * X i) ^ k i =
        C ((Nat.multinomial univ k : MvPolynomial ι ℝ) * ∏ i, X i ^ k i) * ∏ i, X i ^ k i := by
    simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, map_mul, map_natCast]
    ring
  rw [h, indepExpect_C_mul_prod, smul_eq_C_mul, map_mul, map_natCast]
  ring

/-- A sum over the multi-indices of size `2t` of terms vanishing unless all entries are even is
the sum over the multi-indices `2β`, `|β| = t`. -/
private theorem sum_piAntidiag_two_mul {M : Type*} [AddCommMonoid M] (f : (ι → ℕ) → M) (t : ℕ)
    (hf : ∀ k ∈ piAntidiag univ (2 * t), ∀ i, Odd (k i) → f k = 0) :
    ∑ k ∈ piAntidiag univ (2 * t), f k = ∑ β ∈ piAntidiag univ t, f fun i ↦ 2 * β i := by
  symm
  refine sum_bij_ne_zero (fun β _ _ i ↦ 2 * β i) (fun β hβ _ ↦ ?_)
    (fun β _ _ β' _ _ h ↦ funext fun i ↦ by have := congr_fun h i; omega) (fun k hk hfk ↦ ?_)
    fun _ _ _ ↦ rfl
  · rw [mem_piAntidiag] at hβ ⊢
    exact ⟨by rw [← mul_sum, hβ.1], fun i _ ↦ mem_univ i⟩
  · have he : ∀ i, 2 * (k i / 2) = k i := fun i ↦
      Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun ho ↦ hfk (hf k hk i ho))
    have hk' : (fun i ↦ 2 * (k i / 2)) = k := funext he
    refine ⟨fun i ↦ k i / 2, ?_, by rwa [hk'], hk'⟩
    have h2 : 2 * ∑ i, k i / 2 = 2 * t := by
      rw [mul_sum, sum_congr rfl fun i _ ↦ he i]
      exact (mem_piAntidiag.1 hk).1
    exact mem_piAntidiag.2 ⟨by omega, fun i _ ↦ mem_univ i⟩

/-- The average over the hypercube of `F` at the signs `Xᵢ = (-1)^{xᵢ}` is its expectation with
the moments of the signs, `1` (even) and `0` (odd). -/
theorem sum_eval₂_sgn (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
        ∑ x : ι → Bool, F.eval₂ (RingHom.id _) (fun i ↦ C (Cube.sgn (x i))) =
      indepExpect (fun _ k ↦ if Even k then 1 else 0) F := by
  have hb : ∀ k : ℕ, ∑ b : Bool, Cube.sgn b ^ k = 2 * if Even k then 1 else 0 := fun k ↦ by
    rcases Nat.even_or_odd k with h | h
    · simp [Cube.sgn, h.neg_one_pow, h]
    · simp [Cube.sgn, h.neg_one_pow, Nat.not_even_iff_odd.2 h]
  simp_rw [eval₂_eq', RingHom.id_apply]
  rw [sum_comm, mul_sum, indepExpect]
  refine sum_congr rfl fun β _ ↦ ?_
  have hx : ∑ x : ι → Bool, ∏ i, Cube.sgn (x i) ^ β i = ∏ i, ∑ b : Bool, Cube.sgn b ^ β i :=
    (Fintype.prod_sum fun i b ↦ Cube.sgn b ^ β i).symm
  simp_rw [← map_pow, ← map_prod, ← mul_sum, ← map_sum, hx, hb, prod_mul_distrib, prod_const,
    card_univ, smul_eq_C_mul]
  rw [mul_left_comm, ← C_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, mul_comm]

/-- The difference `(2t - 1)!! (∑ᵢ sᵢ² aᵢ²)^t - E (∑ᵢ aᵢ Xᵢ)^{2t}` on the monomials `a^{2β}`,
`|β| = t`, the monomials with an odd exponent having vanishing moments. -/
private theorem sub_indepExpect_eq_sum {m : ι → ℕ → ℝ} {s : ι → ℝ} {t : ℕ}
    (hodd : ∀ i, ∀ k ≤ 2 * t, Odd k → m i k = 0) :
    C ((2 * t - 1)‼ : ℝ) * (∑ i, C (s i ^ 2) * X i ^ 2) ^ t -
        indepExpect m ((∑ i, C (X i) * X i) ^ (2 * t)) =
      ∑ β ∈ piAntidiag univ t, C (((2 * t - 1)‼ : ℝ) * Nat.multinomial univ β *
        ∏ i, (s i ^ 2) ^ β i - Nat.multinomial univ (fun i ↦ 2 * β i) * ∏ i, m i (2 * β i)) *
          ∏ i, X i ^ (2 * β i) := by
  have hf : ∀ k ∈ piAntidiag univ (2 * t), ∀ i, Odd (k i) →
      C ((Nat.multinomial univ k : ℝ) * ∏ i, m i (k i)) * ∏ i, (X i : MvPolynomial ι ℝ) ^ k i =
        0 := fun k hk i hi ↦ by
    rw [prod_eq_zero (mem_univ i) (hodd i _ (le_of_mem_piAntidiag hk i) hi), mul_zero, map_zero,
      zero_mul]
  rw [indepExpect_sum_pow, sum_piAntidiag_two_mul _ t hf, sum_pow_eq_sum_piAntidiag, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun β _ ↦ ?_
  simp only [map_sub, sub_mul, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
    map_mul, map_natCast]
  ring

/-- The coefficients of `SoS.Khintchine.sub_indepExpect_eq_sum` are nonnegative:
`(2t - 1)!! t!/β! ∏ᵢ sᵢ^{2βᵢ} = (2t)!/(2β)! ∏ᵢ (2βᵢ - 1)!! sᵢ^{2βᵢ} ≥ (2t)!/(2β)! ∏ᵢ m i (2βᵢ)`. -/
private theorem coeff_nonneg {m : ι → ℕ → ℝ} {s : ι → ℝ} {t : ℕ}
    (hnonneg : ∀ i, ∀ k ≤ t, 0 ≤ m i (2 * k))
    (hle : ∀ i, ∀ k ≤ t, m i (2 * k) ≤ (2 * k - 1)‼ * s i ^ (2 * k)) {β : ι → ℕ}
    (hβ : β ∈ piAntidiag univ t) :
    0 ≤ ((2 * t - 1)‼ : ℝ) * Nat.multinomial univ β * ∏ i, (s i ^ 2) ^ β i -
        Nat.multinomial univ (fun i ↦ 2 * β i) * ∏ i, m i (2 * β i) := by
  have h := multinomial_two_mul_mul_prod β
  rw [(mem_piAntidiag.1 hβ).1] at h
  have h' : ((2 * t - 1)‼ : ℝ) * Nat.multinomial univ β * ∏ i, (s i ^ 2) ^ β i =
      Nat.multinomial univ (fun i ↦ 2 * β i) * ∏ i, ((2 * β i - 1)‼ * s i ^ (2 * β i)) := by
    rw [prod_mul_distrib, ← mul_assoc]
    simp_rw [← pow_mul]
    congr 1
    exact_mod_cast h.symm
  rw [h', ← mul_sub]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (prod_le_prod₀
    (fun i _ ↦ hnonneg i _ (le_of_mem_piAntidiag hβ i))
    fun i _ ↦ hle i _ (le_of_mem_piAntidiag hβ i)))

end Khintchine

namespace Derives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Khintchine's inequality for independent symmetric variables**: for independent `Xᵢ` with
moments `E[Xᵢ^k] = m i k`, vanishing odd moments, and even moments at most Gaussian,
`0 ≤ E[Xᵢ^{2k}] ≤ (2k - 1)!! sᵢ^{2k}`, `E (∑ᵢ aᵢ Xᵢ)^{2t} ≤ (2t - 1)!! (∑ᵢ sᵢ² aᵢ²)^t` for
indeterminates `aᵢ = X i`, from no hypotheses, in degree `2t` and size `(2t - 1)!! (∑ᵢ sᵢ²)^t`.

Known; for Khintchine's inequality, SoS proofs in [KS17a, Lemma 5.9] and [HL18, Lemma A.7]
(subgaussian coordinates, the constant `(2t)^t`, or `(2t - 1)!!` through the proof of [KS17a] when
the odd moments vanish, times a power of the subgaussian constant), and for uniform signs in [OZ13,
Theorem 7.1] (under `∑ᵢ aᵢ² ≤ 1`, in degree `4t`); here, for vanishing odd moments, the constant
`(2t - 1)!!` with a scale `sᵢ` for each coordinate, from no hypotheses, in degree `2t`. -/
theorem khintchine_of_moment_le {m : ι → ℕ → ℝ} {s : ι → ℝ} (t : ℕ)
    (hodd : ∀ i, ∀ k ≤ 2 * t, Odd k → m i k = 0) (hnonneg : ∀ i, ∀ k ≤ t, 0 ≤ m i (2 * k))
    (hle : ∀ i, ∀ k ≤ t, m i (2 * k) ≤ (2 * k - 1)‼ * s i ^ (2 * k)) :
    Derives (∅ : System ι) (2 * t) 0 (((2 * t - 1)‼ : ℝ) * (∑ i, s i ^ 2) ^ t)
      (C ((2 * t - 1)‼ : ℝ) * (∑ i, C (s i ^ 2) * X i ^ 2) ^ t -
        indepExpect m ((∑ i, C (X i) * X i) ^ (2 * t))) := by
  classical
  have hc := fun β (hβ : β ∈ piAntidiag univ t) ↦ Khintchine.coeff_nonneg (s := s) hnonneg hle hβ
  rw [Khintchine.sub_indepExpect_eq_sum hodd]
  refine of_isSumSq _ (IsSumSq.sum fun β hβ ↦ isSumSq_C_mul (hc β hβ)
    (IsSumSq.prod fun i _ ↦ by rw [pow_mul]; exact (IsSumSq.sq _).pow _)) ?_ ?_
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ ↦ ?_)
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_finsetProd _ _).trans_eq ?_)
    simp_rw [totalDegree_X_pow, ← mul_sum, (mem_piAntidiag.1 hβ).1]
  · refine (coeffNorm1_sum_le _ _).trans ?_
    calc _ ≤ ∑ β ∈ piAntidiag univ t,
          ((2 * t - 1)‼ : ℝ) * Nat.multinomial univ β * ∏ i, (s i ^ 2) ^ β i :=
          sum_le_sum fun β hβ ↦ ?_
      _ = ((2 * t - 1)‼ : ℝ) * (∑ i, s i ^ 2) ^ t := by
          rw [sum_pow_eq_sum_piAntidiag, mul_sum]
          simp_rw [mul_assoc]
    rw [coeffNorm1_C_mul, abs_of_nonneg (hc β hβ)]
    refine (mul_le_of_le_one_right (hc β hβ) ((coeffNorm1_prod_le _ _).trans (by simp))).trans
      (sub_le_self _ ?_)
    exact mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun i _ ↦ hnonneg i _ (Khintchine.le_of_mem_piAntidiag hβ i))

/-- **Khintchine's inequality** with its sharp constants for even moments:
`E_x (∑ᵢ aᵢ (-1)^{xᵢ})^{2t} ≤ (2t - 1)!! (∑ᵢ aᵢ²)^t` for indeterminates `aᵢ = X i`, the average
over the `2^n` points `x` of the hypercube `ι → Bool`, `n = |ι|`: from no hypotheses, in degree
`2t` and size `(2t - 1)!! n^t`.

Known; for Khintchine's inequality, SoS proofs in [KS17a, Lemma 5.9] and [HL18, Lemma A.7]
(subgaussian coordinates, the constant `(2t)^t`, or `(2t - 1)!!` through the proof of [KS17a] when
the odd moments vanish, times a power of the subgaussian constant), and for uniform signs in [OZ13,
Theorem 7.1] (under `∑ᵢ aᵢ² ≤ 1`, in degree `4t`); here, for vanishing odd moments, the constant
`(2t - 1)!!` with a scale `sᵢ` for each coordinate, from no hypotheses, in degree `2t`. -/
theorem khintchine (t : ℕ) :
    Derives (∅ : System ι) (2 * t) 0
      (((2 * t - 1).doubleFactorial : ℝ) * (Fintype.card ι : ℝ) ^ t)
      (C ((2 * t - 1).doubleFactorial : ℝ) * (∑ i, X i ^ 2) ^ t -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ x : ι → Bool, (∑ i, C (Cube.sgn (x i)) * X i) ^ (2 * t)) := by
  have hx : ∀ x : ι → Bool, (∑ i, C (Cube.sgn (x i)) * X i : MvPolynomial ι ℝ) ^ (2 * t) =
      ((∑ i, C (X i) * X i) ^ (2 * t)).eval₂ (RingHom.id _) fun i ↦ C (Cube.sgn (x i)) :=
    fun x ↦ by simp [eval₂_sum, mul_comm]
  simp_rw [hx, Khintchine.sum_eval₂_sgn]
  simpa using khintchine_of_moment_le (m := fun _ k ↦ if Even k then 1 else 0) (s := fun _ ↦ 1) t
    (fun _ _ _ hk ↦ ite_eq_right (Nat.not_even_iff_odd.2 hk))
    (fun _ _ _ ↦ by split_ifs <;> norm_num) fun _ k _ ↦ by
      rw [ite_eq_left (even_two_mul k), one_pow, mul_one]
      exact Nat.one_le_cast.2 (Nat.doubleFactorial_pos _)

end Derives

end SoS
