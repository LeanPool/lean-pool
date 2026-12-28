/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Bennett's inequality for the Poisson law, its products and Poisson random measures

A function `g : ℕ → ℝ` is `1`-Lipschitz when `|g (k + 1) - g k| ≤ 1` for all `k`. Under the
Poisson law `Po(r)` such a function satisfies Bennett's inequality
`log E exp (t (g - E g)) ≤ r (eᵗ - t - 1)` for `t ≥ 0`. The same holds under `⊗ᵢ Po(rᵢ)`, with
`r` replaced by `∑ᵢ rᵢ`, for `F : ℕ^ι → ℝ` with `|F (x + eᵢ) - F x| ≤ 1` for all `x, i`, and
under the law of a Poisson random measure of finite intensity `Λ` for functionals
`ξ ↦ F (ξ(A₁), …, ξ(Aₙ))` of the counts on disjoint cells.

The bound is proved first for the binomial law `Bin(n, p)` by conditioning on the last
Bernoulli coordinate (`binomSum_succ`) and the one-coordinate estimate
`(1 - p) eᵃ + p eᵃ⁺ˢ ≤ exp (a + p s + p (eᵗ - t - 1))` for `|s| ≤ t`; it passes to `Po(r)` along
`Bin(n, r / n)` by Mathlib's Poisson limit theorem
`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop`, first for bounded `g`
(Scheffé's lemma `tendsto_tsum_mul_of_tendsto`), then for all `1`-Lipschitz `g` by truncation and
dominated convergence (Tannery's theorem).

On `ℕ^ι` the proof is by induction on the number of coordinates: `Measure.pi` on `Fin (n + 1)`
splits as `Po(r₀) ⊗ (⊗_{j} Po(r_{j+1}))` (`measurePreserving_piFinSuccAbove`), the
one-dimensional bound is applied to the section `k ↦ F (k, y)`, and the induction hypothesis to
the conditional mean `y ↦ ∫ F (k, y) dPo(r₀)(k)`, which is again `1`-Lipschitz in each
coordinate. The induction carries the finiteness of all exponential moments, which gives
Fubini's theorem for the unbounded `F`. For a Poisson random measure of finite intensity `Λ`
(Tau Ceti's `Measure.poissonLaw`), the counts on disjoint measurable cells `A₁, …, Aₙ` have law
`⊗ᵢ Po(Λ(Aᵢ))` (`hasLaw_cellCounts`).

## Main results

* `ProbabilityTheory.mgf_sub_integral_poissonMeasure_le`: Bennett's inequality for `Po(r)`.
* `ProbabilityTheory.mgf_sub_integral_pi_poissonMeasure_le`: Bennett's inequality for
  `⊗ᵢ Po(rᵢ)`.
* `ProbabilityTheory.mgf_sub_integral_cellCounts_le_univ`: Bennett's inequality for functionals
  of finitely many disjoint cell counts of a Poisson random measure, with the total intensity.
* `ProbabilityTheory.integrable_exp_mul_poissonMeasure`,
  `ProbabilityTheory.integrable_exp_mul_pi_poissonMeasure`: all exponential moments are finite.

## References

* S. G. Bobkov and M. Ledoux, *On modified logarithmic Sobolev inequalities for Bernoulli and
  Poisson measures*, J. Funct. Anal. 156 (1998), 347–365, doi:10.1006/jfan.1997.3187.
* L. Wu, *A new modified logarithmic Sobolev inequality for Poisson point processes and several
  applications*, Probab. Theory Related Fields 118 (2000), 427–438, doi:10.1007/PL00008749.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology Nat

namespace Real

/-! ### The one-coordinate estimate -/

/-- `s ↦ eˢ - s - 1` is even-dominated and increasing: `eˢ - s - 1 ≤ eᵗ - t - 1` for
`|s| ≤ t`. -/
theorem exp_sub_sub_one_le_of_abs_le {s t : ℝ} (hst : |s| ≤ t) :
    exp s - s - 1 ≤ exp t - t - 1 := by
  have hmono : ∀ u : ℝ, 0 ≤ u → u ≤ t → exp u - u ≤ exp t - t := by
    intro u hu hut
    have h1 := add_one_le_exp (t - u)
    have h2 : exp t = exp u * exp (t - u) := by rw [← exp_add]; ring_nf
    have h3 := one_le_exp hu
    nlinarith
  rcases le_total 0 s with hs | hs
  · linarith [hmono s hs (le_of_abs_le hst)]
  · have hsinh := self_le_sinh_iff.2 (neg_nonneg.2 hs)
    rw [sinh_eq, neg_neg] at hsinh
    have := hmono (-s) (neg_nonneg.2 hs) (by rw [abs_of_nonpos hs] at hst; exact hst)
    linarith

/-- **One Bernoulli coordinate**: for `p ∈ [0, 1]` and `|s| ≤ t`,
`(1 - p) eᵃ + p eᵃ⁺ˢ ≤ exp (a + p s + p (eᵗ - t - 1))`. -/
theorem one_sub_mul_exp_add_mul_exp_le {p a s t : ℝ} (hp0 : 0 ≤ p) (hst : |s| ≤ t) :
    (1 - p) * exp a + p * exp (a + s) ≤ exp (a + p * s + p * (exp t - t - 1)) := by
  have h1 : (1 - p) * exp a + p * exp (a + s) = exp a * (1 + p * (exp s - 1)) := by
    rw [exp_add]; ring
  have h2 := add_one_le_exp (p * (exp s - 1))
  have h3 := mul_le_mul_of_nonneg_left (exp_sub_sub_one_le_of_abs_le hst) hp0
  calc (1 - p) * exp a + p * exp (a + s) ≤ exp a * exp (p * (exp s - 1)) := by
        rw [h1]; gcongr; linarith
    _ = exp (a + p * s + p * (exp s - s - 1)) := by rw [← exp_add]; ring_nf
    _ ≤ exp (a + p * s + p * (exp t - t - 1)) := by gcongr

end Real

namespace ProbabilityTheory

/-! ### The binomial law -/

/-- Expectation of `g` under the binomial law `Bin(n, p)`. -/
noncomputable def binomSum (p : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), n.choose k * p ^ k * (1 - p) ^ (n - k) * g k

/-- Conditioning on the last Bernoulli coordinate:
`E_{n+1} g = E_n ((1 - p) g + p g(· + 1))`. -/
theorem binomSum_succ (p : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    binomSum p (n + 1) g = binomSum p n (fun k ↦ (1 - p) * g k + p * g (k + 1)) := by
  have hA : ∑ k ∈ range (n + 1 + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) * g k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * ((1 - p) * g k) := by
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
      add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hk)), pow_succ]
    ring
  have hB : binomSum p n (fun k ↦ (1 - p) * g k + p * g (k + 1)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * ((1 - p) * g k) +
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - k) * g (k + 1) := by
    rw [binomSum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hB, ← hA, sum_range_succ' _ (n + 1), binomSum, sum_range_succ']
  simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, Nat.succ_sub_succ,
    add_mul, sum_add_distrib]
  ring

/-- The binomial expectation is monotone in the test function when `p ∈ [0, 1]`. -/
theorem binomSum_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {g h : ℕ → ℝ}
    (hgh : ∀ k, g k ≤ h k) : binomSum p n g ≤ binomSum p n h :=
  sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hgh k) (by
    have : 0 ≤ 1 - p := by linarith
    positivity)

/-- The binomial expectation commutes with multiplication by a constant. -/
theorem binomSum_const_mul (p : ℝ) (n : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    binomSum p n (fun k ↦ c * g k) = c * binomSum p n g := by
  rw [binomSum, binomSum, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- **Bennett's inequality for the binomial law**: for `p ∈ [0, 1]`, `t ≥ 0` and `g : ℕ → ℝ`
with `|g (k + 1) - g k| ≤ 1`, `E exp (t g) ≤ exp (t E g + n p (eᵗ - t - 1))` under
`Bin(n, p)`. -/
theorem binomSum_exp_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    ∀ (n : ℕ) (g : ℕ → ℝ), (∀ k, |g (k + 1) - g k| ≤ 1) →
      binomSum p n (fun k ↦ exp (t * g k)) ≤
        exp (t * binomSum p n g + n * p * (exp t - t - 1)) := by
  intro n
  induction n with
  | zero => intro g _; simp [binomSum]
  | succ n ih =>
    intro g hg
    set c := exp t - t - 1
    set h : ℕ → ℝ := fun k ↦ (1 - p) * g k + p * g (k + 1)
    have hh : ∀ k, |h (k + 1) - h k| ≤ 1 := by
      intro k
      have e : h (k + 1) - h k = (1 - p) * (g (k + 1) - g k) + p * (g (k + 1 + 1) - g (k + 1)) :=
        by simp only [h]; ring
      rw [e]
      calc _ ≤ |(1 - p) * (g (k + 1) - g k)| + |p * (g (k + 1 + 1) - g (k + 1))| :=
            abs_add_le _ _
        _ = (1 - p) * |g (k + 1) - g k| + p * |g (k + 1 + 1) - g (k + 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (by linarith)]
        _ ≤ (1 - p) * 1 + p * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (hg k) (by linarith)) (mul_le_mul_of_nonneg_left (hg _) hp0)
        _ = 1 := by ring
    have hpt : ∀ k, (1 - p) * exp (t * g k) + p * exp (t * g (k + 1)) ≤
        exp (p * c) * exp (t * h k) := by
      intro k
      have hs : |t * (g (k + 1) - g k)| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_right ht (hg k)
      have := one_sub_mul_exp_add_mul_exp_le (a := t * g k) hp0 hs
      have e1 : t * g (k + 1) = t * g k + t * (g (k + 1) - g k) := by ring
      have e2 : p * c + t * h k = t * g k + p * (t * (g (k + 1) - g k)) + p * c := by
        simp only [h]; ring
      rw [e1, ← exp_add, e2]
      exact this
    rw [binomSum_succ, binomSum_succ]
    calc binomSum p n (fun k ↦ (1 - p) * exp (t * g k) + p * exp (t * g (k + 1)))
        ≤ binomSum p n (fun k ↦ exp (p * c) * exp (t * h k)) := binomSum_mono hp0 hp1 n hpt
      _ = exp (p * c) * binomSum p n (fun k ↦ exp (t * h k)) := binomSum_const_mul _ _ _ _
      _ ≤ exp (p * c) * exp (t * binomSum p n h + n * p * c) := by gcongr; exact ih h hh
      _ = exp (t * binomSum p n h + ↑(n + 1) * p * c) := by
          rw [← exp_add]; push_cast; ring_nf

/-! ### The Poisson limit for bounded test functions -/

/-- **Convergence of expectations of bounded functions** (Scheffé's lemma on `ℕ`): if
probability weights `w n` converge pointwise to probability weights `q`, then
`∑ₖ w n k F k → ∑ₖ π k F k` for every bounded `F`. -/
theorem tendsto_tsum_mul_of_tendsto {w : ℕ → ℕ → ℝ} {q F : ℕ → ℝ} {C : ℝ}
    (hw0 : ∀ᶠ n in atTop, ∀ k, 0 ≤ w n k) (hwsum : ∀ᶠ n in atTop, HasSum (w n) 1)
    (hq : HasSum q 1) (hw : ∀ k, Tendsto (fun n ↦ w n k) atTop (𝓝 (q k)))
    (hF : ∀ k, |F k| ≤ C) :
    Tendsto (fun n ↦ ∑' k, w n k * F k) atTop (𝓝 (∑' k, q k * F k)) := by
  have hq0 : ∀ k, 0 ≤ q k := fun k ↦ ge_of_tendsto (hw k) (hw0.mono fun n h ↦ h k)
  set m : ℕ → ℕ → ℝ := fun n k ↦ min (w n k) (q k)
  have key : ∀ (G : ℕ → ℝ) (D : ℝ), (∀ k, |G k| ≤ D) →
      Tendsto (fun n ↦ ∑' k, m n k * G k) atTop (𝓝 (∑' k, q k * G k)) := by
    intro G D hG
    refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ q k * D)
      (hq.summable.mul_right D) (fun k ↦ ?_) (hw0.mono fun n h k ↦ ?_)
    · simpa [m] using ((hw k).min (tendsto_const_nhds (x := q k))).mul_const (G k)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (h k) (hq0 k))]
      exact mul_le_mul (min_le_right _ _) (hG k) (abs_nonneg _) (hq0 k)
  have hm1 : Tendsto (fun n ↦ ∑' k, m n k) atTop (𝓝 1) := by
    simpa [hq.tsum_eq] using key (fun _ ↦ 1) 1 (by simp)
  have hdiff : Tendsto (fun n ↦ ∑' k, w n k * F k - ∑' k, m n k * F k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hm1.const_sub 1).const_mul C)
    filter_upwards [hw0, hwsum] with n h0 hs
    have hm0 : ∀ k, 0 ≤ m n k := fun k ↦ le_min (h0 k) (hq0 k)
    have hms : Summable (m n) :=
      hq.summable.of_nonneg_of_le hm0 fun k ↦ min_le_right _ _
    have hbd : ∀ (v : ℕ → ℝ), Summable v → Summable (fun k ↦ v k * F k) := fun v hv ↦
      Summable.of_norm_bounded (hv.norm.mul_right C) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF k) (norm_nonneg _)
    have hwm : ∀ k, 0 ≤ w n k - m n k := fun k ↦ sub_nonneg.2 (min_le_left _ _)
    have hsub : ∑' k, w n k * F k - ∑' k, m n k * F k = ∑' k, (w n k - m n k) * F k := by
      rw [← (hbd _ hs.summable).tsum_sub (hbd _ hms)]
      exact tsum_congr fun k ↦ by ring
    have hsumC : ∑' k, (w n k - m n k) * C = C * (1 - ∑' k, m n k) := by
      rw [tsum_mul_right, (hs.summable.tsum_sub hms), hs.tsum_eq, mul_comm]
    have hsC : Summable fun k ↦ (w n k - m n k) * C := (hs.summable.sub hms).mul_right C
    have hsF : Summable fun k ↦ (w n k - m n k) * F k := hbd _ (hs.summable.sub hms)
    rw [Real.norm_eq_abs, hsub, abs_le, ← hsumC, ← tsum_neg]
    constructor
    · refine hsC.neg.tsum_le_tsum (fun k ↦ ?_) hsF
      have := (abs_le.1 (hF k)).1
      nlinarith [hwm k]
    · refine hsF.tsum_le_tsum (fun k ↦ ?_) hsC
      exact mul_le_mul_of_nonneg_left (le_of_abs_le (hF k)) (hwm k)
  simpa using (key F C hF).add hdiff

/-- The binomial weights `C(n, k) pᵏ (1 - p)ⁿ⁻ᵏ` sum to one. -/
theorem hasSum_binomial (p : ℝ) (n : ℕ) :
    HasSum (fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) 1 := by
  have h : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      (p + (1 - p)) ^ n := by
    rw [add_pow]; exact sum_congr rfl fun k _ ↦ by ring
  rw [add_sub_cancel, one_pow] at h
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (n + 1))
    (f := fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) fun k hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
      simp
  exact h.symm

/-- `binomSum` as a series. -/
theorem binomSum_eq_tsum (p : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    binomSum p n g = ∑' k, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * g k := by
  rw [binomSum, tsum_eq_sum fun k hk ↦ ?_]
  rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
  simp

/-- **Poisson limit of binomial expectations**: for bounded `F`,
`E_{Bin(n, r/n)} F → ∑ₖ e⁻ʳ rᵏ / k! F k`. -/
theorem tendsto_binomSum_poissonMeasure (r : ℝ≥0) {F : ℕ → ℝ} {C : ℝ} (hF : ∀ k, |F k| ≤ C) :
    Tendsto (fun n : ℕ ↦ binomSum (r / n) n F) atTop
      (𝓝 (∑' k, exp (-r) * r ^ k / k ! * F k)) := by
  simp_rw [binomSum_eq_tsum]
  refine tendsto_tsum_mul_of_tendsto ?_ (.of_forall fun n ↦ hasSum_binomial _ n)
    (hasSum_one_poissonMeasure r) (fun k ↦ ?_) hF
  · filter_upwards [eventually_ge_atTop ⌈(r : ℝ)⌉₊, eventually_gt_atTop 0] with n hn hn0
    have hrn : (r : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn0)]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
    intro k
    have : 0 ≤ 1 - (r : ℝ) / n := by linarith
    positivity
  · refine tendsto_choose_mul_pow_of_tendsto_mul_atTop k ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp

/-! ### Bennett's inequality for the Poisson law -/

/-- **Bennett's inequality for the Poisson law, bounded test functions**: for `t ≥ 0` and a
bounded `g : ℕ → ℝ` with `|g (k + 1) - g k| ≤ 1`,
`∫ exp (t g) dPo(r) ≤ exp (t ∫ g dPo(r) + r (eᵗ - t - 1))`. -/
theorem integral_exp_mul_poissonMeasure_le_of_bounded (r : ℝ≥0) {g : ℕ → ℝ} {C t : ℝ}
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) (hC : ∀ k, |g k| ≤ C) (ht : 0 ≤ t) :
    ∫ k, exp (t * g k) ∂Po(r) ≤ exp (t * ∫ k, g k ∂Po(r) + r * (exp t - t - 1)) := by
  rw [integral_poissonMeasure, integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hL := tendsto_binomSum_poissonMeasure r (F := fun k ↦ exp (t * g k)) (C := exp (t * C))
    fun k ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_abs_le (hC k)) ht)
  have hR := ((continuous_exp.tendsto _).comp
    (((tendsto_binomSum_poissonMeasure r hC).const_mul t).add_const (r * (exp t - t - 1))))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop ⌈(r : ℝ)⌉₊, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hrn : (r : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0']
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h := binomSum_exp_le (div_nonneg r.val_nonneg hn0'.le) hrn ht n g hg
  rwa [mul_div_cancel₀ _ hn0'.ne'] at h

/-- A function `g : ℕ → ℝ` with increments at most `1` grows at most linearly. -/
theorem abs_le_abs_zero_add_of_abs_sub_le_one {g : ℕ → ℝ} (hg : ∀ k, |g (k + 1) - g k| ≤ 1)
    (k : ℕ) :
    |g k| ≤ |g 0| + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := abs_sub_abs_le_abs_sub (g (k + 1)) (g k)
    push_cast
    linarith [hg k]

/-- The Poisson weights are summable against `exp (s (a + k))`. -/
theorem summable_poisson_mul_exp (r : ℝ≥0) (a s : ℝ) :
    Summable fun k : ℕ ↦ exp (-r) * r ^ k / k ! * exp (s * (a + k)) := by
  refine ((TauCeti.Probability.hasSum_pow_poissonMeasure r (exp s)).summable.mul_left
    (exp (s * a))).congr
    fun k ↦ ?_
  rw [mul_add, exp_add, ← exp_natCast_mul, mul_comm (k : ℝ) s]
  ring

/-- Under `Po(r)`, every exponential moment of a function with increments at most `1` is
finite. -/
theorem integrable_exp_mul_poissonMeasure (r : ℝ≥0) {g : ℕ → ℝ} (hg : ∀ k, |g (k + 1) - g k| ≤ 1)
    (s : ℝ) : Integrable (fun k ↦ exp (s * g k)) Po(r) := by
  rw [integrable_poissonMeasure_iff]
  refine (summable_poisson_mul_exp r |g 0| |s|).of_nonneg_of_le (fun k ↦ by positivity)
    fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  calc s * g k ≤ |s * g k| := le_abs_self _
    _ = |s| * |g k| := abs_mul _ _
    _ ≤ |s| * (|g 0| + k) := by gcongr; exact abs_le_abs_zero_add_of_abs_sub_le_one hg k

/-- Under `Po(r)`, a function with increments at most `1` is integrable. -/
theorem integrable_poissonMeasure_of_abs_sub_le_one (r : ℝ≥0) {g : ℕ → ℝ}
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) :
    Integrable g Po(r) := by
  rw [integrable_poissonMeasure_iff]
  refine (summable_poisson_mul_exp r |g 0| 1).of_nonneg_of_le (fun k ↦ by positivity)
    fun k ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [one_mul, Real.norm_eq_abs]
  linarith [abs_le_abs_zero_add_of_abs_sub_le_one hg k, add_one_le_exp (|g 0| + k)]

/-- **Bennett's inequality for the Poisson law**: for `t ≥ 0` and `g : ℕ → ℝ` with
`|g (k + 1) - g k| ≤ 1` (a `1`-Lipschitz function on `ℕ`),
`∫ exp (t g) dPo(r) ≤ exp (t ∫ g dPo(r) + r (eᵗ - t - 1))`. Proved by truncation from
`integral_exp_mul_poissonMeasure_le_of_bounded`. -/
theorem integral_exp_mul_poissonMeasure_le (r : ℝ≥0) {g : ℕ → ℝ}
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ k, exp (t * g k) ∂Po(r) ≤ exp (t * ∫ k, g k ∂Po(r) + r * (exp t - t - 1)) := by
  set gM : ℕ → ℕ → ℝ := fun M k ↦ max (-(M : ℝ)) (min (g k) M)
  have hlip : ∀ M k, |gM M (k + 1) - gM M k| ≤ 1 := fun M k ↦ by
    simp only [gM]
    rw [max_comm, max_comm (-(M : ℝ))]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simpa using hg k
  have hbdd : ∀ M k, |gM M k| ≤ M := fun M k ↦ by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    simp only [gM]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hle : ∀ M k, |gM M k| ≤ |g 0| + k := fun M k ↦ by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    refine le_trans ?_ (abs_le_abs_zero_add_of_abs_sub_le_one hg k)
    simp only [gM]
    rw [abs_le]
    exact ⟨le_max_of_le_right (le_min (neg_abs_le _) (by linarith [abs_nonneg (g k)])),
      max_le (by linarith [abs_nonneg (g k)]) ((min_le_left _ _).trans (le_abs_self _))⟩
  have hlim : ∀ k, ∀ᶠ M in atTop, gM M k = g k := fun k ↦ by
    filter_upwards [eventually_ge_atTop ⌈|g k|⌉₊] with M hM
    have h1 : |g k| ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    simp only [gM]
    rw [min_eq_left (le_of_abs_le h1), max_eq_right (neg_le_of_abs_le h1)]
  have hexp : Tendsto (fun M : ℕ ↦ ∑' k, exp (-r) * r ^ k / k ! * exp (t * gM M k)) atTop
      (𝓝 (∑' k, exp (-r) * r ^ k / k ! * exp (t * g k))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_poisson_mul_exp r |g 0| t)
      (fun k ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun M k ↦ ?_)
    · filter_upwards [hlim k] with M hM
      rw [hM]
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht).trans
        (mul_le_mul_of_nonneg_left (hle M k) ht)
  have hlin : Tendsto (fun M : ℕ ↦ ∑' k, exp (-r) * r ^ k / k ! * gM M k) atTop
      (𝓝 (∑' k, exp (-r) * r ^ k / k ! * g k)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_poisson_mul_exp r |g 0| 1)
      (fun k ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun M k ↦ ?_)
    · filter_upwards [hlim k] with M hM
      rw [hM]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hle M k, add_one_le_exp (|g 0| + k)]
  have key := fun M ↦ integral_exp_mul_poissonMeasure_le_of_bounded r (hlip M) (hbdd M) ht
  simp only [integral_poissonMeasure, smul_eq_mul] at key ⊢
  exact le_of_tendsto_of_tendsto' hexp ((continuous_exp.tendsto _).comp
    ((hlin.const_mul t).add_const _)) key

/-- **Bennett's inequality for the Poisson law**, moment-generating-function form: for `t ≥ 0`
and a `1`-Lipschitz `g : ℕ → ℝ`, `log E exp (t (g - E g)) ≤ r (eᵗ - t - 1)` under `Po(r)`. -/
theorem mgf_sub_integral_poissonMeasure_le (r : ℝ≥0) {g : ℕ → ℝ}
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun k ↦ g k - ∫ j, g j ∂Po(r)) Po(r) t ≤ exp (r * (exp t - t - 1)) := by
  set m := ∫ j, g j ∂Po(r)
  have h : mgf (fun k ↦ g k - m) Po(r) t = (∫ k, exp (t * g k) ∂Po(r)) * exp (-(t * m)) := by
    rw [mgf, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun k ↦ by simp only; rw [← exp_add]; ring_nf)
  rw [h]
  calc _ ≤ exp (t * m + r * (exp t - t - 1)) * exp (-(t * m)) :=
        mul_le_mul_of_nonneg_right (integral_exp_mul_poissonMeasure_le r hg ht) (exp_pos _).le
    _ = exp (r * (exp t - t - 1)) := by rw [← exp_add]; ring_nf

/-! ### Bennett's inequality on `ℕ^ι` -/

/-- A real function whose exponential moments `e^{f}` and `e^{-f}` are integrable is
integrable. -/
theorem _root_.MeasureTheory.integrable_of_integrable_exp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h1 : Integrable (fun x ↦ exp (f x)) μ) (h2 : Integrable (fun x ↦ exp (-f x)) μ) :
    Integrable f μ :=
  (h1.add h2 : Integrable (fun x ↦ exp (f x) + exp (-f x)) μ).mono' hf (.of_forall fun x ↦ by
    change ‖f x‖ ≤ exp (f x) + exp (-f x)
    rw [Real.norm_eq_abs, abs_le]
    have := add_one_le_exp (f x)
    have := add_one_le_exp (-f x)
    have := exp_pos (f x)
    have := exp_pos (-f x)
    constructor <;> linarith)

/-- **Bennett's inequality on `ℕ^{Fin n}`**, together with the finiteness of all exponential
moments, by induction on `n`: for `F` with `|F (x + eᵢ) - F x| ≤ 1` and `t ≥ 0`,
`∫ exp (t F) ≤ exp (t ∫ F + (∑ᵢ rᵢ) (eᵗ - t - 1))` under `⊗ᵢ Po(rᵢ)`. -/
private theorem bennett_pi_fin : ∀ (n : ℕ) (r : Fin n → ℝ≥0) (F : (Fin n → ℕ) → ℝ),
    (∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) →
      (∀ s : ℝ, Integrable (fun x ↦ exp (s * F x)) (Measure.pi fun i ↦ Po(r i))) ∧
      ∀ t : ℝ, 0 ≤ t → ∫ x, exp (t * F x) ∂(Measure.pi fun i ↦ Po(r i)) ≤
        exp (t * ∫ x, F x ∂(Measure.pi fun i ↦ Po(r i)) + (∑ i, (r i : ℝ)) * (exp t - t - 1))
  | 0, r, F, _ => by
    refine ⟨fun s ↦ .of_finite, fun t _ ↦ ?_⟩
    rw [integral_unique, integral_unique]
    simp
  | n + 1, r, F, hF => by
    set Q := Po(r 0)
    set r' : Fin n → ℝ≥0 := fun j ↦ r (Fin.succAbove 0 j)
    set Pn := Measure.pi fun j ↦ Po(r' j)
    have hmp := measurePreserving_piFinSuccAbove (fun i ↦ Po(r i)) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℕ) 0
    set G : ℕ × (Fin n → ℕ) → ℝ := fun p ↦ F (e.symm p)
    have hGe : ∀ x, G (e x) = F x := fun x ↦ by simp [G]
    have hG : ∀ k y, G (k, y) = F (Fin.cons k y) := fun k y ↦ by
      simp [G, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hk : ∀ y k, |G (k + 1, y) - G (k, y)| ≤ 1 := fun y k ↦ by
      have := hF (Fin.cons k y) 0
      rwa [Fin.update_cons_zero, Fin.cons_zero, ← hG, ← hG] at this
    have hy : ∀ k y j, |G (k, Function.update y j (y j + 1)) - G (k, y)| ≤ 1 := fun k y j ↦ by
      have := hF (Fin.cons k y) j.succ
      rwa [Fin.cons_succ, ← Fin.cons_update, ← hG, ← hG] at this
    have hsec1 : ∀ y, Integrable (fun k ↦ G (k, y)) Q := fun y ↦
      integrable_poissonMeasure_of_abs_sub_le_one _ (hk y)
    set H : (Fin n → ℕ) → ℝ := fun y ↦ ∫ k, G (k, y) ∂Q
    have hH : ∀ y j, |H (Function.update y j (y j + 1)) - H y| ≤ 1 := fun y j ↦ by
      simp only [H]
      rw [← integral_sub (hsec1 _) (hsec1 _)]
      have := norm_integral_le_of_norm_le_const (μ := Q) (C := 1)
        (f := fun k ↦ G (k, Function.update y j (y j + 1)) - G (k, y))
        (.of_forall fun k ↦ by rw [Real.norm_eq_abs]; exact hy k y j)
      simpa using this
    obtain ⟨ihI, ihB⟩ := bennett_pi_fin n r' H hH
    have hprod : ∀ s, Integrable (fun p ↦ exp (s * G p)) (Q.prod Pn) := by
      intro s
      have hC := integrable_exp_mul_poissonMeasure (r 0) (g := fun k : ℕ ↦ (k : ℝ))
        (fun k ↦ by push_cast; simp) |s|
      refine (integrable_prod_iff' Measurable.of_discrete.aestronglyMeasurable).2
        ⟨.of_forall fun y ↦ integrable_exp_mul_poissonMeasure (r 0) (hk y) s, ?_⟩
      refine (((bennett_pi_fin n r' (fun y ↦ G (0, y)) (hy 0)).1 s).mul_const
        (∫ k : ℕ, exp (|s| * k) ∂Q)).mono' Measurable.of_discrete.aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        ← integral_const_mul]
      refine integral_mono (integrable_exp_mul_poissonMeasure (r 0) (hk y) s).norm
        (hC.const_mul _) fun k ↦ ?_
      change ‖exp (s * G (k, y))‖ ≤ exp (s * G (0, y)) * exp (|s| * k)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
      refine exp_le_exp.2 ?_
      have h1 := abs_le_abs_zero_add_of_abs_sub_le_one (g := fun k ↦ G (k, y) - G (0, y))
        (fun k ↦ by simpa using hk y k) k
      simp only [sub_self, abs_zero, zero_add] at h1
      have h2 : s * (G (k, y) - G (0, y)) ≤ |s| * k :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg s))
      linarith
    have hGint : Integrable G (Q.prod Pn) :=
      MeasureTheory.integrable_of_integrable_exp Measurable.of_discrete.aestronglyMeasurable
        (by simpa using hprod 1) (by simpa using hprod (-1))
    refine ⟨fun s ↦ ?_, fun t ht ↦ ?_⟩
    · exact ((hmp.integrable_comp_emb e.measurableEmbedding).2 (hprod s)).congr
        (.of_forall fun x ↦ by simp only [Function.comp_apply, hGe])
    · have hE := hmp.integral_comp' (fun p ↦ exp (t * G p))
      have hI := hmp.integral_comp' G
      simp only [hGe] at hE hI
      rw [hE, hI, integral_prod_symm _ (hprod t), integral_prod_symm _ hGint]
      calc ∫ y, ∫ k, exp (t * G (k, y)) ∂Q ∂Pn
          ≤ ∫ y, exp (r 0 * (exp t - t - 1)) * exp (t * H y) ∂Pn :=
            integral_mono (hprod t).integral_prod_right ((ihI t).const_mul _) fun y ↦
              (integral_exp_mul_poissonMeasure_le (r 0) (hk y) ht).trans_eq
                (by rw [← exp_add]; congr 1; ring)
        _ = exp (r 0 * (exp t - t - 1)) * ∫ y, exp (t * H y) ∂Pn := integral_const_mul _ _
        _ ≤ exp (r 0 * (exp t - t - 1)) *
            exp (t * ∫ y, H y ∂Pn + (∑ j, (r' j : ℝ)) * (exp t - t - 1)) := by
            gcongr; exact ihB t ht
        _ = _ := by
            rw [← exp_add, Fin.sum_univ_succAbove (fun i ↦ (r i : ℝ)) 0]
            congr 1
            ring

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bennett's inequality on `ℕ^ι`** for a finite index type `ι`, with the finiteness of all
exponential moments: the case `Fin n` (`bennett_pi_fin`) transported along `ι ≃ Fin n`. -/
private theorem bennett_pi (r : ι → ℝ≥0) {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) :
    (∀ s : ℝ, Integrable (fun x ↦ exp (s * F x)) (Measure.pi fun i ↦ Po(r i))) ∧
      ∀ t : ℝ, 0 ≤ t → ∫ x, exp (t * F x) ∂(Measure.pi fun i ↦ Po(r i)) ≤
        exp (t * ∫ x, F x ∂(Measure.pi fun i ↦ Po(r i)) + (∑ i, (r i : ℝ)) * (exp t - t - 1)) := by
  set e := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun i : ι ↦ Po(r i)) e
  set eqv := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℕ) e
  have heqv : ∀ y i, eqv y i = y (e.symm i) := fun y i ↦ by
    have := Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℕ) e y (e.symm i)
    rw [e.apply_symm_apply] at this
    rw [MeasurableEquiv.coe_piCongrLeft, this]
  have hG : ∀ y j, |F (eqv (Function.update y j (y j + 1))) - F (eqv y)| ≤ 1 := fun y j ↦ by
    have hu : eqv (Function.update y j (y j + 1)) =
        Function.update (eqv y) (e j) (eqv y (e j) + 1) := by
      funext i
      rw [heqv, heqv, e.symm_apply_apply]
      by_cases h : i = e j
      · subst h
        simp
      · rw [Function.update_of_ne h, Function.update_of_ne (fun h' ↦ h (by rw [← h']; simp)),
          heqv]
    rw [hu]
    exact hF _ _
  obtain ⟨hI, hB⟩ := bennett_pi_fin _ (fun j ↦ r (e j)) (fun y ↦ F (eqv y)) hG
  refine ⟨fun s ↦ (hmp.integrable_comp_emb eqv.measurableEmbedding).1 (hI s), fun t ht ↦ ?_⟩
  rw [← hmp.integral_comp' (fun x ↦ exp (t * F x)), ← hmp.integral_comp' F,
    ← e.sum_comp (fun i ↦ (r i : ℝ))]
  exact hB t ht

/-- Under `⊗ᵢ Po(rᵢ)`, every exponential moment of a function with `|F (x + eᵢ) - F x| ≤ 1`
is finite. -/
theorem integrable_exp_mul_pi_poissonMeasure (r : ι → ℝ≥0) {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) (s : ℝ) :
    Integrable (fun x ↦ exp (s * F x)) (Measure.pi fun i ↦ Po(r i)) :=
  (bennett_pi r hF).1 s

/-- Under `⊗ᵢ Po(rᵢ)`, a function with `|F (x + eᵢ) - F x| ≤ 1` is integrable. -/
theorem integrable_pi_poissonMeasure_of_abs_sub_le_one (r : ι → ℝ≥0) {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) :
    Integrable F (Measure.pi fun i ↦ Po(r i)) :=
  MeasureTheory.integrable_of_integrable_exp Measurable.of_discrete.aestronglyMeasurable
    (by simpa using integrable_exp_mul_pi_poissonMeasure r hF 1)
    (by simpa using integrable_exp_mul_pi_poissonMeasure r hF (-1))

/-- **Bennett's inequality for products of Poisson laws**: for `t ≥ 0` and `F : ℕ^ι → ℝ` with
`|F (x + eᵢ) - F x| ≤ 1` for all `x, i`,
`∫ exp (t F) ≤ exp (t ∫ F + (∑ᵢ rᵢ) (eᵗ - t - 1))` under `⊗ᵢ Po(rᵢ)`. -/
theorem integral_exp_mul_pi_poissonMeasure_le (r : ι → ℝ≥0) {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, exp (t * F x) ∂(Measure.pi fun i ↦ Po(r i)) ≤
      exp (t * ∫ x, F x ∂(Measure.pi fun i ↦ Po(r i)) + (∑ i, (r i : ℝ)) * (exp t - t - 1)) :=
  (bennett_pi r hF).2 t ht

/-- **Bennett's inequality for products of Poisson laws**, moment-generating-function form:
`log E exp (t (F - E F)) ≤ (∑ᵢ rᵢ) (eᵗ - t - 1)` for `t ≥ 0` under `⊗ᵢ Po(rᵢ)`. -/
theorem mgf_sub_integral_pi_poissonMeasure_le (r : ι → ℝ≥0) {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun x ↦ F x - ∫ y, F y ∂(Measure.pi fun i ↦ Po(r i))) (Measure.pi fun i ↦ Po(r i)) t ≤
      exp ((∑ i, (r i : ℝ)) * (exp t - t - 1)) := by
  set P := Measure.pi fun i ↦ Po(r i)
  set m := ∫ y, F y ∂P
  have h : mgf (fun x ↦ F x - m) P t = (∫ x, exp (t * F x) ∂P) * exp (-(t * m)) := by
    rw [mgf, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only; rw [← exp_add]; ring_nf)
  rw [h]
  calc _ ≤ exp (t * m + (∑ i, (r i : ℝ)) * (exp t - t - 1)) * exp (-(t * m)) :=
        mul_le_mul_of_nonneg_right (integral_exp_mul_pi_poissonMeasure_le r hF ht) (exp_pos _).le
    _ = exp ((∑ i, (r i : ℝ)) * (exp t - t - 1)) := by rw [← exp_add]; ring_nf

end Pi

/-! ### Functionals of finitely many cell counts of a Poisson random measure -/

section PoissonLaw

variable {ι : Type*} {X : Type*} [MeasurableSpace X]

/-- The counts `(⌊ξ(Aᵢ)⌋)ᵢ` of a measure `ξ` on the cells `Aᵢ`. -/
noncomputable def cellCounts (A : ι → Set X) (ξ : Measure X) : ι → ℕ :=
  fun i ↦ ⌊(ξ (A i)).toNNReal⌋₊

/-- The cell counts are measurable. -/
theorem measurable_cellCounts {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (cellCounts A) :=
  measurable_pi_iff.2 fun i ↦ (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (Measure.measurable_coe (hA i))

variable [Fintype ι]

/-- Under the law of a Poisson random measure of finite intensity `Λ`, the counts on disjoint
measurable cells `Aᵢ` have law `⊗ᵢ Po(Λ(Aᵢ))`. -/
theorem hasLaw_cellCounts (Λ : Measure X) [IsFiniteMeasure Λ] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    HasLaw (cellCounts A) (Measure.pi fun i ↦ Po((Λ (A i)).toNNReal)) Λ.poissonLaw := by
  have h := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hind := (h.iIndepFun_eval hA hd).comp (fun _ v ↦ ⌊v.toNNReal⌋₊)
    fun _ ↦ Nat.measurable_floor.comp ENNReal.measurable_toNNReal
  exact hind.hasLaw_pi fun i ↦ h.hasLaw_natFloor (hA i) (measure_lt_top Λ _)

/-- The total intensity of disjoint cells is at most `Λ(X)`. -/
private theorem sum_toReal_le_toReal_univ (Λ : Measure X) [IsFiniteMeasure Λ] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∑ i, ((Λ (A i)).toNNReal : ℝ) ≤ (Λ Set.univ).toReal := by
  simp only [ENNReal.coe_toNNReal_eq_toReal]
  have hU : Λ (⋃ i, A i) = ∑ i, Λ (A i) := by rw [measure_iUnion hd hA, tsum_fintype]
  rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top Λ _, ← hU]
  exact ENNReal.toReal_mono (measure_ne_top Λ _) (measure_mono (Set.subset_univ _))

variable [DecidableEq ι]

/-- **Bennett's inequality transported along a law**: if `Y` has law `⊗ᵢ Po(rᵢ)` under `P`,
then `log E exp (t (F(Y) - E F(Y))) ≤ (∑ᵢ rᵢ) (eᵗ - t - 1)` for `t ≥ 0` and `F` with
`|F (x + eᵢ) - F x| ≤ 1`. -/
theorem mgf_sub_integral_comp_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ι → ℕ} {r : ι → ℝ≥0} (hY : HasLaw Y (Measure.pi fun i ↦ Po(r i)) P)
    {F : (ι → ℕ) → ℝ} (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    mgf (fun ω ↦ F (Y ω) - ∫ ω', F (Y ω') ∂P) P t ≤
      exp ((∑ i, (r i : ℝ)) * (exp t - t - 1)) := by
  have hm : ∫ ω, F (Y ω) ∂P = ∫ y, F y ∂(Measure.pi fun i ↦ Po(r i)) :=
    hY.integral_comp Measurable.of_discrete.aestronglyMeasurable
  rw [mgf, hm]
  exact (hY.integral_comp (f := fun y ↦
    exp (t * (F y - ∫ y, F y ∂(Measure.pi fun i ↦ Po(r i)))))
    Measurable.of_discrete.aestronglyMeasurable).trans_le
      (mgf_sub_integral_pi_poissonMeasure_le r hF ht)

/-- **Bennett's inequality for a Poisson random measure**, for functionals of the counts on
finitely many disjoint cells: if `Λ` is finite, the `Aᵢ` are disjoint and measurable and
`|F (x + eᵢ) - F x| ≤ 1`, then under the Poisson law `π_Λ`, for `t ≥ 0`,
`log E exp (t (Φ - E Φ)) ≤ (∑ᵢ Λ(Aᵢ)) (eᵗ - t - 1)` with `Φ(ξ) = F(ξ(A₁), …, ξ(Aₙ))`. -/
theorem mgf_sub_integral_cellCounts_le (Λ : Measure X) [IsFiniteMeasure Λ] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    {F : (ι → ℕ) → ℝ} (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    mgf (fun ξ ↦ F (cellCounts A ξ) - ∫ ξ', F (cellCounts A ξ') ∂Λ.poissonLaw) Λ.poissonLaw t ≤
      exp ((∑ i, ((Λ (A i)).toNNReal : ℝ)) * (exp t - t - 1)) :=
  mgf_sub_integral_comp_le_of_hasLaw (hasLaw_cellCounts Λ hA hd) hF ht

omit [Fintype ι] in
/-- **Bennett's inequality for a Poisson random measure**, with the total intensity:
`log E exp (t (Φ - E Φ)) ≤ Λ(X) (eᵗ - t - 1)` for `t ≥ 0`, `Φ(ξ) = F(ξ(A₁), …, ξ(Aₙ))`. -/
theorem mgf_sub_integral_cellCounts_le_univ [Finite ι] (Λ : Measure X) [IsFiniteMeasure Λ]
    {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    {F : (ι → ℕ) → ℝ} (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    mgf (fun ξ ↦ F (cellCounts A ξ) - ∫ ξ', F (cellCounts A ξ') ∂Λ.poissonLaw) Λ.poissonLaw t ≤
      exp ((Λ Set.univ).toReal * (exp t - t - 1)) := by
  have := Fintype.ofFinite ι
  refine (mgf_sub_integral_cellCounts_le Λ hA hd hF ht).trans (exp_le_exp.2 ?_)
  have : 0 ≤ exp t - t - 1 := by linarith [add_one_le_exp t]
  exact mul_le_mul_of_nonneg_right (sum_toReal_le_toReal_univ Λ hA hd) this

end PoissonLaw

end ProbabilityTheory
