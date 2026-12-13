/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Feller's converse to the Lindeberg theorem

Let `X n i`, for `n : ℕ` and `i : ι n` with `ι n` finite, be real random variables, the `n`th row
living on a probability space `(Ω n, P n)`, such that

* for each `n`, the row `X n` is independent;
* each `X n i` is centred and square integrable;
* the row variances sum to `1` for all large `n`;
* the array is **infinitesimal**: `maxᵢ Var[X n i] → 0`.

If the row sums `∑ i, X n i` converge in distribution to the standard Gaussian law, then the
**Lindeberg condition** holds: for every `ε > 0`, `∑ i, E[X n i ^ 2; ε ≤ |X n i|] → 0`. Together
with the Lindeberg–Feller theorem of Tau Ceti
(`ProbabilityTheory.HasLaw.tendstoInDistribution_sum_of_lindeberg`), this gives the
characterisation: for an infinitesimal array, the central limit theorem holds if and only if the
Lindeberg condition holds.

## Main results

* `ProbabilityTheory.norm_charFun_sub_one_le`: `‖φ_X t - 1‖ ≤ 2 t² E[X²]` for a
  centred `X ∈ L²`;
* `ProbabilityTheory.re_charFun_map`: `Re φ_X t = E[cos (t X)]`;
* `ProbabilityTheory.lindeberg_of_tendstoInDistribution_sum`: **Feller's theorem**,
  the Lindeberg condition is necessary;
* `ProbabilityTheory.tendstoInDistribution_sum_iff_lindeberg`: the Lindeberg–Feller
  characterisation for infinitesimal arrays;
* `ProbabilityTheory.tendstoInDistribution_sum_bernoulli_iff`: its explicit form for weighted
  sums of independent centred `{0, 1}` variables.

## Implementation notes

The proof is the characteristic function argument found in Billingsley (Section 27, the converse
to the Lindeberg theorem) and Durrett (Section 3.4). Write `φᵢ = φ_{X n i}(t)` and
`wᵢ = φᵢ - 1`. The infinitesimality gives `maxᵢ ‖wᵢ‖ → 0` and `∑ᵢ ‖wᵢ‖ ≤ 2 t²`, so
`‖∏ᵢ φᵢ - exp (∑ᵢ wᵢ)‖ ≤ ∑ᵢ ‖wᵢ‖² → 0`. Since `∏ᵢ φᵢ → exp (-t² / 2)`, taking norms gives
`Re ∑ᵢ wᵢ → -t² / 2`, that is `∑ᵢ E[t² X n i ² / 2 - (1 - cos (t X n i))] → 0`. The integrand is
nonnegative, and at least `(t² / 2 - 2 / ε²) X n i ²` where `ε ≤ |X n i|`. One value of `t`, with
`t² / 2 - 2 / ε² ≥ 1`, suffices for each `ε`. No complex logarithm is needed.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 27.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Section 3.4.
* W. Feller, Über den zentralen Grenzwertsatz der Wahrscheinlichkeitsrechnung,
  *Mathematische Zeitschrift* 40 (1936), 521–559, doi:10.1007/BF01218878.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology

namespace ProbabilityTheory

section OneVariable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

/-- The characteristic function of a centred square-integrable `X` is within `2 t² E[X²]` of
`1`. -/
theorem norm_charFun_sub_one_le (hX : MemLp X 2 P) (h0 : P[X] = 0) (t : ℝ) :
    ‖charFun (P.map X) t - 1‖ ≤ 2 * t ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
  have h := hX.norm_charFun_sub_one_sub_le h0 t le_rfl
  simp only [abs_nonneg, Set.ofPred_true, Set.indicator_univ, mul_zero, zero_div] at h
  set σ := ∫ ω, X ω ^ 2 ∂P
  have hσ : 0 ≤ σ := integral_nonneg fun ω ↦ sq_nonneg _
  have hq : ‖((t ^ 2 * σ / 2 : ℝ) : ℂ)‖ = t ^ 2 * σ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖charFun (P.map X) t - 1‖
      = ‖(charFun (P.map X) t - (1 - (t : ℂ) ^ 2 * (σ : ℂ) / 2)) -
          ((t ^ 2 * σ / 2 : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ ‖charFun (P.map X) t - (1 - (t : ℂ) ^ 2 * (σ : ℂ) / 2)‖ +
          ‖((t ^ 2 * σ / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * t ^ 2 * σ := by
        rw [hq]
        have : 0 ≤ t ^ 2 * σ := by positivity
        linarith

/-- The real part of the characteristic function of `X` at `t` is `E[cos (t X)]`. -/
theorem re_charFun_map (hX : AEMeasurable X P) (t : ℝ) :
    (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
  have hint : Integrable (fun ω ↦ Complex.exp (↑(t * X ω) * Complex.I)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (Complex.continuous_exp.comp_aestronglyMeasurable
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hX.const_mul t).aestronglyMeasurable)).mul_const _))
    · exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFun_apply_real, integral_map hX (by fun_prop)]
  have h := integral_re hint
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  simp only [Complex.ofReal_mul]

end OneVariable

section Estimates

/-- If `‖zᵢ‖ ≤ 1` and `‖zᵢ - 1‖ ≤ 1`, the product of the `zᵢ` is within `∑ᵢ ‖zᵢ - 1‖²` of
`exp (∑ᵢ (zᵢ - 1))`. -/
theorem norm_prod_sub_exp_sum_le {ι : Type*} (s : Finset ι) {z : ι → ℂ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hz1 : ∀ i ∈ s, ‖z i - 1‖ ≤ 1) :
    ‖∏ i ∈ s, z i - Complex.exp (∑ i ∈ s, (z i - 1))‖ ≤ ∑ i ∈ s, ‖z i - 1‖ ^ 2 := by
  rw [Complex.exp_sum]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub s hz fun i hi ↦ ?_).trans
    (Finset.sum_le_sum fun i hi ↦ ?_)
  · rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, Complex.one_re, sub_nonpos]
    exact (Complex.re_le_norm _).trans (hz i hi)
  · have h := Complex.norm_exp_sub_one_sub_id_le (hz1 i hi)
    rw [← norm_neg]
    convert h using 2
    ring

/-- Pointwise inequality behind Feller's theorem: `t² x² / 2 - (1 - cos (t x))` is nonnegative,
and at least `(t² / 2 - 2 / ε²) x²` where `ε ≤ |x|`. -/
theorem mul_indicator_le_sq_div_two_sub_one_sub_cos {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    (t ^ 2 / 2 - 2 / ε ^ 2) * ({y : ℝ | ε ≤ |y|}.indicator (fun y ↦ y ^ 2) x) ≤
      t ^ 2 * x ^ 2 / 2 - (1 - Real.cos (t * x)) := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t * x)
  by_cases hx : ε ≤ |x|
  · rw [Set.indicator_of_mem (s := {y : ℝ | ε ≤ |y|}) hx]
    have hcos1 := Real.neg_one_le_cos (t * x)
    have hε2 : ε ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hε.le hx 2
    have h2 : 2 ≤ 2 / ε ^ 2 * x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith
  · rw [Set.indicator_of_notMem (s := {y : ℝ | ε ≤ |y|}) hx, mul_zero]
    rw [mul_pow] at hcos
    linarith

end Estimates

section Feller

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → ℝ}

/-- **Feller's theorem** (necessity of the Lindeberg condition). Let `X n i`, `i : ι n`, be a
triangular array of real random variables, the `n`th row on its own probability space
`(Ω n, P n)`. Suppose the rows are independent, centred and square integrable, with row variances
summing to `1` for all large `n`, and that the array is infinitesimal: for every `δ > 0`,
eventually `Var[X n i] ≤ δ` for all `i`. If the row sums converge in distribution to a standard
Gaussian random variable `Y`, then the Lindeberg condition
`∑ i, E[X n i ^ 2; ε ≤ |X n i|] → 0` holds for every `ε > 0`. -/
theorem lindeberg_of_tendstoInDistribution_sum {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {X : (n : ℕ) → ι n → Ω n → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P')
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (h0 : ∀ n i, (P n)[X n i] = 0)
    (hvar : ∀ᶠ n in atTop, ∑ i, Var[X n i; P n] = 1)
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, Var[X n i; P n] ≤ δ)
    (hclt : TendstoInDistribution (fun n ω ↦ ∑ i, X n i ω) atTop Y P P') :
    ∀ ε > 0, Tendsto
      (fun n ↦ ∑ i, (P n)[{ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)]) atTop
        (𝓝 0) := by
  intro ε hε
  have hm n i : AEMeasurable (X n i) (P n) := (hL2 n i).aestronglyMeasurable.aemeasurable
  have hV n i : Var[X n i; P n] = ∫ ω, X n i ω ^ 2 ∂(P n) :=
    variance_of_integral_eq_zero (hm n i) (h0 n i)
  set t : ℝ := 2 / ε + 2 with ht
  set c : ℝ := t ^ 2 / 2 - 2 / ε ^ 2 with hc_def
  have hc : 1 ≤ c := by
    have : c = 4 / ε + 2 := by
      rw [hc_def, ht]
      field_simp
      ring
    rw [this]
    have : 0 ≤ 4 / ε := by positivity
    linarith
  set w : (n : ℕ) → ι n → ℂ := fun n i ↦ charFun ((P n).map (X n i)) t - 1 with hw
  have hw_le n i : ‖w n i‖ ≤ 2 * t ^ 2 * Var[X n i; P n] := by
    rw [hV]
    exact norm_charFun_sub_one_le (hL2 n i) (h0 n i) t
  -- the product of the characteristic functions tends to `exp (-t² / 2)`
  have hprod : Tendsto (fun n ↦ ∏ i, charFun ((P n).map (X n i)) t) atTop
      (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hclt.tendsto t
    have key n : charFun ((P n).map fun ω ↦ ∑ i, X n i ω) t =
        ∏ i, charFun ((P n).map (X n i)) t := by
      rw [(hindep n).charFun_map_fun_sum_eq_prod (hm n), Finset.prod_apply]
    have hG : charFun (gaussianReal 0 1) t = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [charFun_gaussianReal]
      push_cast
      ring_nf
    simpa only [ProbabilityMeasure.coe_mk, key, hY.map_eq, hG] using h
  -- `exp (∑ᵢ wᵢ)` is close to the product
  have hclose : Tendsto (fun n ↦ ∏ i, charFun ((P n).map (X n i)) t -
      Complex.exp (∑ i, w n i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    set A : ℝ := 2 * t ^ 2 + 1
    have hA : 0 < A := by positivity
    set δ : ℝ := min (1 / A) (η / (A ^ 2 + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδA : A * δ ≤ 1 := by
      calc A * δ ≤ A * (1 / A) := mul_le_mul_of_nonneg_left (min_le_left _ _) hA.le
        _ = 1 := by field_simp
    have hδη : A ^ 2 * δ < η := by
      calc A ^ 2 * δ ≤ A ^ 2 * (η / (A ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    filter_upwards [hvar, hmax δ hδ0] with n hn hδn
    have hw1 n i (hi : Var[X n i; P n] ≤ δ) : ‖w n i‖ ≤ A * δ := by
      refine (hw_le n i).trans ?_
      have : 0 ≤ Var[X n i; P n] := variance_nonneg _ _
      nlinarith
    have hb := norm_prod_sub_exp_sum_le (Finset.univ : Finset (ι n))
      (z := fun i ↦ charFun ((P n).map (X n i)) t) (fun i _ ↦ norm_charFun_le_one t)
      (fun i _ ↦ (hw1 n i (hδn i)).trans hδA)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    refine hb.trans_lt (lt_of_le_of_lt ?_ hδη)
    calc ∑ i, ‖charFun ((P n).map (X n i)) t - 1‖ ^ 2
        ≤ ∑ i, (A * δ) * (A * Var[X n i; P n]) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sq]
          have h1 := hw1 n i (hδn i)
          have h2 : ‖w n i‖ ≤ A * Var[X n i; P n] := (hw_le n i).trans (by
            have : 0 ≤ Var[X n i; P n] := variance_nonneg _ _
            nlinarith)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = A ^ 2 * δ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hn]
          ring
  have hexp : Tendsto (fun n ↦ Complex.exp (∑ i, w n i)) atTop
      (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have := hprod.sub hclose
    simpa only [sub_sub_cancel, sub_zero] using this
  -- taking norms, `Re ∑ᵢ wᵢ → -t² / 2`
  have hre : Tendsto (fun n ↦ (∑ i, w n i).re) atTop (𝓝 (-(t ^ 2 / 2))) := by
    have h1 := (continuous_norm.tendsto _).comp hexp
    simp only [Function.comp_def, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 := ((Real.continuousAt_log (Real.exp_pos (-(t ^ 2 / 2))).ne').tendsto).comp h1
    simpa only [Function.comp_def, Real.log_exp] using h2
  -- the Lindeberg sum is bounded by `t² / 2 + Re ∑ᵢ wᵢ`
  set L : ℕ → ℝ := fun n ↦
    ∑ i, (P n)[{ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)] with hL
  have hL0 n : 0 ≤ L n := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hbound : ∀ᶠ n in atTop, L n ≤ t ^ 2 / 2 + (∑ i, w n i).re := by
    filter_upwards [hvar] with n hn
    have hcos i : Integrable (fun ω ↦ Real.cos (t * X n i ω)) (P n) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact Real.continuous_cos.comp_aestronglyMeasurable
          ((hm n i).const_mul t).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    have hsq i : Integrable (fun ω ↦ X n i ω ^ 2) (P n) := (hL2 n i).integrable_sq
    have hq i : Integrable (fun ω ↦ t ^ 2 * X n i ω ^ 2 / 2) (P n) :=
      ((hsq i).const_mul (t ^ 2)).div_const 2
    have hc1 i : Integrable (fun ω ↦ 1 - Real.cos (t * X n i ω)) (P n) :=
      (integrable_const 1).sub (hcos i)
    have hre_w : (∑ i, w n i).re = ∑ i, (∫ ω, Real.cos (t * X n i ω) ∂(P n) - 1) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw, Complex.sub_re, Complex.one_re, re_charFun_map (hm n i)]
    have hrhs : t ^ 2 / 2 + (∑ i, w n i).re = ∑ i, ∫ ω, (t ^ 2 * X n i ω ^ 2 / 2 -
        (1 - Real.cos (t * X n i ω))) ∂(P n) := by
      rw [hre_w]
      have hsum : ∑ i, ∫ ω, X n i ω ^ 2 ∂(P n) = 1 := by
        rw [← hn]
        exact Finset.sum_congr rfl fun i _ ↦ (hV n i).symm
      have hi i : ∫ ω, (t ^ 2 * X n i ω ^ 2 / 2 - (1 - Real.cos (t * X n i ω))) ∂(P n) =
          t ^ 2 / 2 * ∫ ω, X n i ω ^ 2 ∂(P n) + (∫ ω, Real.cos (t * X n i ω) ∂(P n) - 1) := by
        rw [integral_sub (hq i) (hc1 i), integral_sub (integrable_const 1) (hcos i),
          integral_div, integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring
      simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      ring
    rw [hrhs]
    calc L n ≤ c * L n := le_mul_of_one_le_left (hL0 n) hc
      _ = ∑ i, ∫ ω, c * ({ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)) ω ∂(P n) := by
          rw [hL, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ ↦ integral_mono ?_ ?_ fun ω ↦ ?_
          · exact ((hL2 n i).integrable_indicator_sq ε).const_mul c
          · exact (hq i).sub (hc1 i)
          · have h := mul_indicator_le_sq_div_two_sub_one_sub_cos hε t (X n i ω)
            have he : ({ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)) ω =
                ({y : ℝ | ε ≤ |y|}.indicator (fun y ↦ y ^ 2)) (X n i ω) := by
              by_cases hx : ε ≤ |X n i ω|
              · rw [Set.indicator_of_mem (s := {ω | ε ≤ |X n i ω|}) hx,
                  Set.indicator_of_mem (s := {y : ℝ | ε ≤ |y|}) hx]
              · rw [Set.indicator_of_notMem (s := {ω | ε ≤ |X n i ω|}) hx,
                  Set.indicator_of_notMem (s := {y : ℝ | ε ≤ |y|}) hx]
            rw [he]
            exact h
  have hlim : Tendsto (fun n ↦ t ^ 2 / 2 + (∑ i, w n i).re) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := t ^ 2 / 2)).add hre
    simpa only [add_neg_cancel] using this
  exact squeeze_zero' (Eventually.of_forall hL0) hbound hlim

/-- **Lindeberg–Feller theorem**, both directions. For a triangular array of independent, centred,
square-integrable rows with row variances eventually summing to `1` and infinitesimal variances
(`maxᵢ Var[X n i] → 0`), the row sums converge in distribution to the standard Gaussian law if and
only if the Lindeberg condition holds. Sufficiency is Tau Ceti's
`ProbabilityTheory.HasLaw.tendstoInDistribution_sum_of_lindeberg`, necessity is
`lindeberg_of_tendstoInDistribution_sum`. -/
theorem tendstoInDistribution_sum_iff_lindeberg {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {X : (n : ℕ) → ι n → Ω n → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P')
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (h0 : ∀ n i, (P n)[X n i] = 0)
    (hvar : ∀ᶠ n in atTop, ∑ i, Var[X n i; P n] = 1)
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, Var[X n i; P n] ≤ δ) :
    TendstoInDistribution (fun n ω ↦ ∑ i, X n i ω) atTop Y P P' ↔
      ∀ ε > 0, Tendsto
        (fun n ↦ ∑ i, (P n)[{ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)]) atTop
          (𝓝 0) :=
  ⟨lindeberg_of_tendstoInDistribution_sum hY hindep hL2 h0 hvar hmax,
    hY.tendstoInDistribution_sum_of_lindeberg hindep hL2 h0 hvar⟩

end Feller

section Bernoulli

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]

/-- For a `{0, 1}`-valued `B` of mean `p`, `E[B c + (1 - B) d] = p c + (1 - p) d`. -/
theorem integral_zero_one_affine {B : Ω₀ → ℝ} (hB : Measurable B) (h01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    {p : ℝ} (hp : μ[B] = p) (c d : ℝ) :
    ∫ ω, (B ω * c + (1 - B ω) * d) ∂μ = p * c + (1 - p) * d := by
  have hi : Integrable B μ := Integrable.of_bound hB.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rcases h01 ω with h | h <;> simp [h])
  have hi1 : Integrable (fun ω ↦ 1 - B ω) μ := (integrable_const 1).sub hi
  rw [integral_add (hi.mul_const c) (hi1.mul_const d),
    integral_mul_const, integral_mul_const, integral_sub (integrable_const 1) hi, hp]
  simp

end Bernoulli

section BernoulliArray

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → ℝ}

/-- **Lindeberg–Feller for weighted Bernoulli sums.** Let `B n i`, `i : ι n`, be independent
`{0, 1}`-valued random variables with means `p n i`, and `a n i` real weights, with
`∑ᵢ a² p (1 - p) = 1` eventually and `maxᵢ a² p (1 - p) → 0`. Then
`∑ᵢ a n i (B n i - p n i)` converges in distribution to the standard Gaussian law if and only if,
for every `ε > 0`,
`∑ᵢ a² p (1 - p) ((1 - p) 𝟙{ε ≤ |a| (1 - p)} + p 𝟙{ε ≤ |a| p}) → 0`.
The Lindeberg sum of each centred two-point variable `a (B - p)` is computed explicitly. -/
theorem tendstoInDistribution_sum_bernoulli_iff {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {B : (n : ℕ) → ι n → Ω n → ℝ} {a p : (n : ℕ) → ι n → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P')
    (hindep : ∀ n, iIndepFun (B n) (P n))
    (hB : ∀ n i, Measurable (B n i))
    (h01 : ∀ n i ω, B n i ω = 0 ∨ B n i ω = 1)
    (hp : ∀ n i, (P n)[B n i] = p n i)
    (hvar : ∀ᶠ n in atTop, ∑ i, a n i ^ 2 * (p n i * (1 - p n i)) = 1)
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, a n i ^ 2 * (p n i * (1 - p n i)) ≤ δ) :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * (B n i ω - p n i)) atTop Y P P' ↔
      ∀ ε > 0, Tendsto (fun n ↦ ∑ i, a n i ^ 2 * (p n i * (1 - p n i)) *
        ((1 - p n i) * (if ε ≤ |a n i| * (1 - p n i) then 1 else 0) +
          p n i * (if ε ≤ |a n i| * p n i then 1 else 0))) atTop (𝓝 0) := by
  set Z : (n : ℕ) → ι n → Ω n → ℝ := fun n i ω ↦ a n i * (B n i ω - p n i) with hZ
  have hZm n i : Measurable (Z n i) := ((hB n i).sub_const _).const_mul _
  have hZindep n : iIndepFun (Z n) (P n) := by
    have h := (hindep n).comp (fun (i : ι n) (x : ℝ) ↦ a n i * (x - p n i))
      fun i ↦ (measurable_id.sub_const _).const_mul _
    simpa only [hZ, Function.comp_def] using h
  have hZL2 n i : MemLp (Z n i) 2 (P n) :=
    MemLp.of_bound (hZm n i).aestronglyMeasurable (|a n i| * (1 + |p n i|))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, hZ, abs_mul]
        gcongr
        refine (abs_sub _ _).trans ?_
        rcases h01 n i ω with h | h <;> simp [h])
  -- pointwise: `Z = B a (1 - p) + (1 - B) (-a p)`
  have hpt n i ω (f : ℝ → ℝ) : f (Z n i ω) =
      B n i ω * f (a n i * (1 - p n i)) + (1 - B n i ω) * f (-(a n i * p n i)) := by
    rcases h01 n i ω with h | h <;> simp [hZ, h, mul_neg]
  have hint n i (f : ℝ → ℝ) : ∫ ω, f (Z n i ω) ∂(P n) =
      p n i * f (a n i * (1 - p n i)) + (1 - p n i) * f (-(a n i * p n i)) := by
    simp_rw [hpt n i _ f]
    exact integral_zero_one_affine (hB n i) (h01 n i) (hp n i) _ _
  have hp0 n i : 0 ≤ p n i := by
    rw [← hp n i]
    exact integral_nonneg fun ω ↦ by rcases h01 n i ω with h | h <;> simp [h]
  have hp1 n i : p n i ≤ 1 := by
    rw [← hp n i]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_) (integrable_const (1 : ℝ))
      (ae_of_all _ fun ω ↦ ?_)).trans (by simp)
    · rcases h01 n i ω with h | h <;> simp [h]
    · rcases h01 n i ω with h | h <;> simp [h]
  have hZ0 n i : (P n)[Z n i] = 0 := by
    have := hint n i id
    simp only [id] at this
    rw [this]
    ring
  have hVZ n i : Var[Z n i; P n] = a n i ^ 2 * (p n i * (1 - p n i)) := by
    rw [variance_of_integral_eq_zero (hZm n i).aemeasurable (hZ0 n i)]
    have := hint n i fun x ↦ x ^ 2
    rw [this]
    ring
  have hL n i (ε : ℝ) : (P n)[{ω | ε ≤ |Z n i ω|}.indicator (fun ω ↦ Z n i ω ^ 2)] =
      a n i ^ 2 * (p n i * (1 - p n i)) *
        ((1 - p n i) * (if ε ≤ |a n i| * (1 - p n i) then 1 else 0) +
          p n i * (if ε ≤ |a n i| * p n i then 1 else 0)) := by
    have := hint n i fun x ↦ if ε ≤ |x| then x ^ 2 else 0
    have he : (fun ω ↦ {ω | ε ≤ |Z n i ω|}.indicator (fun ω ↦ Z n i ω ^ 2) ω) =
        fun ω ↦ if ε ≤ |Z n i ω| then Z n i ω ^ 2 else 0 := by
      ext ω
      simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [he, this]
    have h1 : |a n i * (1 - p n i)| = |a n i| * |1 - p n i| := abs_mul _ _
    have h2 : |-(a n i * p n i)| = |a n i| * |p n i| := by rw [abs_neg, abs_mul]
    rw [h1, h2, abs_of_nonneg (sub_nonneg.2 (hp1 n i)), abs_of_nonneg (hp0 n i)]
    split_ifs <;> ring
  refine (tendstoInDistribution_sum_iff_lindeberg hY hZindep hZL2 hZ0 ?_ ?_).trans ?_
  · simpa only [hVZ] using hvar
  · simpa only [hVZ] using hmax
  · simp only [hL]

end BernoulliArray

end ProbabilityTheory
