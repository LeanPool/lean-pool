/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyUnbounded
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHawkesHalfLineGeneral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityBridge
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Relative entropy of Hawkes laws on growing horizons, and the entropy defect of two intensities

Three facts on the relative entropy of point process laws on finite horizons. (a) The entropy on
`𝓕_t` of a non-trivial subcritical Hawkes law with respect to the Poisson law tends to `∞` as
`t → ∞` (the Hawkes law is singular on `𝓕_∞`, `MarkedPointProcessHawkesHalfLineGeneral`).
(b) It has a positive linear lower bound when the mean baseline exceeds one on a positive-measure
mark set or the subcritical upper-rate bound is below one.
(c) For one process with intensities `a` in a filtration `𝓖` and `b` in a smaller `𝓕`, the defect
`E ∫ 𝔥(a) - E ∫ 𝔥(b)` is the relative entropy `E ∫ b 𝔥(a / b)` of the two intensities, so it
vanishes on every horizon iff `a = b` almost everywhere. In Kabanov's Poisson channel setting,
the defect gives the mutual information between the channel input and its counting-process
output.

## Setting and conventions

* **Part (c), the defect.** Abstract marked points `(Tₙ, Zₙ)` on `(Ω, P)`, `P` finite, with
  lean-pool's `HasPredictableIntensity` in two filtrations `𝓕 ≤ 𝓖`: intensity `a` in `𝓖` and `b`
  in `𝓕`, with values in `[0, ∞)` and no bound, `ν` a finite mark measure. Time is `[0, ∞]`, the
  horizon `S` real, and `mppHorizonMeasure P ν S` is `P(dω) ds ν(dz)` on `Ω × (0, S] × E`, the
  measure of the right side of the compensator identity (the uniqueness of
  `MarkedPointProcessIntensityBridge` uses the same measure).
  `𝔥(x) = x log x - x + 1` is Mathlib's `klFun`.
* **Parts (a) and (b), Hawkes clocks.** lean-pool's canonical space, `P` the Poisson process
  with finite mark intensity `ν` on a standard Borel `E`, `Pᴴ` the Hawkes law of
  `hawkesFactor μ h` (`MarkedPointProcessIntensityLaw`), both started at `(0, z₀)`, in the
  subcritical class of `MarkedPointProcessHawkesHalfLineGeneral`: `μ`, `h`
  measurable and finite, `0 < ∫ μ dν < ∞`, `∫∫ h(s, z, z') ds ν(dz) ≤ c < 1`. The entropy on
  `𝓕_t` is `KL_t = klDiv (Pᴴ.trim) (P.trim)` for the natural filtration `mppFiltrationNNReal`,
  `t ∈ ℝ≥0`: the honest entropy on `𝓕_t`, not that of a stopped law.

## Main results

* **(c) The defect is the relative entropy of the two intensities**
  (`HasPredictableIntensity.mppIntensityEnergy_eq_add`, `…_sub_eq`): if the energy of `a` on
  `(0, S]` is finite, `E ∫ 𝔥(a) = E ∫ 𝔥(b) + E ∫ b 𝔥(a / b)` on `(0, S]`. So
  `E ∫ 𝔥(b) ≤ E ∫ 𝔥(a)` (`…_le`, Jensen along the innovation, with no finiteness), the defect
  `D_S = E ∫_{(0, S]} (𝔥(a) - 𝔥(b))` is non-decreasing in `S` (`…_sub_le`,
  `monotone_mppIntensityEnergy_sub`), `D_S = 0` iff `a = b` a.e. on `(0, S] × E` (`…_eq_iff`),
  and `sup_S D_S = 0` iff `a = b` a.e. on every horizon
  (`iSup_mppIntensityEnergy_sub_eq_zero_iff`). The rate form is weaker: a bounded defect has
  `D_S / S → 0` (`tendsto_mppIntensityEnergy_sub_div_of_ne_top`). With one filtration (`𝓕 = 𝓖`,
  the case of one clock adapted to `𝓕^N`, whose time-changed filtration is the natural filtration
  of `Y` by `MarkedPointProcessTimeChangeFiltration`) there is no defect
  (`HasPredictableIntensity.mppIntensityEnergy_eq_of_eq`).
  * The measure-theoretic core is Mathlib-only: `lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq`
    (`∫ 𝔥(a) = ∫ 𝔥(b) + ∫ b 𝔥(a / b)` when `∫ H a = ∫ H b` for every `m`-measurable `H ≥ 0`),
    `lintegral_ofReal_klFun_le_of_lintegral_mul_eq`, `lintegral_ofReal_mul_klFun_div_eq_zero_iff`,
    with the pointwise `ofReal_klFun_add_add_eq` (the Bregman identity of `𝔥`, split by signs).
  * `HasPredictableIntensity.lintegral_mul_eq_of_le` (the innovation identity: `b` is the
    conditional expectation of `a` given the `𝓕`-predictable σ-algebra), `predictableMark_mono`,
    `mppHorizonMeasure_eq_restrict`, `lintegral_mppHorizonMeasure`.
* **(a) The entropy on `𝓕_t` of a Hawkes clock.** `monotone_klDiv_trim` (data processing);
  `tendsto_klDiv_trim_mppLaw_hawkesFactor_atTop`: `KL_t → ∞` for every non-trivial subcritical
  Hawkes law, from `IsMPPLocallyFinite.ofReal_sub_le_klDiv_trim` (the Hellinger affinity
  `ε = E_P √L_t` gives `s (1 - ε) - (eˢ - 1) ε ≤ KL_t`) and `E_P √L_n → 0`
  (`MarkedPointProcessHawkesHalfLineGeneral`).
* **(b) Linear lower bounds**, from Donsker–Varadhan with the test function `s N_t(A)`
  (`ofReal_mul_sub_le_klDiv_trim_poissonMPPKernel`, with the Poisson exponential moments
  `lintegral_ofReal_exp_mul_mppCounting_poissonMPPKernel`):
  * `ofReal_mul_klFun_le_klDiv_trim_mppLaw_hawkesFactor`: if `m = ∫_A μ dν / ν(A) ≥ 1`,
    `t ν(A) 𝔥(m) ≤ KL_t`;
  * `…_of_le_one`: if `m = ∫ μ dν / ((1 - c) ν(E)) ≤ 1`, `t ν(E) 𝔥(m) ≤ KL_t`.
  So `lim inf KL_t / t > 0` when the baseline exceeds the reference rate on average on a set of
  marks of positive measure, or when the subcritical upper-rate bound is below the reference
  rate. Tools: `lintegral_mppCounting_hawkesFactor_mem_Icc`
  (`t ∫_A μ ≤ E N_t(A) ≤ t ∫ μ / (1 - c)`),
  `HasPredictableIntensity.mul_setLIntegral_le_lintegral_tsum`,
  `ae_le_mppPredIntensity_hawkesFactor` (the intensity is at least the baseline).

## Remarks and limits

* **No linear upper bound in the class** (an example, not formalised): `log ψ` is unbounded. With
  `h(s, z, z') = κ / (s log² s)` on `(0, e⁻²)`, integrable, `𝔥(h)` is not integrable at `0`, and
  `KL_t = ∞` for every `t > 0` (on `{T₁ < t}`, `∫_{(T₁, T₂ ∧ t]} 𝔥(ψ) = ∞`), although `Pᴴ ≪ P` on
  every `𝓕_t` (`E_P L_t = 1`, `MarkedPointProcessIntensityLaw`). A linear upper bound needs a
  second-moment input, `sup_t E_{Pᴴ} ∫ (ψ_t - 1)² dν < ∞` (`𝔥(x) ≤ (x - 1)²`).
* **The existence of `lim KL_t / t`** (the information gain per unit time of Papangelou and of
  Daley–Vere-Jones) is not proved: it needs the stationary Hawkes law and an ergodic theorem, or
  superadditivity of `t ↦ KL_t`. Proved here: monotonicity, `KL_t → ∞`, and the two linear lower
  bounds; the balanced case (mean rate `1`) has no linear lower bound here.
* **(c) needs both intensities**: the existence of the intensity `b` in the smaller filtration
  (the dual predictable projection) is a hypothesis.

## References

* F. Papangelou, *On the entropy rate of stationary point processes and its discrete
  approximation*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 44 (1978), 191–211,
  doi:10.1007/BF00534210.
* D. J. Daley and D. Vere-Jones, *Scoring probability forecasts for point processes: the entropy
  score and information gain*, J. Appl. Probab. 41A (2004), 297–312.
* Yu. M. Kabanov, *The capacity of a channel of the Poisson type*, Theory Probab. Appl. 23
  (1978), 143–147, doi:10.1137/1123013, equation (2) (the mutual-information interpretation
  of the two-intensity defect in the Poisson channel setting).
* P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer 1981, Chapter II,
  doi:10.1007/978-1-4684-9477-8 (intensities in a smaller filtration).
* L. Coutin and L. Decreusefond, *Invertibility of functionals of the Poisson process and
  applications*, arXiv:2307.02887, Theorem 3.9 (an entropic criterion with finite total entropy).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Pointwise inequalities for `𝔥(x) = x log x - x + 1` -/

section Pointwise

/-- **The Bregman identity for `𝔥 = klFun`**: for `a ≥ 0` and `b > 0`,
`𝔥(a) = 𝔥(b) + b 𝔥(a / b) + (a - b) log b`. -/
theorem klFun_eq_klFun_add_mul_klFun_div_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    klFun a = klFun b + b * klFun (a / b) + (a - b) * log b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_div, zero_sub, klFun_apply]
    ring
  · rw [klFun_apply, klFun_apply, klFun_apply, log_div ha.ne' hb.ne']
    field_simp
    ring

/-- **The Bregman identity in `[0, ∞]`, with no sign**: for `a, b ≥ 0` with `a = 0` where
`b = 0`, writing `log b = log⁺ b - log⁺ b⁻¹`,
`𝔥(a) + b log⁺ b + a log⁺ b⁻¹ = 𝔥(b) + b 𝔥(a / b) + a log⁺ b + b log⁺ b⁻¹`. -/
theorem ofReal_klFun_add_add_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    ENNReal.ofReal (klFun a) + ENNReal.ofReal (b * log⁺ b) + ENNReal.ofReal (a * log⁺ b⁻¹) =
      ENNReal.ofReal (klFun b) + ENNReal.ofReal (b * klFun (a / b)) +
        ENNReal.ofReal (a * log⁺ b) + ENNReal.ofReal (b * log⁺ b⁻¹) := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [hab rfl]
    simp
  have h1 := klFun_nonneg ha
  have h2 := klFun_nonneg hb.le
  have h3 := mul_nonneg hb.le (klFun_nonneg (div_nonneg ha hb.le))
  have h4 := mul_nonneg hb.le (posLog_nonneg (x := b))
  have h5 := mul_nonneg ha (posLog_nonneg (x := b⁻¹))
  have h6 := mul_nonneg ha (posLog_nonneg (x := b))
  have h7 := mul_nonneg hb.le (posLog_nonneg (x := b⁻¹))
  rw [← ENNReal.ofReal_add h1 h4, ← ENNReal.ofReal_add (add_nonneg h1 h4) h5,
    ← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_add (add_nonneg h2 h3) h6,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h2 h3) h6) h7]
  congr 1
  have hid := klFun_eq_klFun_add_mul_klFun_div_add ha hb
  have hlog := posLog_sub_posLog_inv (x := b)
  rw [← hlog] at hid
  linarith

/-- `a log⁺ b ≤ 𝔥(a) + b` for `a, b ≥ 0` (Fenchel–Young for `𝔥`, whose conjugate is
`y ↦ eʸ - 1`). -/
theorem mul_posLog_le_klFun_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * log⁺ b ≤ klFun a + b := by
  rcases le_or_gt b 1 with h | h
  · rw [(posLog_eq_zero_iff b).2 (by rw [abs_of_nonneg hb]; exact h), mul_zero]
    exact add_nonneg (klFun_nonneg ha) hb
  · rw [posLog_eq_log (by rw [abs_of_nonneg hb]; exact h.le)]
    have := TauCeti.mul_sub_exp_sub_one_le_klFun ha (log b)
    rw [exp_log (zero_lt_one.trans h)] at this
    linarith

/-- `b log⁺ b⁻¹ ≤ 1` for `b ≥ 0`. -/
theorem mul_posLog_inv_le_one {b : ℝ} (hb : 0 ≤ b) : b * log⁺ b⁻¹ ≤ 1 := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  rcases le_or_gt 1 b with h | h
  · rw [(posLog_eq_zero_iff b⁻¹).2
      (by rw [abs_of_nonneg (inv_nonneg.2 hb.le)]; exact inv_le_one_of_one_le₀ h), mul_zero]
    exact zero_le_one
  · rw [posLog_eq_log (by rw [abs_of_nonneg (inv_nonneg.2 hb.le)]; exact (one_le_inv₀ hb).2 h.le)]
    have := log_le_sub_one_of_pos (inv_pos.2 hb)
    calc b * log b⁻¹ ≤ b * (b⁻¹ - 1) := mul_le_mul_of_nonneg_left this hb.le
      _ = 1 - b := by field_simp
      _ ≤ 1 := by linarith

/-- `a ≤ 𝔥(a) + e` for `a ≥ 0`. -/
theorem le_klFun_add_exp_one {a : ℝ} (ha : 0 ≤ a) : a ≤ klFun a + exp 1 := by
  have := TauCeti.mul_sub_exp_sub_one_le_klFun ha 1
  linarith

/-- `b 𝔥(a / b) = 0` iff `b = 0` or `a = b`, for `a, b ≥ 0`. -/
theorem mul_klFun_div_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b * klFun (a / b) = 0 ↔ b = 0 ∨ a = b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  rw [mul_eq_zero, klFun_eq_zero_iff (div_nonneg ha hb.le), div_eq_one_iff_eq hb.ne']

end Pointwise

/-! ### Jensen's inequality for `𝔥` along a sub-σ-algebra, with its remainder -/

section Projection

variable {X : Type*} {m m0 : MeasurableSpace X} {μ : Measure[m0] X} {a b : X → ℝ≥0}

/-- **Jensen's inequality for `𝔥` with its exact remainder.** Let `m ≤ m0` be a sub-σ-algebra,
`μ` a finite measure, `a` measurable and `b` `m`-measurable, with values in `[0, ∞)`, such that
`∫ H a dμ = ∫ H b dμ` for every `m`-measurable `H ≥ 0` (`b` is the conditional expectation of
`a` given `m`). If `∫ 𝔥(a) dμ < ∞`, then
`∫ 𝔥(a) dμ = ∫ 𝔥(b) dμ + ∫ b 𝔥(a / b) dμ`.
The remainder `∫ b 𝔥(a / b) = ∫ (a log (a / b) - a + b)` is the relative entropy of `a μ`
with respect to `b μ`. -/
theorem lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq [IsFiniteMeasure μ] (hm : m ≤ m0)
    (ha : Measurable[m0] a) (hb : Measurable[m] b)
    (hab : ∀ H : X → ℝ≥0∞, Measurable[m] H → ∫⁻ x, H x * a x ∂μ = ∫⁻ x, H x * b x ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (klFun (a x)) ∂μ ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (klFun (a x)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (klFun (b x)) ∂μ +
        ∫⁻ x, ENNReal.ofReal (b x * klFun (a x / b x)) ∂μ := by
  have hb0 : Measurable[m0] b := hb.mono hm le_rfl
  have ha' : Measurable[m0] fun x => (a x : ℝ) := measurable_coe_nnreal_real.comp ha
  have hb' : Measurable[m0] fun x => (b x : ℝ) := measurable_coe_nnreal_real.comp hb0
  have hbm : Measurable[m] fun x => (b x : ℝ) := measurable_coe_nnreal_real.comp hb
  -- `a = 0` almost everywhere where `b = 0`
  have hzero : ∀ᵐ x ∂μ, b x = 0 → a x = 0 := by
    have hS : MeasurableSet[m] {x | b x = 0} := measurableSet_eq_fun hb measurable_const
    have h := hab ({x | b x = 0}.indicator fun _ => 1)
      ((measurable_const : Measurable[m] fun _ : X => (1 : ℝ≥0∞)).indicator hS)
    have h0 : ∫⁻ x, {x | b x = 0}.indicator (fun _ => 1) x * (b x : ℝ≥0∞) ∂μ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      by_cases hx : b x = 0
      · simp [hx]
      · simp [indicator_of_notMem (show x ∉ {x | b x = 0} from hx)]
    have hmeas : Measurable fun x => {x | b x = 0}.indicator (fun _ => (1 : ℝ≥0∞)) x *
        (a x : ℝ≥0∞) :=
      (measurable_const.indicator (hm _ hS)).mul (measurable_coe_nnreal_ennreal.comp ha)
    rw [h0, lintegral_eq_zero_iff hmeas] at h
    filter_upwards [h] with x hx hbx
    have : (a x : ℝ≥0∞) = 0 := by
      simpa [indicator_of_mem (show x ∈ {x | b x = 0} from hbx)] using hx
    exact_mod_cast this
  -- the measurable functions involved
  have hK : ∀ {f : X → ℝ}, Measurable[m0] f →
      Measurable[m0] fun x => ENNReal.ofReal (klFun (f x)) := fun hf =>
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hf)
  have hpl : Measurable posLog := measurable_const.max measurable_log
  have hlp : Measurable[m] fun x => log⁺ (b x : ℝ) := hpl.comp hbm
  have hlm : Measurable[m] fun x => log⁺ (b x : ℝ)⁻¹ := hpl.comp hbm.inv
  have hBp : Measurable[m0] fun x => ENNReal.ofReal ((b x : ℝ) * log⁺ (b x : ℝ)) :=
    ENNReal.measurable_ofReal.comp (hb'.mul (hlp.mono hm le_rfl))
  have hAm : Measurable[m0] fun x => ENNReal.ofReal ((a x : ℝ) * log⁺ (b x : ℝ)⁻¹) :=
    ENNReal.measurable_ofReal.comp (ha'.mul (hlm.mono hm le_rfl))
  have hAp : Measurable[m0] fun x => ENNReal.ofReal ((a x : ℝ) * log⁺ (b x : ℝ)) :=
    ENNReal.measurable_ofReal.comp (ha'.mul (hlp.mono hm le_rfl))
  have hBm : Measurable[m0] fun x => ENNReal.ofReal ((b x : ℝ) * log⁺ (b x : ℝ)⁻¹) :=
    ENNReal.measurable_ofReal.comp (hb'.mul (hlm.mono hm le_rfl))
  have hR : Measurable[m0] fun x => ENNReal.ofReal ((b x : ℝ) * klFun ((a x : ℝ) / b x)) :=
    ENNReal.measurable_ofReal.comp (hb'.mul (measurable_klFun.comp (ha'.div hb')))
  -- the projection identities for `log⁺ b` and `log⁺ b⁻¹`
  have hproj : ∀ {g : X → ℝ}, Measurable[m] g → (∀ x, 0 ≤ g x) →
      ∫⁻ x, ENNReal.ofReal ((a x : ℝ) * g x) ∂μ = ∫⁻ x, ENNReal.ofReal ((b x : ℝ) * g x) ∂μ := by
    intro g hg hg0
    have h := hab (fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hg)
    simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (hg0 _)] at h
    simpa only [mul_comm] using h
  have hp := hproj hlp fun _ => posLog_nonneg
  have hq := hproj hlm fun _ => posLog_nonneg
  -- finiteness of the two cancelled terms
  have hmean : ∫⁻ x, (a x : ℝ≥0∞) ∂μ = ∫⁻ x, (b x : ℝ≥0∞) ∂μ := by
    simpa using hab (fun _ => 1) (measurable_const : Measurable[m] fun _ : X => (1 : ℝ≥0∞))
  have hafin : ∫⁻ x, (a x : ℝ≥0∞) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r := exp 1)) (measure_ne_top μ univ)⟩) ?_
    rw [← lintegral_const, ← lintegral_add_left (hK ha')]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_add (klFun_nonneg (a x).coe_nonneg) (exp_pos 1).le,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_klFun_add_exp_one (a x).coe_nonneg)
  have hpfin : ∫⁻ x, ENNReal.ofReal ((a x : ℝ) * log⁺ (b x : ℝ)) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hmean ▸ hafin⟩) ?_
    rw [← lintegral_add_left (hK ha')]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_coe_nnreal (p := b x),
      ← ENNReal.ofReal_add (klFun_nonneg (a x).coe_nonneg) (b x).coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_posLog_le_klFun_add (a x).coe_nonneg (b x).coe_nonneg)
  have hqfin : ∫⁻ x, ENNReal.ofReal ((b x : ℝ) * log⁺ (b x : ℝ)⁻¹) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ univ) ?_
    rw [← setLIntegral_one, Measure.restrict_univ]
    exact lintegral_mono fun x => ENNReal.ofReal_le_one.2 (mul_posLog_inv_le_one (b x).coe_nonneg)
  -- integrate the pointwise identity
  have hpt : ∫⁻ x, (ENNReal.ofReal (klFun (a x)) + ENNReal.ofReal ((b x : ℝ) * log⁺ (b x : ℝ)) +
      ENNReal.ofReal ((a x : ℝ) * log⁺ (b x : ℝ)⁻¹)) ∂μ =
      ∫⁻ x, (ENNReal.ofReal (klFun (b x)) + ENNReal.ofReal ((b x : ℝ) * klFun ((a x : ℝ) / b x)) +
        ENNReal.ofReal ((a x : ℝ) * log⁺ (b x : ℝ)) +
          ENNReal.ofReal ((b x : ℝ) * log⁺ (b x : ℝ)⁻¹)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hzero] with x hx
    exact ofReal_klFun_add_add_eq (a x).coe_nonneg (b x).coe_nonneg fun h => by
      exact_mod_cast hx (by exact_mod_cast h)
  rw [lintegral_add_right _ hAm, lintegral_add_right _ hBp, lintegral_add_right _ hBm,
    lintegral_add_right _ hAp, lintegral_add_right _ hR] at hpt
  rw [← hp, hq] at hpt
  have hpq : ∫⁻ x, ENNReal.ofReal ((a x : ℝ) * log⁺ (b x : ℝ)) ∂μ +
      ∫⁻ x, ENNReal.ofReal ((b x : ℝ) * log⁺ (b x : ℝ)⁻¹) ∂μ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hpfin, hqfin⟩
  rw [add_assoc, add_assoc (_ + _)] at hpt
  exact (ENNReal.add_left_inj hpq).1 hpt

/-- **Jensen's inequality for `𝔥` along a sub-σ-algebra**: under the hypotheses of
`lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq`, `∫ 𝔥(b) dμ ≤ ∫ 𝔥(a) dμ`, both possibly
infinite. -/
theorem lintegral_ofReal_klFun_le_of_lintegral_mul_eq [IsFiniteMeasure μ] (hm : m ≤ m0)
    (ha : Measurable[m0] a) (hb : Measurable[m] b)
    (hab : ∀ H : X → ℝ≥0∞, Measurable[m] H → ∫⁻ x, H x * a x ∂μ = ∫⁻ x, H x * b x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (klFun (b x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (klFun (a x)) ∂μ := by
  rcases eq_or_ne (∫⁻ x, ENNReal.ofReal (klFun (a x)) ∂μ) ⊤ with h | h
  · exact h ▸ le_top
  · rw [lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq hm ha hb hab h]
    exact le_self_add

/-- **The equality case**: under the hypotheses of
`lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq`, the remainder `∫ b 𝔥(a / b) dμ` vanishes iff
`a = b` `μ`-almost everywhere, that is, iff `a` has an `m`-measurable version. -/
theorem lintegral_ofReal_mul_klFun_div_eq_zero_iff (hm : m ≤ m0) (ha : Measurable[m0] a)
    (hb : Measurable[m] b)
    (hab : ∀ H : X → ℝ≥0∞, Measurable[m] H → ∫⁻ x, H x * a x ∂μ = ∫⁻ x, H x * b x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (b x * klFun (a x / b x)) ∂μ = 0 ↔ a =ᵐ[μ] b := by
  have hb0 : Measurable[m0] b := hb.mono hm le_rfl
  have ha' : Measurable[m0] fun x => (a x : ℝ) := measurable_coe_nnreal_real.comp ha
  have hb' : Measurable[m0] fun x => (b x : ℝ) := measurable_coe_nnreal_real.comp hb0
  have hR : Measurable[m0] fun x => ENNReal.ofReal ((b x : ℝ) * klFun ((a x : ℝ) / b x)) :=
    ENNReal.measurable_ofReal.comp (hb'.mul (measurable_klFun.comp (ha'.div hb')))
  have hzero : ∀ᵐ x ∂μ, b x = 0 → a x = 0 := by
    have hS : MeasurableSet[m] {x | b x = 0} := measurableSet_eq_fun hb measurable_const
    have h := hab ({x | b x = 0}.indicator fun _ => 1)
      ((measurable_const : Measurable[m] fun _ : X => (1 : ℝ≥0∞)).indicator hS)
    have h0 : ∫⁻ x, {x | b x = 0}.indicator (fun _ => 1) x * (b x : ℝ≥0∞) ∂μ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      by_cases hx : b x = 0
      · simp [hx]
      · simp [indicator_of_notMem (show x ∉ {x | b x = 0} from hx)]
    have hmeas : Measurable fun x => {x | b x = 0}.indicator (fun _ => (1 : ℝ≥0∞)) x *
        (a x : ℝ≥0∞) :=
      (measurable_const.indicator (hm _ hS)).mul (measurable_coe_nnreal_ennreal.comp ha)
    rw [h0, lintegral_eq_zero_iff hmeas] at h
    filter_upwards [h] with x hx hbx
    have : (a x : ℝ≥0∞) = 0 := by
      simpa [indicator_of_mem (show x ∈ {x | b x = 0} from hbx)] using hx
    exact_mod_cast this
  rw [lintegral_eq_zero_iff hR]
  constructor
  · intro h
    filter_upwards [h, hzero] with x hx hx0
    have h1 := ENNReal.ofReal_eq_zero.1 hx
    have h2 := le_antisymm h1 (mul_nonneg (b x).coe_nonneg (klFun_nonneg
      (div_nonneg (a x).coe_nonneg (b x).coe_nonneg)))
    rcases (mul_klFun_div_eq_zero_iff (a x).coe_nonneg (b x).coe_nonneg).1 h2 with h3 | h3
    · have hb0' : b x = 0 := by exact_mod_cast h3
      rw [hb0', hx0 hb0']
    · exact_mod_cast h3
  · intro h
    filter_upwards [h] with x hx
    simp [hx, (mul_klFun_div_eq_zero_iff (b x).coe_nonneg (b x).coe_nonneg).2 (Or.inr rfl)]

/-- The hypothesis of `lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq` passes to the
restriction of `μ` to an `m`-measurable set. -/
theorem lintegral_restrict_mul_eq_of_lintegral_mul_eq (hm : m ≤ m0)
    (hab : ∀ H : X → ℝ≥0∞, Measurable[m] H → ∫⁻ x, H x * a x ∂μ = ∫⁻ x, H x * b x ∂μ)
    {W : Set X} (hW : MeasurableSet[m] W) (H : X → ℝ≥0∞) (hH : Measurable[m] H) :
    ∫⁻ x, H x * a x ∂μ.restrict W = ∫⁻ x, H x * b x ∂μ.restrict W := by
  rw [← lintegral_indicator (hm _ hW), ← lintegral_indicator (hm _ hW)]
  have e : ∀ c : X → ℝ≥0, ∫⁻ x, W.indicator (fun x => H x * c x) x ∂μ =
      ∫⁻ x, W.indicator H x * c x ∂μ := fun c =>
    lintegral_congr fun x => by by_cases hx : x ∈ W <;> simp [hx]
  rw [e, e]
  exact hab (W.indicator H) (hH.indicator hW)

end Projection

/-! ### Intensities in two filtrations -/

section TwoFiltrations

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

variable (P : Measure Ω) (ν : Measure E) in
/-- **The measure `P(dω) ds ν(dz)` on `Ω × (0, S] × E`**, carried to `([0, ∞] × Ω) × E` by
`(ω, s, z) ↦ ((s, ω), z)`. Integrals against it are the right side of the compensator identity of
`HasPredictableIntensity` on `[0, S]`. -/
noncomputable def mppHorizonMeasure (S : ℝ) : Measure ((ℝ≥0∞ × Ω) × E) :=
  (P.prod ((volume.restrict (Ioc 0 S)).prod ν)).map fun r => ((ENNReal.ofReal r.2.1, r.1), r.2.2)

theorem measurable_mppHorizon :
    Measurable fun r : Ω × (ℝ × E) => ((ENNReal.ofReal r.2.1, r.1), r.2.2) :=
  ((ENNReal.measurable_ofReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk
    measurable_snd.snd

variable {P : Measure Ω} {ν : Measure E}

instance [IsFiniteMeasure P] [IsFiniteMeasure ν] (S : ℝ) :
    IsFiniteMeasure (mppHorizonMeasure P ν S) := by
  unfold mppHorizonMeasure
  infer_instance

/-- Integrals against `mppHorizonMeasure` are iterated integrals. -/
theorem lintegral_mppHorizonMeasure [SFinite ν] (S : ℝ)
    {g : (ℝ≥0∞ × Ω) × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(mppHorizonMeasure P ν S) =
      ∫⁻ ω, ∫⁻ q, g ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 S)).prod ν) ∂P := by
  rw [mppHorizonMeasure, lintegral_map hg measurable_mppHorizon,
    lintegral_prod (fun r : Ω × (ℝ × E) => g ((ENNReal.ofReal r.2.1, r.1), r.2.2))
      (hg.comp measurable_mppHorizon).aemeasurable]

/-- The times up to `S` form a predictable set. -/
theorem measurableSet_predictableMark_fst_le (𝓕 : Filtration ℝ≥0∞ mΩ) (S : ℝ≥0∞) :
    MeasurableSet[predictableMark (E := E) 𝓕] {x : (ℝ≥0∞ × Ω) × E | x.1.1 ≤ S} := by
  have h : MeasurableSet[𝓕.predictable] {p : ℝ≥0∞ × Ω | p.1 ≤ S} := by
    have h1 := measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := S) MeasurableSet.univ
    convert h1.compl using 1
    ext p
    simp
  exact @measurable_fst _ _ 𝓕.predictable _ _ h

/-- **The horizon `S ≤ τ` is a restriction**: `mppHorizonMeasure P ν S` is
`mppHorizonMeasure P ν τ` restricted to the times `t ≤ S`. -/
theorem mppHorizonMeasure_eq_restrict [SFinite P] [SFinite ν] {S τ : ℝ} (hS : 0 ≤ S)
    (hSτ : S ≤ τ) :
    mppHorizonMeasure P ν S =
      (mppHorizonMeasure P ν τ).restrict {x : (ℝ≥0∞ × Ω) × E | x.1.1 ≤ ENNReal.ofReal S} := by
  have hW : MeasurableSet {x : (ℝ≥0∞ × Ω) × E | x.1.1 ≤ ENNReal.ofReal S} :=
    measurableSet_le measurable_fst.fst measurable_const
  have hpre : (fun r : Ω × (ℝ × E) => ((ENNReal.ofReal r.2.1, r.1), r.2.2)) ⁻¹'
      {x : (ℝ≥0∞ × Ω) × E | x.1.1 ≤ ENNReal.ofReal S} = univ ×ˢ (Iic S ×ˢ univ) := by
    ext r
    simp [ENNReal.ofReal_le_ofReal_iff hS]
  rw [mppHorizonMeasure, mppHorizonMeasure, Measure.restrict_map measurable_mppHorizon hW, hpre,
    ← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Iic]
  congr 4
  ext s
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, h2.trans hSτ⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩

/-- An empty horizon: `mppHorizonMeasure P ν S = 0` for `S ≤ 0`. -/
theorem mppHorizonMeasure_of_nonpos {S : ℝ} (hS : S ≤ 0) : mppHorizonMeasure P ν S = 0 := by
  rw [mppHorizonMeasure, Ioc_eq_empty (not_lt.2 hS), Measure.restrict_empty, Measure.zero_prod,
    Measure.prod_zero, Measure.map_zero]

/-- Integrals against `mppHorizonMeasure` increase with the horizon. -/
theorem lintegral_mppHorizonMeasure_mono [SFinite ν] {g : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hg : Measurable g) {S S' : ℝ} (h : S ≤ S') :
    ∫⁻ x, g x ∂(mppHorizonMeasure P ν S) ≤ ∫⁻ x, g x ∂(mppHorizonMeasure P ν S') := by
  rw [lintegral_mppHorizonMeasure S hg, lintegral_mppHorizonMeasure S' hg]
  refine lintegral_mono fun ω => ?_
  rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.prod_restrict]
  exact lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right h) subset_rfl)

variable {𝓕 𝓖 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {lam a b : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}

/-- The predictable σ-algebra with marks increases with the filtration. -/
theorem predictableMark_mono (h : 𝓕 ≤ 𝓖) : predictableMark (E := E) 𝓕 ≤ predictableMark 𝓖 :=
  sup_le_sup_right (MeasurableSpace.comap_mono (Filtration.predictable_mono h)) _

/-- **The compensator identity against `mppHorizonMeasure`**: for an `𝓕`-predictable `G ≥ 0`,
`∫ G λ d(P ⊗ ds ⊗ ν) = E ∑_{Tₙ ≤ τ} G(Tₙ, Zₙ)`. -/
theorem HasPredictableIntensity.lintegral_mppHorizonMeasure_mul [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hG : Measurable[predictableMark 𝓕] G) :
    ∫⁻ x, G x * lam x ∂(mppHorizonMeasure P ν τ) =
      ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then G ((T n ω, ω), Z n ω) else 0) ∂P := by
  rw [lintegral_mppHorizonMeasure (g := fun x => G x * lam x) τ
    ((hG.mono (predictableMark_le 𝓕) le_rfl).mul
      (H.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl).coe_nnreal_ennreal)]
  exact (H.lintegral_tsum G hG).symm

/-- **The innovation identity.** Let the same points have the intensity `a` in a filtration `𝓖`
and the intensity `b` in a smaller filtration `𝓕 ≤ 𝓖` (for instance their natural filtration).
Then `∫ G a = ∫ G b` against `P ⊗ ds ⊗ ν` on `(0, S]`, `0 ≤ S ≤ τ`, for every `𝓕`-predictable
`G ≥ 0`: `b` is the conditional expectation of `a` given the `𝓕`-predictable σ-algebra. -/
theorem HasPredictableIntensity.lintegral_mul_eq_of_le [SFinite P] [SFinite ν]
    (hG : HasPredictableIntensity P 𝓖 T Z ν a τ) (hF : HasPredictableIntensity P 𝓕 T Z ν b τ)
    (hle : 𝓕 ≤ 𝓖) {S : ℝ} (hS : 0 ≤ S) (hSτ : S ≤ τ) (G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞)
    (hGm : Measurable[predictableMark 𝓕] G) :
    ∫⁻ x, G x * a x ∂(mppHorizonMeasure P ν S) = ∫⁻ x, G x * b x ∂(mppHorizonMeasure P ν S) := by
  rw [mppHorizonMeasure_eq_restrict hS hSτ]
  refine lintegral_restrict_mul_eq_of_lintegral_mul_eq (predictableMark_le 𝓕) (fun G' hG' => ?_)
    (measurableSet_predictableMark_fst_le 𝓕 _) G hGm
  rw [hG.lintegral_mppHorizonMeasure_mul (hG'.mono (predictableMark_mono hle) le_rfl),
    hF.lintegral_mppHorizonMeasure_mul hG']

variable (P ν) in
/-- **The energy of an intensity on the horizon `S`**: `E ∫_{(0, S] × E} 𝔥(λ) ds ν(dz)`, with
`𝔥(x) = x log x - x + 1` (`klFun`). -/
noncomputable def mppIntensityEnergy (S : ℝ) (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (klFun (lam x)) ∂(mppHorizonMeasure P ν S)

variable (P ν) in
/-- **The relative entropy of an intensity `a` with respect to an intensity `b` on the horizon
`S`**: `E ∫_{(0, S] × E} b 𝔥(a / b) ds ν(dz) = E ∫ (a log (a / b) - a + b) ds ν(dz)`. -/
noncomputable def mppIntensityRelEntropy (S : ℝ) (a b : (ℝ≥0∞ × Ω) × E → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (b x * klFun (a x / b x)) ∂(mppHorizonMeasure P ν S)

theorem measurable_ofReal_klFun_coe {f : (ℝ≥0∞ × Ω) × E → ℝ≥0} (hf : Measurable f) :
    Measurable fun x => ENNReal.ofReal (klFun (f x)) :=
  ENNReal.measurable_ofReal.comp (measurable_klFun.comp (measurable_coe_nnreal_real.comp hf))

theorem measurable_ofReal_mul_klFun_div {a b : (ℝ≥0∞ × Ω) × E → ℝ≥0} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun x => ENNReal.ofReal (b x * klFun (a x / b x)) := by
  have ha' := measurable_coe_nnreal_real.comp ha
  have hb' := measurable_coe_nnreal_real.comp hb
  exact ENNReal.measurable_ofReal.comp (hb'.mul (measurable_klFun.comp (ha'.div hb')))

/-- **The entropic inequality on every horizon, with its exact defect** (Jensen's inequality
for `𝔥` along the innovation). Under the hypotheses of
`HasPredictableIntensity.lintegral_mul_eq_of_le`, if the energy of `a` on `(0, S]` is finite,
`E ∫ 𝔥(a) = E ∫ 𝔥(b) + E ∫ b 𝔥(a / b)` on `(0, S]`. -/
theorem HasPredictableIntensity.mppIntensityEnergy_eq_add [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : HasPredictableIntensity P 𝓖 T Z ν a τ) (hF : HasPredictableIntensity P 𝓕 T Z ν b τ)
    (hle : 𝓕 ≤ 𝓖) {S : ℝ} (hS : 0 ≤ S) (hSτ : S ≤ τ)
    (hfin : mppIntensityEnergy P ν S a ≠ ⊤) :
    mppIntensityEnergy P ν S a =
      mppIntensityEnergy P ν S b + mppIntensityRelEntropy P ν S a b :=
  lintegral_ofReal_klFun_eq_add_of_lintegral_mul_eq (predictableMark_le 𝓕)
    (hG.measurable_intensity.mono (predictableMark_le 𝓖) le_rfl) hF.measurable_intensity
    (hG.lintegral_mul_eq_of_le hF hle hS hSτ) hfin

/-- **The entropic inequality on every horizon**: `E ∫_{(0, S]} 𝔥(b) ≤ E ∫_{(0, S]} 𝔥(a)`, both
possibly infinite. -/
theorem HasPredictableIntensity.mppIntensityEnergy_le [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : HasPredictableIntensity P 𝓖 T Z ν a τ) (hF : HasPredictableIntensity P 𝓕 T Z ν b τ)
    (hle : 𝓕 ≤ 𝓖) {S : ℝ} (hS : 0 ≤ S) (hSτ : S ≤ τ) :
    mppIntensityEnergy P ν S b ≤ mppIntensityEnergy P ν S a :=
  lintegral_ofReal_klFun_le_of_lintegral_mul_eq (predictableMark_le 𝓕)
    (hG.measurable_intensity.mono (predictableMark_le 𝓖) le_rfl) hF.measurable_intensity
    (hG.lintegral_mul_eq_of_le hF hle hS hSτ)

/-- **The defect is the relative entropy of the two intensities**:
`E ∫ 𝔥(a) - E ∫ 𝔥(b) = E ∫ b 𝔥(a / b)` on `(0, S]`, when the first energy is finite. -/
theorem HasPredictableIntensity.mppIntensityEnergy_sub_eq [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : HasPredictableIntensity P 𝓖 T Z ν a τ) (hF : HasPredictableIntensity P 𝓕 T Z ν b τ)
    (hle : 𝓕 ≤ 𝓖) {S : ℝ} (hS : 0 ≤ S) (hSτ : S ≤ τ)
    (hfin : mppIntensityEnergy P ν S a ≠ ⊤) :
    mppIntensityEnergy P ν S a - mppIntensityEnergy P ν S b = mppIntensityRelEntropy P ν S a b :=
  ENNReal.sub_eq_of_eq_add_rev
    (ne_top_of_le_ne_top hfin (hG.mppIntensityEnergy_le hF hle hS hSτ))
    (hG.mppIntensityEnergy_eq_add hF hle hS hSτ hfin)

/-- **The equality case on a horizon**: `E ∫ 𝔥(a) = E ∫ 𝔥(b)` on `(0, S]` iff `a = b`
`P ⊗ ds ⊗ ν`-almost everywhere on `(0, S] × E`, that is, iff the `𝓖`-intensity is (a version
of) an `𝓕`-predictable process there. -/
theorem HasPredictableIntensity.mppIntensityEnergy_eq_iff [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : HasPredictableIntensity P 𝓖 T Z ν a τ) (hF : HasPredictableIntensity P 𝓕 T Z ν b τ)
    (hle : 𝓕 ≤ 𝓖) {S : ℝ} (hS : 0 ≤ S) (hSτ : S ≤ τ)
    (hfin : mppIntensityEnergy P ν S a ≠ ⊤) :
    mppIntensityEnergy P ν S a = mppIntensityEnergy P ν S b ↔
      a =ᵐ[mppHorizonMeasure P ν S] b := by
  have hb := ne_top_of_le_ne_top hfin (hG.mppIntensityEnergy_le hF hle hS hSτ)
  rw [← lintegral_ofReal_mul_klFun_div_eq_zero_iff (predictableMark_le 𝓕)
    (hG.measurable_intensity.mono (predictableMark_le 𝓖) le_rfl) hF.measurable_intensity
    (hG.lintegral_mul_eq_of_le hF hle hS hSτ), ← mppIntensityRelEntropy,
    hG.mppIntensityEnergy_eq_add hF hle hS hSτ hfin]
  constructor
  · intro h
    exact (ENNReal.add_right_inj hb).1 (h.trans (add_zero _).symm)
  · intro h
    rw [h, add_zero]

/-- **The defect increases with the horizon**: for `S ≤ S' ≤ τ`, if the energy of `a` on
`(0, S']` is finite, `E ∫_{(0, S]} (𝔥(a) - 𝔥(b)) ≤ E ∫_{(0, S']} (𝔥(a) - 𝔥(b))`. -/
theorem HasPredictableIntensity.mppIntensityEnergy_sub_le [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : HasPredictableIntensity P 𝓖 T Z ν a τ) (hF : HasPredictableIntensity P 𝓕 T Z ν b τ)
    (hle : 𝓕 ≤ 𝓖) {S S' : ℝ} (hSS' : S ≤ S') (hS'τ : S' ≤ τ)
    (hfin : mppIntensityEnergy P ν S' a ≠ ⊤) :
    mppIntensityEnergy P ν S a - mppIntensityEnergy P ν S b ≤
      mppIntensityEnergy P ν S' a - mppIntensityEnergy P ν S' b := by
  have ha := (hG.measurable_intensity.mono (predictableMark_le 𝓖) le_rfl)
  have hb := (hF.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl)
  rcases le_or_gt S 0 with h0 | h0
  · rw [mppIntensityEnergy, mppIntensityEnergy, mppHorizonMeasure_of_nonpos h0]
    simp
  have hfinS : mppIntensityEnergy P ν S a ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mppHorizonMeasure_mono (measurable_ofReal_klFun_coe ha)
      hSS')
  rw [hG.mppIntensityEnergy_sub_eq hF hle h0.le (hSS'.trans hS'τ) hfinS,
    hG.mppIntensityEnergy_sub_eq hF hle (h0.le.trans hSS') hS'τ hfin]
  exact lintegral_mppHorizonMeasure_mono (measurable_ofReal_mul_klFun_div ha hb) hSS'

/-- **One filtration, no defect**: two intensities of the same points in the same filtration agree
`P ⊗ ds ⊗ ν`-almost everywhere on `(0, τ] × E` (the uniqueness
`HasPredictableIntensity.ae_eq`), so they have the same energy there. -/
theorem HasPredictableIntensity.mppIntensityEnergy_eq_of_eq [IsFiniteMeasure P]
    [IsFiniteMeasure ν] (hG : HasPredictableIntensity P 𝓖 T Z ν a τ)
    (hF : HasPredictableIntensity P 𝓖 T Z ν b τ) :
    a =ᵐ[mppHorizonMeasure P ν τ] b ∧ mppIntensityEnergy P ν τ a = mppIntensityEnergy P ν τ b := by
  have h : a =ᵐ[mppHorizonMeasure P ν τ] b :=
    (ae_map_iff measurable_mppHorizon.aemeasurable (measurableSet_eq_fun
      (hG.measurable_intensity.mono (predictableMark_le 𝓖) le_rfl)
      (hF.measurable_intensity.mono (predictableMark_le 𝓖) le_rfl))).2 (hG.ae_eq hF)
  exact ⟨h, lintegral_congr_ae (h.mono fun x hx => by simp only [hx])⟩

end TwoFiltrations

/-! ### The half-line -/

section HalfLine

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ν : Measure E} {𝓕 𝓖 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {a b : (ℝ≥0∞ × Ω) × E → ℝ≥0}

/-- **The defect is non-decreasing on the half-line.** If the same points have the intensity `a`
in `𝓖` and `b` in `𝓕 ≤ 𝓖` on every horizon, and the energy of `a` is finite on every horizon,
then `S ↦ E ∫_{(0, S]} 𝔥(a) - E ∫_{(0, S]} 𝔥(b)` is non-decreasing. -/
theorem monotone_mppIntensityEnergy_sub [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : ∀ τ, HasPredictableIntensity P 𝓖 T Z ν a τ)
    (hF : ∀ τ, HasPredictableIntensity P 𝓕 T Z ν b τ) (hle : 𝓕 ≤ 𝓖)
    (hfin : ∀ S, mppIntensityEnergy P ν S a ≠ ⊤) :
    Monotone fun S => mppIntensityEnergy P ν S a - mppIntensityEnergy P ν S b :=
  fun _ S' h => (hG S').mppIntensityEnergy_sub_le (hF S') hle h le_rfl (hfin S')

/-- Under the hypotheses of `monotone_mppIntensityEnergy_sub`, the defect converges to its
supremum as the horizon tends to infinity. -/
theorem tendsto_mppIntensityEnergy_sub [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : ∀ τ, HasPredictableIntensity P 𝓖 T Z ν a τ)
    (hF : ∀ τ, HasPredictableIntensity P 𝓕 T Z ν b τ) (hle : 𝓕 ≤ 𝓖)
    (hfin : ∀ S, mppIntensityEnergy P ν S a ≠ ⊤) :
    Tendsto (fun S => mppIntensityEnergy P ν S a - mppIntensityEnergy P ν S b) atTop
      (𝓝 (⨆ S, (mppIntensityEnergy P ν S a - mppIntensityEnergy P ν S b))) :=
  tendsto_atTop_iSup (monotone_mppIntensityEnergy_sub hG hF hle hfin)

/-- **The half-line criterion, with no finite total entropy.** Under the hypotheses of
`monotone_mppIntensityEnergy_sub`, the defect vanishes on every horizon iff its supremum over
the horizons vanishes, iff `a = b` `P ⊗ ds ⊗ ν`-almost everywhere on every `(0, S] × E`. -/
theorem iSup_mppIntensityEnergy_sub_eq_zero_iff [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (hG : ∀ τ, HasPredictableIntensity P 𝓖 T Z ν a τ)
    (hF : ∀ τ, HasPredictableIntensity P 𝓕 T Z ν b τ) (hle : 𝓕 ≤ 𝓖)
    (hfin : ∀ S, mppIntensityEnergy P ν S a ≠ ⊤) :
    (⨆ S, (mppIntensityEnergy P ν S a - mppIntensityEnergy P ν S b)) = 0 ↔
      ∀ S, a =ᵐ[mppHorizonMeasure P ν S] b := by
  rw [ENNReal.iSup_eq_zero]
  refine forall_congr' fun S => ?_
  rcases le_or_gt S 0 with h0 | h0
  · have h := mppHorizonMeasure_of_nonpos (P := P) (ν := ν) h0
    refine ⟨fun _ => ?_, fun _ => by simp [mppIntensityEnergy, h]⟩
    rw [h, ae_zero]
    exact Filter.eventually_bot
  · rw [tsub_eq_zero_iff_le, ← (hG S).mppIntensityEnergy_eq_iff (hF S) hle h0.le le_rfl (hfin S)]
    exact ⟨fun h => le_antisymm h ((hG S).mppIntensityEnergy_le (hF S) hle h0.le le_rfl),
      fun h => h.le⟩

/-- **The rate form is weaker.** Under the hypotheses of `monotone_mppIntensityEnergy_sub`, a
bounded defect has rate `0`: `D_S / S → 0`. A defect that is positive but bounded (a loss of
information confined to a bounded window of time) therefore passes the rate test, which so does
not characterise the vanishing of the defect. -/
theorem tendsto_mppIntensityEnergy_sub_div_of_ne_top
    {D : ℝ → ℝ≥0∞} (hD : (⨆ S, D S) ≠ ⊤) :
    Tendsto (fun S => D S / ENNReal.ofReal S) atTop (𝓝 0) := by
  have hC : Tendsto (fun S : ℝ => (⨆ S, D S) / ENNReal.ofReal S) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hD)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ => zero_le)
    fun S => ENNReal.div_le_div_right (le_iSup D S) _

end HalfLine

/-! ### The entropy on `𝓕_t` along a filtration -/

section Trim

variable {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}

/-- **The entropy on `𝓕_t` increases with `t`** (data processing): for finite measures `Q`, `P`
and a filtration `𝓖`, `t ↦ KL(Q|𝓖_t ‖ P|𝓖_t)` is non-decreasing. -/
theorem monotone_klDiv_trim (𝓖 : Filtration ι mΩ) (Q P : Measure Ω) [IsFiniteMeasure Q]
    [IsFiniteMeasure P] : Monotone fun t => klDiv (Q.trim (𝓖.le t)) (P.trim (𝓖.le t)) := by
  intro s t hst
  have h := klDiv_trim_le (Q.trim (𝓖.le t)) (P.trim (𝓖.le t)) (𝓖.mono hst)
  rwa [trim_trim, trim_trim] at h

end Trim

/-! ### Girsanov–Poisson laws: a lower bound for the entropy on `𝓕_t` -/

section Affinity

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {ν : Measure E}
  [IsFiniteMeasure ν] {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **The Hellinger affinity bounds the entropy on `𝓕_t` from below.** For a locally finite
factor with Markov Girsanov kernels and a non-explosive `Pʸ`, let `ε = E_P[√L_t]` be the Hellinger
affinity of `Pʸ` and `P` on `𝓕_t`. Then for every `s ≥ 0`,
`s (1 - ε) - (eˢ - 1) ε ≤ KL(Pʸ|𝓕_t ‖ P|𝓕_t)`: the test set is `{L_t > 1}`, of `Pʸ`-probability
at least `1 - ε` and `P`-probability at most `ε`, in the entropy inequality
`s Q(B) - (eˢ - 1) P(B) ≤ KL(Q ‖ P)`. -/
theorem IsMPPLocallyFinite.ofReal_sub_le_klDiv_trim (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (s * (1 - (∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)).toReal) -
      (exp s - 1) * (∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)).toReal) ≤
    klDiv ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t))
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set L := poissonPredGirsanovDensityAt ν y t with hLdef
  set ε := ∫⁻ ω, L ω ^ (1 / 2 : ℝ) ∂P with hε
  obtain ⟨L', hLL', hmart⟩ := hloc.exists_martingale_poissonPredGirsanovDensityAt z₀ hy hexpl
  have hf : Measurable[𝒢 t] fun ω => (L' t ω).toReal := (hmart.stronglyAdapted t).measurable
  set B := {ω | (L' t ω).toReal ≤ 1} with hBdef
  have hB : MeasurableSet[𝒢 t] B := measurableSet_le hf measurable_const
  have hLm := hloc.measurable_poissonPredGirsanovDensityAt z₀ hy (ENNReal.coe_lt_top (r := t))
  have hL1 : ∫⁻ ω, L ω ∂P ≤ 1 :=
    hloc.lintegral_poissonPredGirsanovDensityAt_le_one z₀ hy ENNReal.coe_lt_top
  have hfin : ∀ᵐ ω ∂P, L ω ≠ ⊤ :=
    (ae_lt_top hLm (ne_top_of_le_ne_top ENNReal.one_ne_top hL1)).mono fun _ h => h.ne
  have hεfin : ε ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, L ω ∂P + 1)
      (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top hL1, ENNReal.one_ne_top⟩) ?_
    calc ε ≤ ∫⁻ ω, (L ω + 1) ∂P := lintegral_mono fun ω => rpow_half_le_add_one (L ω)
      _ = ∫⁻ ω, L ω ∂P + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
  -- `Q(B) ≤ ε` and `P(Bᶜ) ≤ ε`
  have hQB : Q B ≤ ε := by
    rw [hloc.mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy ENNReal.coe_lt_top
      (hexpl t) hB]
    refine le_trans ?_ (setLIntegral_le_lintegral B _)
    refine lintegral_mono_ae ((ae_restrict_iff' (𝒢.le t _ hB)).2 ?_)
    filter_upwards [hLL' t, hfin] with ω h hfin' hω
    have h1 : L ω ≤ 1 := by
      have h2 : (L ω).toReal ≤ 1 := by rw [hLdef, ← h]; exact hω
      rw [← ENNReal.ofReal_toReal hfin']
      exact ENNReal.ofReal_le_one.2 h2
    calc L ω = L ω ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ L ω ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge h1 (by norm_num)
  have hPB : P Bᶜ ≤ ε := by
    rw [← setLIntegral_one]
    refine le_trans ?_ (setLIntegral_le_lintegral Bᶜ _)
    refine lintegral_mono_ae ((ae_restrict_iff' (𝒢.le t _ hB.compl)).2 ?_)
    filter_upwards [hLL' t, hfin] with ω h hfin' hω
    have h2 : 1 < (L ω).toReal := by rw [hLdef, ← h]; exact not_le.1 hω
    have h3 : 1 ≤ L ω := by
      rw [← ENNReal.ofReal_toReal hfin', ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h2.le
    exact ENNReal.one_le_rpow h3 (by norm_num)
  -- the entropy inequality on the test set `Bᶜ`
  have hDV := @TauCeti.ofReal_mul_measureReal_sub_le_klDiv _ (𝒢 t) (Q.trim (𝒢.le t))
    (P.trim (𝒢.le t)) _ _ Bᶜ s
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  have hQc : (Q.trim (𝒢.le t)).real Bᶜ = 1 - Q.real B := by
    rw [measureReal_def, trim_measurableSet_eq _ hB.compl, ← measureReal_def,
      probReal_compl_eq_one_sub (𝒢.le t _ hB)]
  have hPc : (P.trim (𝒢.le t)).real Bᶜ = P.real Bᶜ := by
    rw [measureReal_def, trim_measurableSet_eq _ hB.compl, ← measureReal_def]
  rw [hQc, hPc]
  have h1 : Q.real B ≤ ε.toReal := ENNReal.toReal_mono hεfin hQB
  have h2 : P.real Bᶜ ≤ ε.toReal := ENNReal.toReal_mono hεfin hPB
  have h3 : 0 ≤ exp s - 1 := by linarith [add_one_le_exp s]
  nlinarith

end Affinity

/-! ### Counts and their exponential moments under the Poisson law -/

section Counts

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- The number of points `k ≥ 1` in `[0, t] × A`, written as a sum over the points. -/
theorem mppCounting_Iic_prod_eq_tsum {t : ℝ≥0∞} (ht : t ≠ ⊤) {A : Set E} (hA : MeasurableSet A)
    (ω : ℕ → ℝ≥0∞ × E) :
    mppCounting seqTime seqMark ω (Iic t ×ˢ A) =
      ∑' n, if seqTime (n + 1) ω ≤ t then A.indicator 1 (seqMark (n + 1) ω) else 0 := by
  rw [mppCounting_apply ω (measurableSet_Iic.prod hA)]
  refine tsum_congr fun n => ?_
  simp only [mppNext]
  by_cases h1 : seqTime (n + 1) ω ≤ t
  · have h2 : seqTime (n + 1) ω < ⊤ := lt_of_le_of_lt h1 (lt_top_iff_ne_top.2 ht)
    by_cases h3 : seqMark (n + 1) ω ∈ A <;> simp [indicator, h1, h2, h3]
  · simp [indicator, h1]

omit [MeasurableSpace E] in
/-- On the stratum `{Tₘ ≤ t < Tₘ₊₁}`, a sum over the points of `[0, t]` is a sum over the first
`m` points. -/
theorem tsum_ite_seqTime_le_eq_sum_of_mem {t : ℝ≥0∞} {m : ℕ} {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppStratum seqTime m t) (f : E → ℝ≥0∞) :
    (∑' n, if seqTime (n + 1) ω ≤ t then f (seqMark (n + 1) ω) else 0) =
      ∑ k ∈ Finset.range m, f (seqMark (k + 1) ω) := by
  have hmono := monotone_of_mem_mppIncreasing hω.1
  have hiff (n : ℕ) : seqTime (n + 1) ω ≤ t ↔ n < m := by
    constructor
    · intro hn
      by_contra hnm
      exact absurd ((hmono (Nat.succ_le_succ (not_lt.1 hnm))).trans hn) (not_le.2 hω.2.2)
    · intro hn
      have hm0 : m ≠ 0 := by omega
      exact (hmono (Nat.succ_le_of_lt hn)).trans (hω.2.1.resolve_left hm0)
  rw [tsum_eq_sum (s := Finset.range m) fun n hn =>
    ite_eq_right ((hiff n).not.2 (by simpa using hn))]
  exact Finset.sum_congr rfl fun n hn => ite_eq_left ((hiff n).2 (Finset.mem_range.1 hn))

/-- The Lebesgue measure of `(0, t]` in `[0, ∞]` is `t`. -/
theorem ennvolume_Ioc_zero (t : ℝ≥0∞) : ennvolume (Ioc 0 t) = t := by
  refine le_antisymm ((measure_mono Ioc_subset_Iic_self).trans (ennvolume_Iic t).le) ?_
  calc t = ennvolume (Ioo 0 t) := by rw [ennvolume_Ioo, tsub_zero]
    _ ≤ ennvolume (Ioc 0 t) := measure_mono Ioo_subset_Ioc_self

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E]

/-- **The exponential moments of a Poisson count**: under the Poisson process with mark
intensity `ν` started at `(0, z₀)`, the number `N` of points in `[0, t] × A` has
`E[e^{s N}] = exp(t (eˢ - 1) ν(A))` for every real `s`. From lean-pool's exponential formula
`lintegral_mppProdAt` with the factor `e^{s 1_A(z)}`. -/
theorem lintegral_ofReal_exp_mul_mppCounting_poissonMPPKernel (z₀ : E) {t : ℝ≥0∞} (ht : t ≠ ⊤)
    {A : Set E} (hA : MeasurableSet A) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (exp (s * (mppCounting seqTime seqMark ω (Iic t ×ˢ A)).toReal))
        ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))) =
      ENNReal.ofReal (exp (t.toReal * ((exp s - 1) * ν.real A))) := by
  set ψ : ℝ≥0∞ × E → ℝ≥0∞ := fun q => ENNReal.ofReal (exp (s * A.indicator 1 q.2)) with hψdef
  have hind : Measurable fun z : E => A.indicator (1 : E → ℝ) z := measurable_one.indicator hA
  have hψ : Measurable ψ :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (measurable_const.mul
      (hind.comp measurable_snd)))
  have hbd : ∀ z, min s 0 ≤ s * A.indicator (1 : E → ℝ) z ∧
      s * A.indicator (1 : E → ℝ) z ≤ max s 0 := fun z => by
    by_cases hz : z ∈ A <;> simp [hz]
  have hε : ENNReal.ofReal (exp (min s 0)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact exp_pos _
  have hψε : ∀ q, ENNReal.ofReal (exp (min s 0)) ≤ ψ q := fun q =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.2 (hbd q.2).1)
  have hψC : ∀ q, ψ q ≤ ENNReal.ofReal (exp (max s 0)) := fun q =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.2 (hbd q.2).2)
  have hμ₀ : ∀ᵐ q ∂(Measure.dirac ((0 : ℝ≥0∞), z₀)), q.1 = 0 :=
    (ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl
  have hexp := lintegral_mppProdAt (ν := ν) (t := t) z₀ hψ hε ENNReal.ofReal_ne_top hψε hψC hμ₀
    (lt_top_iff_ne_top.2 ht)
  have hint : ∫ p in Ioc 0 t ×ˢ univ, ((ψ p).toReal - 1) ∂(ennvolume.prod ν) =
      t.toReal * ((exp s - 1) * ν.real A) := by
    have hfun : (fun p : ℝ≥0∞ × E => (ψ p).toReal - 1) =
        fun p => A.indicator (fun _ => exp s - 1) p.2 := by
      funext p
      rw [hψdef, ENNReal.toReal_ofReal (exp_pos _).le]
      by_cases hz : p.2 ∈ A <;> simp [hz]
    rw [hfun, ← Measure.restrict_univ (μ := ν), ← Measure.prod_restrict, Measure.restrict_univ,
      integral_fun_snd, integral_indicator_const _ hA, measureReal_def, Measure.restrict_apply_univ,
      ennvolume_Ioc_zero, smul_eq_mul, smul_eq_mul, Measure.restrict_univ, mul_comm (ν.real A)]
  rw [← hint, ← hexp]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := Measure.dirac
    ((0 : ℝ≥0∞), z₀)) (ν := ν) z₀ ht] with ω hω
  obtain ⟨m, hm⟩ := mem_iUnion.1 hω
  rw [mppProdAt_of_mem hm, mppCounting_Iic_prod_eq_tsum ht hA,
    tsum_ite_seqTime_le_eq_sum_of_mem hm, ENNReal.toReal_sum fun k _ => by
      by_cases hz : seqMark (k + 1) ω ∈ A <;> simp [hz], Finset.mul_sum, exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun k _ => (exp_pos _).le]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [hψdef, seqMark]
  congr 3
  by_cases hz : (ω (k + 1)).2 ∈ A <;> simp [hz]

/-- A trace of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_trim {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) : IsProbabilityMeasure (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_univ⟩

/-- **The counts bound the entropy on `𝓕_t` from below** (Donsker–Varadhan with the test function
`s N`, `N` the number of points in `[0, t] × A`). For every probability `Q` on the canonical space
with `E_Q N < ∞` and every real `s`,
`s E_Q N - t (eˢ - 1) ν(A) ≤ KL(Q|𝓕_t ‖ P|𝓕_t)`, `P` the Poisson process with mark intensity
`ν`: the Poisson side is `log E_P[e^{s N}] = t (eˢ - 1) ν(A)`. -/
theorem ofReal_mul_sub_le_klDiv_trim_poissonMPPKernel (z₀ : E) (t : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) (s : ℝ) {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q]
    (hQ : ∫⁻ ω, mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A) ∂Q ≠ ⊤) :
    ENNReal.ofReal (s * (∫⁻ ω, mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A) ∂Q).toReal -
        t * ((exp s - 1) * ν.real A)) ≤
      klDiv (Q.trim ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t))
        ((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
          ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t)) := by
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set P := mppLaw (poissonMPPKernel ν z₀) (Measure.dirac ((0 : ℝ≥0∞), z₀)) with hP
  set N : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ := fun ω =>
    mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A) with hNdef
  have hN : Measurable[𝒢 t] N := by
    have h := measurable_mppCounting_inter (measurable_seqTime (E := E)) measurable_seqMark
      (t : ℝ≥0∞) ((measurableSet_Iic (a := (t : ℝ≥0∞))).prod hA)
    have hset : (Iic (t : ℝ≥0∞) ×ˢ A) ∩ (Iic (t : ℝ≥0∞) ×ˢ univ) = Iic (t : ℝ≥0∞) ×ˢ A := by
      rw [prod_inter_prod, inter_self, inter_univ]
    rw [hset] at h
    exact h
  have := isProbabilityMeasure_trim (μ := Q) (𝒢.le t)
  have := isProbabilityMeasure_trim (μ := P) (𝒢.le t)
  set f : (ℕ → ℝ≥0∞ × E) → ℝ := fun ω => s * (N ω).toReal with hfdef
  have hf : Measurable[𝒢 t] f := measurable_const.mul hN.ennreal_toReal
  have hNQ : ∫⁻ ω, N ω ∂(Q.trim (𝒢.le t)) = ∫⁻ ω, N ω ∂Q := lintegral_trim _ hN
  have hfi : Integrable f (Q.trim (𝒢.le t)) :=
    (integrable_toReal_of_lintegral_ne_top hN.aemeasurable (by rwa [hNQ])).const_mul s
  have hE : Measurable[𝒢 t] fun ω => ENNReal.ofReal (exp (f ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp hf)
  have hEP : ∫⁻ ω, ENNReal.ofReal (exp (f ω)) ∂(P.trim (𝒢.le t)) =
      ENNReal.ofReal (exp ((t : ℝ≥0∞).toReal * ((exp s - 1) * ν.real A))) := by
    rw [lintegral_trim _ hE]
    exact lintegral_ofReal_exp_mul_mppCounting_poissonMPPKernel z₀ ENNReal.coe_ne_top hA s
  have hef : Integrable (fun ω => exp (f ω)) (P.trim (𝒢.le t)) := by
    refine (integrable_toReal_of_lintegral_ne_top hE.aemeasurable
      (by rw [hEP]; exact ENNReal.ofReal_ne_top)).congr (ae_of_all _ fun ω => ?_)
    exact ENNReal.toReal_ofReal (exp_pos _).le
  have hDV := @TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv _ (𝒢 t)
    (Q.trim (𝒢.le t)) (P.trim (𝒢.le t)) f _ _ hfi hef
  have h1 : ∫ ω, f ω ∂(Q.trim (𝒢.le t)) = s * (∫⁻ ω, N ω ∂Q).toReal := by
    rw [integral_const_mul, integral_toReal hN.aemeasurable (ae_lt_top hN (by rwa [hNQ])), hNQ]
  have h2 : ∫ ω, exp (f ω) ∂(P.trim (𝒢.le t)) =
      exp ((t : ℝ≥0∞).toReal * ((exp s - 1) * ν.real A)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (exp_pos _).le)
      (measurable_exp.comp hf).aestronglyMeasurable, hEP, ENNReal.toReal_ofReal (exp_pos _).le]
  rw [h1, h2, log_exp, ENNReal.coe_toReal] at hDV
  exact hDV

end Counts

/-! ### A lower bound for mean counts -/

section CountLowerBound

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ν : Measure E} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}

/-- **A lower bound for the mean number of points**: if the intensity is at least `μ(z)` on
`(0, τ] × E`, almost surely, then `E #{n : Tₙ ≤ τ, Zₙ ∈ A} ≥ τ ∫_A μ dν`. -/
theorem HasPredictableIntensity.mul_setLIntegral_le_lintegral_tsum [IsProbabilityMeasure P]
    [SFinite ν] (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {μ : E → ℝ≥0∞}
    (hμ : Measurable μ) {A : Set E} (hA : MeasurableSet A)
    (hlam : ∀ᵐ ω ∂P, ∀ t z, 0 < t → t ≤ ENNReal.ofReal τ → μ z ≤ lam ((t, ω), z)) :
    ENNReal.ofReal τ * ∫⁻ z in A, μ z ∂ν ≤
      ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then A.indicator 1 (Z n ω) else 0) ∂P := by
  set ρ := (volume.restrict (Ioc 0 τ)).prod ν with hρ
  have hρ' : ρ = (volume.prod ν).restrict (Ioc 0 τ ×ˢ univ) := by
    rw [hρ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hind : Measurable fun z : E => A.indicator (1 : E → ℝ≥0∞) z := measurable_one.indicator hA
  have hH : Measurable[predictableMark 𝓕] fun x : (ℝ≥0∞ × Ω) × E => A.indicator 1 x.2 :=
    hind.comp (@measurable_snd _ _ 𝓕.predictable _)
  have h := H.lintegral_tsum _ hH
  simp only at h
  rw [h]
  have hconst : ∫⁻ q, A.indicator 1 q.2 * μ q.2 ∂ρ = ENNReal.ofReal τ * ∫⁻ z in A, μ z ∂ν := by
    rw [hρ, lintegral_prod (f := fun q : ℝ × E => A.indicator 1 q.2 * μ q.2)
      ((hind.comp measurable_snd).mul (hμ.comp measurable_snd)).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [mul_comm, ← lintegral_indicator hA]
    congr 2
    funext z
    by_cases hz : z ∈ A <;> simp [hz]
  calc ENNReal.ofReal τ * ∫⁻ z in A, μ z ∂ν = ∫⁻ ω, ∫⁻ q, A.indicator 1 q.2 * μ q.2 ∂ρ ∂P := by
        rw [hconst, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        refine lintegral_mono_ae (hlam.mono fun ω hω => ?_)
        rw [hρ', ← hρ, hρ']
        refine setLIntegral_mono' ((measurableSet_Ioc (a := (0 : ℝ)) (b := τ)).prod
          MeasurableSet.univ) fun q hq => ?_
        gcongr
        exact hω _ _ (ENNReal.ofReal_pos.2 hq.1.1) (ENNReal.ofReal_le_ofReal hq.1.2)

end CountLowerBound

/-! ### Hawkes clocks on the half-line -/

section Hawkes

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ν : Measure E}
  [IsFiniteMeasure ν] {μ : E → ℝ≥0∞} {h : ℝ≥0∞ × E × E → ℝ≥0∞}

/-- **The entropy on `𝓕_t` of a non-trivial subcritical Hawkes law tends to infinity.** Let `P`
be the Poisson process with finite mark intensity `ν` and `Pᴴ` the Hawkes law of baseline `μ`
and kernel `h` (`hawkesFactor`), both started at `(0, z₀)`, in the class of
`trim_iSup_mppLaw_hawkesFactor_mutuallySingular`. Unless `μ = 1` `ν`-a.e. and the excitation
vanishes, `KL(Pᴴ|𝓕_t ‖ P|𝓕_t) → ∞` as `t → ∞`, non-decreasingly. So `KL(Pᴴ ‖ P) = ∞` on `𝓕_∞`
for every non-trivial Hawkes law of the class. -/
theorem tendsto_klDiv_trim_mppLaw_hawkesFactor_atTop (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
      ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0)) :
    Tendsto (fun t : ℝ≥0 => klDiv
      ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t))
      ((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t)))
      atTop (𝓝 ⊤) := by
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set P := mppLaw (poissonMPPKernel ν z₀) (Measure.dirac ((0 : ℝ≥0∞), z₀)) with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
    (Measure.dirac ((0 : ℝ≥0∞), z₀)) with hQ
  set K := fun t : ℝ≥0 => klDiv (Q.trim (𝒢.le t)) (P.trim (𝒢.le t)) with hK
  have hlim := tendsto_atTop_iSup (monotone_klDiv_trim 𝒢 Q P)
  suffices hsup : (⨆ t, K t) = ⊤ by rwa [hsup] at hlim
  have hloc := (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos fun z' =>
    ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMPPLocallyFinite
  have hexpl := ae_exists_lt_seqTime_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc
  set ε : ℕ → ℝ := fun n => (∫⁻ ω, poissonPredGirsanovDensityAt ν (hawkesFactor μ h)
    ((n : ℝ≥0) : ℝ≥0∞) ω ^ (1 / 2 : ℝ) ∂P).toReal with hεdef
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt_hawkesFactor z₀ hμ hh hμfin
        hμpos hc hhc hμtop hhtop hnot)
    rwa [ENNReal.toReal_zero] at this
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set s : ℝ := r + 1 with hs
  have hg : Tendsto (fun n => s * (1 - ε n) - (exp s - 1) * ε n) atTop (𝓝 s) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ)).sub hε).const_mul s).sub
      (hε.const_mul (exp s - 1))
    simpa using this
  obtain ⟨n, hn⟩ := (hg.eventually (lt_mem_nhds (show (r : ℝ) < s by simp [s]))).exists
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (s * (1 - ε n) - (exp s - 1) * ε n) := ENNReal.ofReal_le_ofReal hn.le
    _ ≤ K n := hloc.ofReal_sub_le_klDiv_trim z₀ (measurable_hawkesFactor hμ hh) hexpl (n : ℝ≥0)
      (by positivity)
    _ ≤ ⨆ t, K t := le_iSup K _

/-- **The Hawkes intensity is at least the baseline**, almost surely under the Hawkes law, at
every time of `(0, τ]`. -/
theorem ae_le_mppPredIntensity_hawkesFactor (z₀ : E) (hμ : Measurable μ) (hh : Measurable h)
    (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (τ : ℝ≥0) :
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))), ∀ t z, 0 < t → t ≤ (τ : ℝ≥0∞) →
      μ z ≤ (mppPredIntensity (hawkesFactor μ h) ((t, ω), z) : ℝ≥0∞) := by
  have hμ₀ : ∀ᵐ q ∂(Measure.dirac ((0 : ℝ≥0∞), z₀)), q.1 = 0 :=
    (ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl
  filter_upwards [ae_exists_lt_seqTime_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc τ,
    ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) z₀ (measurable_hawkesFactor hμ hh),
    ae_seqTime_zero_eq_zero_mppLaw hμ₀] with ω hexp hinc h0 t z ht htτ
  obtain ⟨N, hN⟩ := hexp
  have hcut := cutTime_eq hinc h0
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_of_lt_of_le (T := fun k => cutTime k ω) (t := t)
    (by rw [hcut 0, h0]; exact ht) ⟨N, by rw [hcut N]; exact htτ.trans hN.le⟩
  have hfin : hawkesFactor μ h n (mppHist cutTime seqMark n ω, (t, z)) ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨hμtop _, ENNReal.sum_ne_top.2 fun i _ => ?_⟩
    split_ifs
    · exact hhtop _
    · exact ENNReal.zero_ne_top
  rw [mppPredIntensity_of_mem_Ioc z h1 h2, ENNReal.coe_toNNReal hfin]
  exact le_self_add

omit [StandardBorelSpace E] [Nonempty E] in
/-- Under the Hawkes law, the points `cutTime` of the intensity are the coordinates `seqTime`:
the count of the points `k ≥ 1` in `[0, t] × A` in the two forms. -/
theorem ae_tsum_cutTime_eq_mppCounting_hawkesFactor (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (t : ℝ≥0) {A : Set E} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))),
      (∑' n, if cutTime (n + 1) ω ≤ ENNReal.ofReal (t : ℝ) then
        A.indicator 1 (seqMark (n + 1) ω) else 0) =
        mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A) := by
  have hμ₀ : ∀ᵐ q ∂(Measure.dirac ((0 : ℝ≥0∞), z₀)), q.1 = 0 :=
    (ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl
  filter_upwards [ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) z₀
    (measurable_hawkesFactor hμ hh), ae_seqTime_zero_eq_zero_mppLaw hμ₀] with ω hinc h0
  rw [ENNReal.ofReal_coe_nnreal, mppCounting_Iic_prod_eq_tsum ENNReal.coe_ne_top hA]
  simp only [cutTime_eq hinc h0]

/-- The mean counts of the Hawkes law: at least `t ∫_A μ dν`, at most `t ∫ μ dν / (1 - c)`. -/
theorem lintegral_mppCounting_hawkesFactor_mem_Icc (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (t : ℝ≥0) {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal t * ∫⁻ z in A, μ z ∂ν ≤
        ∫⁻ ω, mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A)
          ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
            (Measure.dirac (0, z₀))) ∧
      ∫⁻ ω, mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A)
          ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
            (Measure.dirac (0, z₀))) ≤ ENNReal.ofReal t * (∫⁻ z, μ z ∂ν) / (1 - c) := by
  have hhfin : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≠ ⊤ := fun z' =>
    ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne
  have H := hasPredictableIntensity_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hhfin
    (τ := (t : ℝ)) t.val_nonneg
  have hcnt := ae_tsum_cutTime_eq_mppCounting_hawkesFactor (ν := ν) z₀ hμ hh t hA
  refine ⟨?_, ?_⟩
  · have hlam := ae_le_mppPredIntensity_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc hμtop hhtop t
    have h := H.mul_setLIntegral_le_lintegral_tsum hμ hA (by
      filter_upwards [hlam] with ω hω t' z ht' htτ
      exact hω t' z ht' (by rwa [ENNReal.ofReal_coe_nnreal] at htτ))
    rwa [lintegral_congr_ae hcnt] at h
  · refine le_trans ?_ (lintegral_count_mppLaw_hawkesFactor_le z₀ hμ hh hμfin hμpos hc hhc
        t.val_nonneg)
    rw [← lintegral_congr_ae hcnt]
    refine lintegral_mono fun ω => tsum_le_tsum fun n => ?_
    split_ifs
    · exact indicator_le_self' (fun _ _ => zero_le) _
    · exact le_rfl

/-- **The entropy of a Hawkes law on `𝓕_t` grows at least linearly when the baseline exceeds
the reference rate on average over a set of marks.** For a set `A` of marks with `ν(A) > 0` on
which the mean baseline `m = ∫_A μ dν / ν(A)` is at least `1`, under the hypotheses of
`trim_iSup_mppLaw_hawkesFactor_mutuallySingular` without non-triviality,
`t ν(A) 𝔥(m) ≤ KL(Pᴴ|𝓕_t ‖ P|𝓕_t)` for every `t`, with `𝔥(m) = m log m - m + 1 > 0` for `m > 1`.
So `lim inf KL_t / t ≥ ν(A) 𝔥(m)`. -/
theorem ofReal_mul_klFun_le_klDiv_trim_mppLaw_hawkesFactor (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    {A : Set E} (hA : MeasurableSet A) (hνA : ν A ≠ 0)
    (hm : 1 ≤ (∫⁻ z in A, μ z ∂ν).toReal / ν.real A) (t : ℝ≥0) :
    ENNReal.ofReal (t * (ν.real A * klFun ((∫⁻ z in A, μ z ∂ν).toReal / ν.real A))) ≤
      klDiv ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
          (Measure.dirac (0, z₀))).trim
          ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t))
        ((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
          ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t)) := by
  set m := (∫⁻ z in A, μ z ∂ν).toReal / ν.real A with hmdef
  have hνA' : 0 < ν.real A := ENNReal.toReal_pos hνA (measure_ne_top _ _)
  have hm0 : 0 < m := one_pos.trans_le hm
  obtain ⟨hlow, hup⟩ := lintegral_mppCounting_hawkesFactor_mem_Icc z₀ hμ hh hμfin hμpos hc hhc
    hμtop hhtop t hA
  have hfin : ∫⁻ ω, mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ A)
      ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      (tsub_pos_of_lt hc).ne') hup
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_mul_sub_le_klDiv_trim_poissonMPPKernel z₀ t hA (log m) hfin)
  have hAfin : ∫⁻ z in A, μ z ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top hμfin (setLIntegral_le_lintegral A _)
  have hlowR := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal t.coe_nonneg,
    show (∫⁻ z in A, μ z ∂ν).toReal = m * ν.real A by rw [hmdef]; field_simp] at hlowR
  rw [exp_log hm0, klFun_apply]
  have := mul_le_mul_of_nonneg_left hlowR (log_nonneg hm)
  nlinarith

/-- **The entropy of a Hawkes law on `𝓕_t` grows at least linearly when its mean rate stays
below the reference rate.** With `m = ∫ μ dν / ((1 - c) ν(E)) ≤ 1` (the mean number of points
per unit time and unit mark mass is at most `m`, `lintegral_count_mppLaw_hawkesFactor_le`),
`t ν(E) 𝔥(m) ≤ KL(Pᴴ|𝓕_t ‖ P|𝓕_t)` for every `t`, and `𝔥(m) > 0` for `m < 1`. -/
theorem ofReal_mul_klFun_le_klDiv_trim_mppLaw_hawkesFactor_of_le_one (z₀ : E)
    (hμ : Measurable μ) (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤)
    (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (hm : ((∫⁻ z, μ z ∂ν) / (1 - c)).toReal / ν.real univ ≤ 1) (t : ℝ≥0) :
    ENNReal.ofReal (t * (ν.real univ *
        klFun (((∫⁻ z, μ z ∂ν) / (1 - c)).toReal / ν.real univ))) ≤
      klDiv ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
          (Measure.dirac (0, z₀))).trim
          ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t))
        ((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
          ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t)) := by
  set m := ((∫⁻ z, μ z ∂ν) / (1 - c)).toReal / ν.real univ with hmdef
  have hc1 : (1 - c) ≠ 0 := (tsub_pos_of_lt hc).ne'
  have hU : (∫⁻ z, μ z ∂ν) / (1 - c) ≠ ⊤ := ENNReal.div_ne_top hμfin hc1
  have hU0 : (∫⁻ z, μ z ∂ν) / (1 - c) ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨hμpos, ENNReal.sub_ne_top ENNReal.one_ne_top⟩
  have hν : ν univ ≠ 0 := by
    intro h0
    exact hμpos (by rw [Measure.measure_univ_eq_zero.1 h0, lintegral_zero_measure])
  have hν' : 0 < ν.real univ := ENNReal.toReal_pos hν (measure_ne_top _ _)
  have hm0 : 0 < m := div_pos (ENNReal.toReal_pos hU0 hU) hν'
  obtain ⟨-, hup⟩ := lintegral_mppCounting_hawkesFactor_mem_Icc z₀ hμ hh hμfin hμpos hc hhc
    hμtop hhtop t MeasurableSet.univ
  have hfin : ∫⁻ ω, mppCounting seqTime seqMark ω (Iic (t : ℝ≥0∞) ×ˢ univ)
      ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      hc1) hup
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_mul_sub_le_klDiv_trim_poissonMPPKernel z₀ t MeasurableSet.univ (log m) hfin)
  have hupR := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hμfin) hc1) hup
  rw [mul_div_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal t.coe_nonneg,
    show ((∫⁻ z, μ z ∂ν) / (1 - c)).toReal = m * ν.real univ by rw [hmdef]; field_simp] at hupR
  rw [exp_log hm0, klFun_apply]
  have := mul_le_mul_of_nonpos_left hupR (log_nonpos hm0.le hm)
  nlinarith

end Hawkes

end ProbabilityTheory.MarkedPointProcess
