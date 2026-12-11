/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Fuglede–Kadison determinant of a commutative von Neumann algebra

Adapted and generalized from GrothendieckArchivesProofs.

Fuglede and Kadison defined `Δ(A) = exp τ(log |A|)` for invertible operators in a finite
factor with normalised trace `τ`. For invertible complex multiplication operators on a probability
space, the same formula is `Δ_μ(f) = exp ∫ log ‖f‖ ∂μ` with `τ(f) = ∫ f ∂μ`.
This file studies the formula for arbitrary measures on almost-everywhere nonzero functions with
integrable log-norm. The Lean definition uses the total real logarithm and Bochner integral and
therefore gives `Δ_μ(0) = 1`. The analytic extension in §5 of the paper vanishes at zero.
For a semifinite trace, such as Lebesgue measure on `[0, ∞[`, the results apply to essentially
bounded functions bounded away from zero with integrable difference from `1`.

## Main definitions

* `MeasureTheory.fugledeKadisonDet μ f`: `exp ∫ log ‖f‖ ∂μ`.

## Main statements

* `MeasureTheory.fugledeKadisonDet_mul`: multiplicativity, `Δ(ab) = Δ(a) Δ(b)`, when `a` and `b`
  are almost everywhere nonzero and `log ‖a‖`, `log ‖b‖` are integrable.
* `log_norm_le_log_norm_add_inv_mul_norm_sub`, `MeasureTheory.integral_log_norm_le` and
  `MeasureTheory.fugledeKadisonDet_le_mul_exp`: if `‖f‖ ≥ δ > 0` then
  `Δ(g) ≤ Δ(f) exp(δ⁻¹ ‖g − f‖₁)`, by concavity of `log`.
* `MeasureTheory.eventually_fugledeKadisonDet_lt`: upper semicontinuity of `Δ` for the `L¹` (trace)
  norm at a function bounded away from `0`, assuming each difference is integrable and each
  approximant is almost everywhere nonzero with integrable log-norm.
* `MeasureTheory.integrable_log_norm_of_memLp_top`: for a finite measure, an invertible element
  of `L^∞(μ)` has an integrable `log ‖f‖`;
  `MeasureTheory.eventually_fugledeKadisonDet_lt_of_memLp_top` is the corresponding upper
  semicontinuity on `L^∞(μ)`.
* `MeasureTheory.integrable_log_norm_one_add`, `MeasureTheory.fugledeKadisonDet_one_add_mul` and
  `MeasureTheory.eventually_fugledeKadisonDet_one_add_lt`: the formula on `1 + L¹(μ)` for an
  arbitrary measure, when each function has its own positive almost-everywhere lower norm bound.
* `MeasureTheory.exists_not_tendsto_fugledeKadisonDet` and its instance
  `MeasureTheory.exists_not_tendsto_fugledeKadisonDet_Icc` on `L^∞[0, 1]`: `Δ` is not continuous
  for the `L¹` norm. If the measurable sets `sᵢ` have positive finite measure tending to `0`, the
  functions `aᵢ` equal to `exp(−1/μ(sᵢ))` on
  `sᵢ` and to `1` elsewhere are invertible in `L^∞`, `‖aᵢ − 1‖₁ → 0`, and `Δ(aᵢ) = e⁻¹` for every
  `i`, while `Δ(1) = 1`.

## References

* B. Fuglede and R. V. Kadison, *Determinant theory in finite factors*, Ann. of Math. (2) 55
  (1952), 520–530, doi:10.2307/1969645, §2, Theorem 1(1°), for multiplicativity with
  normalised trace. The arbitrary-measure formula is a commutative variant.
  Lemma 5(3°), p. 528, concerns the analytic extension under uniform operator-norm convergence.
  The trace-norm variant here follows from concavity of `log`.
* B. Küster, *Discontinuity of the Fuglede-Kadison determinant on a group von Neumann algebra*,
  Communications in Mathematics 22 (2014), 141–149, Proposition 2,
  https://cm.osu.cz/sites/default/files/contents/22-2/cm022-2014-2_141-149.pdf,
  for the analogous shrinking-set example on the circle
  in the strong operator topology.
-/

@[expose] public section

open Set Filter Topology

/-- For `‖a‖ ≥ δ > 0` and `b ≠ 0`, `log ‖b‖ ≤ log ‖a‖ + δ⁻¹ ‖b − a‖`, by concavity of `log`. -/
theorem log_norm_le_log_norm_add_inv_mul_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    {a b : E} {δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ ‖a‖) (hb : 0 < ‖b‖) :
    Real.log ‖b‖ ≤ Real.log ‖a‖ + δ⁻¹ * ‖b - a‖ := by
  have ha0 : 0 < ‖a‖ := hδ.trans_le ha
  have h1 : Real.log ‖b‖ - Real.log ‖a‖ ≤ ‖b‖ / ‖a‖ - 1 := by
    rw [← Real.log_div hb.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb ha0)
  have h2 : ‖b‖ / ‖a‖ - 1 ≤ ‖b - a‖ / ‖a‖ := by
    rw [div_sub_one ha0.ne']
    exact div_le_div_of_nonneg_right (norm_sub_norm_le b a) ha0.le
  have h3 : ‖b - a‖ / ‖a‖ ≤ δ⁻¹ * ‖b - a‖ := by
    rw [div_eq_inv_mul]; gcongr
  linarith

namespace MeasureTheory

variable {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The commutative Fuglede–Kadison formula `Δ_μ(f) = exp ∫ log ‖f‖ ∂μ`, interpreted as a
determinant on almost-everywhere nonzero functions with integrable log-norm. On a probability
space this gives the normalised-trace formula for invertible complex multiplication operators.
The total Lean expression gives `Δ_μ(0) = 1` by the conventions of `Real.log` and the Bochner
integral. -/
noncomputable def fugledeKadisonDet [Norm 𝕜] (μ : Measure α) (f : α → 𝕜) : ℝ :=
  Real.exp (∫ x, Real.log ‖f x‖ ∂μ)

theorem fugledeKadisonDet_def [Norm 𝕜] (μ : Measure α) (f : α → 𝕜) :
    fugledeKadisonDet μ f = Real.exp (∫ x, Real.log ‖f x‖ ∂μ) := rfl

theorem fugledeKadisonDet_pos [Norm 𝕜] (μ : Measure α) (f : α → 𝕜) : 0 < fugledeKadisonDet μ f :=
  Real.exp_pos _

@[simp]
theorem fugledeKadisonDet_one [One 𝕜] [Norm 𝕜] [NormOneClass 𝕜] (μ : Measure α) :
    fugledeKadisonDet μ (1 : α → 𝕜) = 1 := by
  simp [fugledeKadisonDet]

section NormedAddCommGroup

variable [NormedAddCommGroup 𝕜]

/-- For a probability measure the trace is normalised, and `Δ(c) = ‖c‖` for a nonzero
constant `c`. -/
theorem fugledeKadisonDet_const [IsProbabilityMeasure μ] {c : 𝕜} (hc : c ≠ 0) :
    fugledeKadisonDet μ (fun _ => c) = ‖c‖ := by
  simp [fugledeKadisonDet, Real.exp_log (norm_pos_iff.2 hc)]

/-- **Multiplicativity** of the commutative determinant formula for an arbitrary measure:
`Δ(ab) = Δ(a) Δ(b)` for almost-everywhere nonzero functions with integrable log-norms. -/
theorem fugledeKadisonDet_mul [Mul 𝕜] [NormMulClass 𝕜] {a b : α → 𝕜}
    (ha : ∀ᵐ x ∂μ, a x ≠ 0) (hb : ∀ᵐ x ∂μ, b x ≠ 0)
    (hla : Integrable (fun x => Real.log ‖a x‖) μ)
    (hlb : Integrable (fun x => Real.log ‖b x‖) μ) :
    fugledeKadisonDet μ (a * b) = fugledeKadisonDet μ a * fugledeKadisonDet μ b := by
  rw [fugledeKadisonDet, fugledeKadisonDet, fugledeKadisonDet, ← Real.exp_add,
    ← integral_add hla hlb]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hax hbx
  rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hax) (norm_ne_zero_iff.2 hbx)]

/-- The integrated concavity inequality: `τ(log ‖g‖) ≤ τ(log ‖f‖) + δ⁻¹ ‖g − f‖₁` when
`‖f‖ ≥ δ > 0`. -/
theorem integral_log_norm_le {f g : α → 𝕜} {δ : ℝ} (hδ : 0 < δ) (hf : ∀ᵐ x ∂μ, δ ≤ ‖f x‖)
    (hg : ∀ᵐ x ∂μ, g x ≠ 0) (hlf : Integrable (fun x => Real.log ‖f x‖) μ)
    (hlg : Integrable (fun x => Real.log ‖g x‖) μ) (hgf : Integrable (fun x => g x - f x) μ) :
    ∫ x, Real.log ‖g x‖ ∂μ ≤ ∫ x, Real.log ‖f x‖ ∂μ + δ⁻¹ * ∫ x, ‖g x - f x‖ ∂μ := by
  rw [← integral_const_mul, ← integral_add hlf (hgf.norm.const_mul _)]
  exact integral_mono_ae hlg (hlf.add (hgf.norm.const_mul _))
    ((hf.and hg).mono fun x hx =>
      log_norm_le_log_norm_add_inv_mul_norm_sub hδ hx.1 (norm_pos_iff.2 hx.2))

/-- **Upper semicontinuity, quantitatively**: if `‖f‖ ≥ δ > 0`, then
`Δ(g) ≤ Δ(f) exp(δ⁻¹ ‖g − f‖₁)`. -/
theorem fugledeKadisonDet_le_mul_exp {f g : α → 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᵐ x ∂μ, δ ≤ ‖f x‖) (hg : ∀ᵐ x ∂μ, g x ≠ 0)
    (hlf : Integrable (fun x => Real.log ‖f x‖) μ) (hlg : Integrable (fun x => Real.log ‖g x‖) μ)
    (hgf : Integrable (fun x => g x - f x) μ) :
    fugledeKadisonDet μ g ≤ fugledeKadisonDet μ f * Real.exp (δ⁻¹ * ∫ x, ‖g x - f x‖ ∂μ) := by
  rw [fugledeKadisonDet, fugledeKadisonDet, ← Real.exp_add]
  exact Real.exp_le_exp.2 (integral_log_norm_le hδ hf hg hlf hlg hgf)

/-- **Upper semicontinuity** of the Fuglede–Kadison determinant for the `L¹` (trace) norm at a
function `f` bounded away from `0`: if `‖gᵢ − f‖₁ → 0`, then eventually `Δ(gᵢ) < Δ(f) + ε`. -/
theorem eventually_fugledeKadisonDet_lt {l : Filter ι} {f : α → 𝕜} {g : ι → α → 𝕜} {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ᵐ x ∂μ, δ ≤ ‖f x‖) (hlf : Integrable (fun x => Real.log ‖f x‖) μ)
    (hg : ∀ i, ∀ᵐ x ∂μ, g i x ≠ 0) (hlg : ∀ i, Integrable (fun x => Real.log ‖g i x‖) μ)
    (hgf : ∀ i, Integrable (fun x => g i x - f x) μ)
    (hlim : Tendsto (fun i => ∫ x, ‖g i x - f x‖ ∂μ) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, fugledeKadisonDet μ (g i) < fugledeKadisonDet μ f + ε := by
  have h : Tendsto (fun i => fugledeKadisonDet μ f * Real.exp (δ⁻¹ * ∫ x, ‖g i x - f x‖ ∂μ)) l
      (𝓝 (fugledeKadisonDet μ f)) := by
    simpa using
      ((Real.continuous_exp.tendsto _).comp (hlim.const_mul δ⁻¹)).const_mul
        (fugledeKadisonDet μ f)
  filter_upwards [h.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))] with i hi
  exact (fugledeKadisonDet_le_mul_exp hδ hf (hg i) hlf (hlg i) (hgf i)).trans_lt hi

/-! ### Invertible elements of `L^∞(μ)` -/

/-- For a finite measure, an essentially bounded `f` with `‖f‖ ≥ δ > 0` almost everywhere has an
integrable `log ‖f‖`. -/
theorem integrable_log_norm_of_memLp_top [IsFiniteMeasure μ] {f : α → 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᵐ x ∂μ, δ ≤ ‖f x‖) (hfm : MemLp f ⊤ μ) :
    Integrable (fun x => Real.log ‖f x‖) μ := by
  set C := (eLpNorm f ⊤ μ).toReal
  refine (integrable_const (C + |Real.log δ|)).mono'
    (Real.measurable_log.comp_aemeasurable
      hfm.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hf, ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx hCx
  have hCx' : ‖f x‖ ≤ C := by
    rw [← eLpNorm_exponent_top hfm.aestronglyMeasurable, ← ofReal_norm] at hCx
    exact (ENNReal.ofReal_le_iff_le_toReal hfm.eLpNorm_ne_top).1 hCx
  have hpos := hδ.trans_le hx
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [Real.log_le_log hδ hx, neg_abs_le (Real.log δ)]
  · linarith [Real.log_le_sub_one_of_pos hpos, abs_nonneg (Real.log δ)]

/-- **Upper semicontinuity on `L^∞(μ)`** for a finite measure: if `f` and each `gᵢ` are
essentially bounded and bounded away from zero, and `‖gᵢ − f‖₁ → 0`, then eventually
`Δ(gᵢ) < Δ(f) + ε`. -/
theorem eventually_fugledeKadisonDet_lt_of_memLp_top [IsFiniteMeasure μ] {l : Filter ι}
    {f : α → 𝕜} {g : ι → α → 𝕜} {δ : ℝ} (hδ : 0 < δ) (hf : ∀ᵐ x ∂μ, δ ≤ ‖f x‖)
    (hfm : MemLp f ⊤ μ) (hg : ∀ i, ∃ δ > 0, ∀ᵐ x ∂μ, δ ≤ ‖g i x‖) (hgm : ∀ i, MemLp (g i) ⊤ μ)
    (hlim : Tendsto (fun i => ∫ x, ‖g i x - f x‖ ∂μ) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, fugledeKadisonDet μ (g i) < fugledeKadisonDet μ f + ε := by
  choose lowerBound lowerBound_pos lowerBound_le using hg
  exact eventually_fugledeKadisonDet_lt hδ hf (integrable_log_norm_of_memLp_top hδ hf hfm)
    (fun i => (lowerBound_le i).mono fun _ hx => norm_pos_iff.1 ((lowerBound_pos i).trans_le hx))
    (fun i => integrable_log_norm_of_memLp_top (lowerBound_pos i) (lowerBound_le i) (hgm i))
    (fun i => ((hgm i).integrable le_top).sub (hfm.integrable le_top)) hlim hε

/-! ### The determinant on `1 + L¹(μ)` -/

variable [One 𝕜] [NormOneClass 𝕜]

/-- On `1 + L¹(μ)`, for any measure: if `x` is integrable and `‖1 + x‖ ≥ δ > 0` almost
everywhere, then `log ‖1 + x‖` is integrable, being bounded by `(1 + δ⁻¹) ‖x‖`. -/
theorem integrable_log_norm_one_add {x : α → 𝕜} {δ : ℝ} (hδ : 0 < δ) (hx : Integrable x μ)
    (h : ∀ᵐ t ∂μ, δ ≤ ‖1 + x t‖) : Integrable (fun t => Real.log ‖1 + x t‖) μ := by
  refine (hx.norm.const_mul (1 + δ⁻¹)).mono'
    (Real.measurable_log.comp_aemeasurable
      (aestronglyMeasurable_const.add hx.1).norm.aemeasurable).aestronglyMeasurable
    (h.mono fun t ht => ?_)
  have hpos : 0 < ‖1 + x t‖ := hδ.trans_le ht
  have hup : Real.log ‖1 + x t‖ ≤ ‖x t‖ := by
    linarith [Real.log_le_sub_one_of_pos hpos, norm_add_le 1 (x t), norm_one (α := 𝕜)]
  have hlow : -Real.log ‖1 + x t‖ ≤ δ⁻¹ * ‖x t‖ := by
    have := log_norm_le_log_norm_add_inv_mul_norm_sub hδ ht (b := (1 : 𝕜)) (by simp)
    rw [norm_one, Real.log_one, sub_add_cancel_left, norm_neg] at this
    linarith
  have : 0 ≤ δ⁻¹ * ‖x t‖ := mul_nonneg (inv_nonneg.2 hδ.le) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [norm_nonneg (x t)]

/-- **Multiplicativity on `1 + L¹(μ)`**, for any measure, when the factors are bounded away
from zero: `Δ((1 + x)(1 + y)) = Δ(1 + x) Δ(1 + y)`. -/
theorem fugledeKadisonDet_one_add_mul [Mul 𝕜] [NormMulClass 𝕜]
    {x y : α → 𝕜} {δ : ℝ} (hδ : 0 < δ) (hx : Integrable x μ)
    (hy : Integrable y μ) (hx' : ∀ᵐ t ∂μ, δ ≤ ‖1 + x t‖) (hy' : ∀ᵐ t ∂μ, δ ≤ ‖1 + y t‖) :
    fugledeKadisonDet μ ((1 + x) * (1 + y)) =
      fugledeKadisonDet μ (1 + x) * fugledeKadisonDet μ (1 + y) :=
  fugledeKadisonDet_mul (hx'.mono fun _ ht => norm_pos_iff.1 (hδ.trans_le ht))
    (hy'.mono fun _ ht => norm_pos_iff.1 (hδ.trans_le ht))
    (integrable_log_norm_one_add hδ hx hx') (integrable_log_norm_one_add hδ hy hy')

/-- **Upper semicontinuity on `1 + L¹(μ)`**, for any measure: if `‖1 + x‖ ≥ δ > 0`, every
`1 + xᵢ` is bounded away from `0` and `‖xᵢ − x‖₁ → 0`, then eventually
`Δ(1 + xᵢ) < Δ(1 + x) + ε`. -/
theorem eventually_fugledeKadisonDet_one_add_lt {l : Filter ι} {x : α → 𝕜} {xs : ι → α → 𝕜}
    {δ : ℝ} (hδ : 0 < δ) (hx : Integrable x μ) (hx' : ∀ᵐ t ∂μ, δ ≤ ‖1 + x t‖)
    (hxs : ∀ i, Integrable (xs i) μ) (hxs' : ∀ i, ∃ δ > 0, ∀ᵐ t ∂μ, δ ≤ ‖1 + xs i t‖)
    (hlim : Tendsto (fun i => ∫ t, ‖xs i t - x t‖ ∂μ) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, fugledeKadisonDet μ (1 + xs i) < fugledeKadisonDet μ (1 + x) + ε := by
  choose lowerBound lowerBound_pos lowerBound_le using hxs'
  refine eventually_fugledeKadisonDet_lt hδ hx' (integrable_log_norm_one_add hδ hx hx')
    (fun i => (lowerBound_le i).mono fun _ ht => norm_pos_iff.1 ((lowerBound_pos i).trans_le ht))
    (fun i => integrable_log_norm_one_add (lowerBound_pos i) (hxs i) (lowerBound_le i))
    (fun i => ((hxs i).sub hx).congr (ae_of_all _ fun t => ?_)) ?_ hε
  · simp
  · simpa using hlim

end NormedAddCommGroup

/-! ### The determinant is not continuous for the `L¹` norm -/

/-- The function equal to `exp(−c)` on `s` and to `1` elsewhere has determinant
`exp(−c μ(s))`. -/
theorem fugledeKadisonDet_one_add_indicator {s : Set α} (hs : MeasurableSet s) (c : ℝ) :
    fugledeKadisonDet μ (1 + s.indicator fun _ => Real.exp (-c) - 1) =
      Real.exp (-(c * μ.real s)) := by
  have h : (fun x => Real.log ‖(1 + s.indicator (fun _ => Real.exp (-c) - 1)) x‖) =
      s.indicator (fun _ => -c) := by
    simpa [Function.comp_def, abs_of_pos (Real.exp_pos (-c))] using
      (Set.comp_indicator_const (s := s) (Real.exp (-c) - 1)
        (fun y : ℝ => Real.log ‖1 + y‖) (by simp))
  rw [fugledeKadisonDet, h, integral_indicator_const _ hs, smul_eq_mul]
  ring_nf

/-- For `c ≥ 0`, the function equal to `exp(−c)` on `s` and to `1` elsewhere is at `L¹`
distance `μ(s) (1 − exp(−c))` from `1`. -/
theorem integral_norm_one_add_indicator_sub_one {s : Set α} (hs : MeasurableSet s) {c : ℝ}
    (hc : 0 ≤ c) :
    ∫ x, ‖(1 + s.indicator fun _ => Real.exp (-c) - 1) x - 1‖ ∂μ =
      μ.real s * (1 - Real.exp (-c)) := by
  have hle : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hc)
  have h : (fun x => ‖(1 + s.indicator (fun _ => Real.exp (-c) - 1)) x - 1‖) =
      s.indicator (fun _ => 1 - Real.exp (-c)) := by
    simpa [Function.comp_def, abs_of_nonpos (sub_nonpos.2 hle)] using
      (Set.comp_indicator_const (s := s) (Real.exp (-c) - 1)
        (fun y : ℝ => ‖(1 + y) - 1‖) (by simp))
  rw [h, integral_indicator_const _ hs, smul_eq_mul]

/-- **The Fuglede–Kadison determinant is not continuous for the `L¹` (trace) norm.** If the
measurable sets `sᵢ` have positive finite measure tending to `0`, there are invertible elements
`aᵢ` of `L^∞(μ)` (namely `exp(−1/μ(sᵢ))` on `sᵢ` and `1` elsewhere) with `‖aᵢ − 1‖₁ → 0`, while
`Δ(aᵢ) = e⁻¹` does not tend to `Δ(1) = 1`. -/
theorem exists_not_tendsto_fugledeKadisonDet {l : Filter ι}
    [l.NeBot] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (hpos : ∀ i, 0 < μ.real (s i))
    (hlim : Tendsto (fun i => μ.real (s i)) l (𝓝 0)) :
    ∃ a : ι → α → ℝ, (∀ i, ∃ δ > 0, ∀ x, δ ≤ a i x ∧ a i x ≤ 1) ∧
      (∀ i, MemLp (a i) ⊤ μ) ∧ (∀ i, Integrable (fun x => a i x - 1) μ) ∧
      Tendsto (fun i => ∫ x, ‖a i x - 1‖ ∂μ) l (𝓝 0) ∧
      (∀ i, fugledeKadisonDet μ (a i) = Real.exp (-1)) ∧
      ¬Tendsto (fun i => fugledeKadisonDet μ (a i)) l (𝓝 (fugledeKadisonDet μ (1 : α → ℝ))) := by
  set c : ι → ℝ := fun i => (μ.real (s i))⁻¹
  have hc : ∀ i, 0 ≤ c i := fun i => inv_nonneg.2 (hpos i).le
  have hdet : ∀ i, fugledeKadisonDet μ (1 + (s i).indicator fun _ => Real.exp (-c i) - 1) =
      Real.exp (-1) := fun i => by
    rw [fugledeKadisonDet_one_add_indicator (hs i), inv_mul_cancel₀ (hpos i).ne']
  let a : ι → α → ℝ := fun i => 1 + (s i).indicator (fun _ => Real.exp (-c i) - 1)
  have hbound (i : ι) : ∃ δ > 0, ∀ x, δ ≤ a i x ∧ a i x ≤ 1 := by
    refine ⟨Real.exp (-c i), Real.exp_pos _, fun x => ?_⟩
    have h1 : Real.exp (-c i) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hc i))
    by_cases hx : x ∈ s i <;> simp [a, hx, h1]
  have hmem (i : ι) : MemLp (a i) ⊤ μ := by
    have hm : Measurable (a i) := measurable_const.add (measurable_const.indicator (hs i))
    obtain ⟨δ, hδ, hb⟩ := hbound i
    refine memLp_top_of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hδ.le.trans (hb x).1)]
    exact (hb x).2
  have hint (i : ι) : Integrable (fun x => a i x - 1) μ := by
    have hfinite : μ (s i) ≠ ⊤ := fun htop =>
      (hpos i).ne' (by rw [measureReal_def, htop, ENNReal.toReal_top])
    have hind : Integrable ((s i).indicator (fun _ => Real.exp (-c i) - 1)) μ :=
      (integrableOn_const hfinite).integrable_indicator (hs i)
    simpa [a, Pi.add_apply] using hind
  refine ⟨a, hbound, hmem, hint, ?_, hdet, ?_⟩
  · refine squeeze_zero (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_) hlim
    rw [integral_norm_one_add_indicator_sub_one (hs i) (hc i)]
    exact mul_le_of_le_one_right (hpos i).le (by linarith [Real.exp_pos (-c i)])
  · intro h
    rw [fugledeKadisonDet_one, show (fun i => fugledeKadisonDet μ _) = fun _ => Real.exp (-1)
      from funext hdet] at h
    have := tendsto_nhds_unique tendsto_const_nhds h
    simp at this

/-- **The example on `L^∞[0, 1]`**: with `aₙ = exp(−(n + 1))` on `[0, 1/(n + 1)]` and `1` on the
rest of `[0, 1]`, `‖aₙ − 1‖₁ → 0` while `Δ(aₙ) = e⁻¹ ≠ 1 = Δ(1)`. -/
theorem exists_not_tendsto_fugledeKadisonDet_Icc :
    ∃ a : ℕ → ℝ → ℝ, (∀ n, ∃ δ > 0, ∀ x, δ ≤ a n x ∧ a n x ≤ 1) ∧
      (∀ n, MemLp (a n) ⊤ (volume.restrict (Icc (0 : ℝ) 1))) ∧
      (∀ n, Integrable (fun x => a n x - 1) (volume.restrict (Icc (0 : ℝ) 1))) ∧
      Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, ‖a n x - 1‖) atTop (𝓝 0) ∧
      (∀ n, fugledeKadisonDet (volume.restrict (Icc 0 1)) (a n) = Real.exp (-1)) ∧
      ¬Tendsto (fun n => fugledeKadisonDet (volume.restrict (Icc 0 1)) (a n)) atTop
        (𝓝 (fugledeKadisonDet (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ → ℝ))) := by
  have hmeas : ∀ n : ℕ, (volume.restrict (Icc (0 : ℝ) 1)).real (Icc 0 (1 / (n + 1))) =
      1 / (n + 1) := fun n => by
    have h1 : (1 / (n + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_self,
      min_eq_left h1, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  exact exists_not_tendsto_fugledeKadisonDet
    (fun n => measurableSet_Icc) (fun n => by rw [hmeas]; positivity)
    (by simpa only [hmeas] using tendsto_one_div_add_atTop_nhds_zero_nat)

end MeasureTheory
