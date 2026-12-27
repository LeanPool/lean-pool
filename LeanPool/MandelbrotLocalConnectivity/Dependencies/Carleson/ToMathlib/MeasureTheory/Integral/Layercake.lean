/-
Copyright (c) 2022 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
-/
-- Adapted from the Carleson project via Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
--   `lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite'`,
--   `lintegral_comp_eq_lintegral_meas_le_mul_of_measurable'`
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.Carleson.ToMathlib.Distribution
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.Carleson.ToMathlib.MeasureTheory.Function.SimpleFunc
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.Carleson.ToMathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The layer cake formula / Cavalieri's principle / tail probability formula

In this file we prove the following layer cake formula.

Consider a non-negative measurable function `f` on a measure space. Apply pointwise
to it an increasing absolutely continuous function `G : ℝ≥0 → ℝ≥0` vanishing at the origin, with
derivative `G' = g` on the positive real line (in other words, `G` a primitive of a non-negative
locally integrable function `g` on the positive real line). Then the integral of the result,
`∫ G ∘ f`, can be written as the integral over the positive real line of the "tail measures" of `f`
(i.e., a function giving the measures of the sets on which `f` exceeds different positive real
values) weighted by `g`. In probability theory contexts, the "tail measures" could be referred to
as "tail probabilities" of the random variable `f`, or as values of the "complementary cumulative
distribution function" of the random variable `f`. The terminology "tail probability formula" is
therefore occasionally used for the layer cake formula (or a standard application of it).

The essence of the (mathematical) proof is Fubini's theorem.

We also give the most common application of the layer cake formula -
a representation of the integral of a nonnegative function f:
∫ f(ω) ∂μ(ω) = ∫ μ {ω | f(ω) ≥ t} dt

Variants of the formulas with measures of sets of the form {ω | f(ω) > t} instead of {ω | f(ω) ≥ t}
are also included.

## Main results

* `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul`
  and `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`:
  The general layer cake formulas with Lebesgue integrals, written in terms of measures of
  sets of the forms {ω | t ≤ f(ω)} and {ω | t < f(ω)}, respectively.
* `MeasureTheory.lintegral_eq_lintegral_meas_le` and
  `MeasureTheory.lintegral_eq_lintegral_meas_lt`:
  The most common special cases of the layer cake formulas, stating that for a nonnegative
  function f we have ∫ f(ω) ∂μ(ω) = ∫ μ {ω | f(ω) ≥ t} dt and
  ∫ f(ω) ∂μ(ω) = ∫ μ {ω | f(ω) > t} dt, respectively.
* `Integrable.integral_eq_integral_meas_lt`:
  A Bochner integral version of the most common special case of the layer cake formulas, stating
  that for an integrable and a.e.-nonnegative function f we have
  ∫ f(ω) ∂μ(ω) = ∫ μ {ω | f(ω) > t} dt.

## See also

Another common application, a representation of the integral of a real power of a nonnegative
function, is given in `Mathlib/Analysis/SpecialFunctions/Pow/Integral.lean`.

## Tags

layer cake representation, Cavalieri's principle, tail probability formula
-/

/-
Upstreaming status: This ports the corresponding mathlib file to use `ℝ≥0` and integrals over `ℝ≥0`
instead of `ℝ≥0∞` and integrals over `ℝ≥0∞`. TODO: check if both of these changes are desirable for
the mathlib version
-/

public section

noncomputable section

open scoped ENNReal MeasureTheory Topology

open Set MeasureTheory Filter Measure

namespace MeasureTheory

/-
section

variable {α R : Type*} [MeasurableSpace α] (μ : Measure α) [LinearOrder R]

theorem countable_meas_le_ne_meas_lt (g : α → R) :
    {t : R | μ {a : α | t ≤ g a} ≠ μ {a : α | t < g a}}.Countable := by
  -- the target set is contained in the set of points where the function `t ↦ μ {a : α | t ≤ g a}`
  -- jumps down on the right of `t`. This jump set is countable for any function.
  let F : R → ℝ≥0∞ := fun t ↦ μ {a : α | t ≤ g a}
  apply (countable_image_gt_image_Ioi F).mono
  intro t ht
  have : μ {a | t < g a} < μ {a | t ≤ g a} :=
    lt_of_le_of_ne (measure_mono (fun a ha ↦ le_of_lt ha)) (Ne.symm ht)
  exact ⟨μ {a | t < g a}, this, fun s hs ↦ measure_mono (fun a ha ↦ hs.trans_le ha)⟩

theorem meas_le_ae_eq_meas_lt {R : Type*} [LinearOrder R] [MeasurableSpace R]
    (ν : Measure R) [NoAtoms ν] (g : α → R) :
    (fun t => μ {a : α | t ≤ g a}) =ᵐ[ν] fun t => μ {a : α | t < g a} :=
  Set.Countable.measure_zero (countable_meas_le_ne_meas_lt μ g) _

end
-/

/-! ### Layercake formula -/


section Layercake

variable {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞} {g : ℝ≥0∞ → ℝ≥0∞}

/-- The layer cake formula / **Cavalieri's principle** / tail probability formula:

Let `f` be a non-negative measurable function on a measure space. Let `G` be an
increasing absolutely continuous function on the positive real line, vanishing at the origin,
with derivative `G' = g`. Then the integral of the composition `G ∘ f` can be written as
the integral over the positive real line of the "tail measures" `μ {ω | f(ω) > t}` of `f`
weighted by `g`.

Roughly speaking, the statement is: `∫⁻ (G ∘ f) ∂μ = ∫⁻ t in 0..∞, g(t) * μ {ω | f(ω) > t}`.

See `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul` for a version with sets of the form
`{ω | f(ω) ≥ t}` instead. -/
theorem lintegral_comp_eq_lintegral_distribution_mul (μ : Measure α)
    (f_mble : Measurable f) (g_mble : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in (Iio (f ω)), g t) ∂μ =
      ∫⁻ t, distribution f t μ * g t := by
  revert f
  apply Measurable.ennreal_induction'
  · apply SimpleFunc.induction
    · intro c s hs
      simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, piecewise_eq_indicator]
      simp_rw [distribution_indicator_const, ← indicator_mul_left]
      rw [lintegral_indicator measurableSet_Iio, eNorm_eq_self,
        lintegral_const_mul'' _ g_mble.restrict]
      calc _
        _ = ∫⁻ (ω : α) in s, (∫⁻ (t : ℝ≥0∞) in Iio c, g t) ∂μ := by
          rw [← lintegral_indicator hs]
          congr with ω
          unfold indicator
          split_ifs with hω
          · simp
          · simp
      rw [lintegral_const, mul_comm]
      simp
    · intro f F disjoint hf hF
      simp only [FunLike.coe_add, Pi.add_apply]
      calc _
        _ = ∫⁻ (ω : α), (∫⁻ t in Iio (f ω), g t) + (∫⁻ t in Iio (F ω), g t) ∂μ := by
          congr with ω
          by_cases hω : ω ∉ Function.support f
          · simp only [Function.mem_support, ne_eq, Decidable.not_not] at hω
            rw [hω]
            simp
          by_cases hω' : ω ∉ Function.support F
          · simp only [Function.mem_support, ne_eq, Decidable.not_not] at hω'
            rw [hω']
            simp
          contrapose! disjoint
          rw [@not_disjoint_iff]
          push Not at hω hω'
          use ω
        _ = ∫⁻ (t : ℝ≥0∞), (distribution (⇑f) t μ + distribution (⇑F) t μ) * g t := by
          simp_rw [add_mul]
          rw [lintegral_add_left, lintegral_add_left' (by fun_prop)]
          · congr
          --TODO: maybe this can be done by fun_prop once `SimpleFunc.measurable_comp'` is tagged?
          apply SimpleFunc.measurable_comp' (g := fun y ↦ ∫⁻ (t : ℝ≥0∞) in Iio y, g t)
        _ = ∫⁻ (t : ℝ≥0∞), distribution (⇑f + ⇑F) t μ * g t := by
          congr with t
          congr
          rw [distribution_add disjoint (by fun_prop)]
  · intro fs hfs h
    have {ω : α} : ∫⁻ (t : ℝ≥0∞) in Iio ((fun x ↦ ⨆ n, (fs n) x) ω), g t =
        ⨆ n, ∫⁻ (t : ℝ≥0∞) in Iio ((fs n) ω), g t := by
      rw [← iUnion_Iio_eq_Iio_iSup, setLIntegral_iUnion_of_directed]
      intro n m
      use max n m
      simp only [Iio_subset_Iio_iff]
      constructor
      · apply hfs
        exact le_max_left n m
      · apply hfs
        exact le_max_right n m
    simp_rw [this]
    have {t : ℝ≥0∞} : distribution (fun a ↦ (⨆ n, fs n a)) t μ * g t = ⨆ n, distribution (fs n)
        t μ * g t := by
      rw [← ENNReal.iSup_mul]
      congr
      unfold distribution
      simp only [eNorm_eq_self]
      rw [← Directed.measure_iUnion]
      · congr 1
        ext ω
        rw [mem_iUnion, mem_ofPred_eq, lt_iSup_iff]
        rfl
      · intro n m
        use max n m
        simp only [ofPred_subset_ofPred]
        constructor <;>
        · intro ω hω
          apply hω.trans_le (hfs _ _)
          simp
    simp_rw [this]
    rw [lintegral_iSup', lintegral_iSup']
    · congr with n
      exact h n
    · intro n
      fun_prop
    · filter_upwards [] with t
      intro n m hmn
      dsimp only
      gcongr
      filter_upwards [] with ω
      simp only [eNorm_eq_self]
      apply hfs hmn
    · intro n
      --TODO: maybe this can be done by fun_prop once `SimpleFunc.measurable_comp'` is tagged?
      apply Measurable.aemeasurable
      apply SimpleFunc.measurable_comp' (g := fun y ↦ ∫⁻ (t : ℝ≥0∞) in Iio y, g t)
    · filter_upwards [] with t
      intro n m hmn
      dsimp only
      gcongr
      apply hfs hmn

theorem lintegral_comp_eq_lintegral_distribution_mul' (μ : Measure α)
    (f_mble : AEMeasurable f μ) (g_mble : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in (Iio (f ω)), g t) ∂μ =
      ∫⁻ t, distribution f t μ * g t := by
  rcases f_mble with ⟨fF, hF, f_eq_F⟩
  convert lintegral_comp_eq_lintegral_distribution_mul μ hF g_mble using 1
  · apply lintegral_congr_ae
    filter_upwards [f_eq_F] with ω hω
    congr
  · congr with t
    congr 1
    apply distribution_congr_ae f_eq_F

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula:

For a nonnegative function `f` on a measure space, the Lebesgue integral of `f` can
be written (roughly speaking) as: `∫⁻ f ∂μ = ∫⁻ t in 0..∞, μ {ω | f(ω) ≥ t}`.

See `MeasureTheory.lintegral_eq_lintegral_meas_lt` for a version with sets of the form
`{ω | f(ω) > t}` instead. -/
theorem lintegral_eq_lintegral_distribution (μ : Measure α)
    (f_mble : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ t, distribution f t μ := by
  have key :=
    lintegral_comp_eq_lintegral_distribution_mul' μ f_mble (aemeasurable_const (b := 1))
  simp_rw [mul_one] at key
  rw [← key]
  congr with ω
  rw [setLIntegral_const, ENNReal.volume_Iio, one_mul]

end Layercake

section LayercakeLE

variable {α : Type*} [MeasurableSpace α]
variable {f : α → ℝ≥0∞} {g : ℝ≥0∞ → ℝ≥0∞}

/-- The layer cake formula / Cavalieri's principle / tail probability formula:

Let `f` be a non-negative measurable function on a measure space. Let `G` be an
increasing absolutely continuous function on the positive real line, vanishing at the origin,
with derivative `G' = g`. Then the integral of the composition `G ∘ f` can be written as
the integral over the positive real line of the "tail measures" `μ {ω | f(ω) ≥ t}` of `f`
weighted by `g`.

Roughly speaking, the statement is: `∫⁻ (G ∘ f) ∂μ = ∫⁻ t in 0..∞, g(t) * μ {ω | f(ω) ≥ t}`.

See `lintegral_comp_eq_lintegral_distribution_mul` for a version with sets of the form `{ω | f(ω)
> t}`
instead. -/
--#check lintegral_comp_eq_lintegral_distribution_mul'
theorem lintegral_comp_eq_lintegral_meas_le_mul' (μ : Measure α)
    (f_mble : AEMeasurable f μ) (g_mble : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in Set.Iio (f ω), g t) ∂μ =
      ∫⁻ t, μ {a : α | t ≤ f a} * g t := by
  rw [lintegral_comp_eq_lintegral_distribution_mul' μ f_mble g_mble]
  unfold distribution
  simp only [eNorm_eq_self]
  apply lintegral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ volume f]
    with t ht
  rw [ht]

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula:

For a nonnegative function `f` on a measure space, the Lebesgue integral of `f` can
be written (roughly speaking) as: `∫⁻ f ∂μ = ∫⁻ t in 0..∞, μ {ω | f(ω) > t}`.

See `lintegral_eq_lintegral_meas_le` for a version with sets of the form `{ω | f(ω) ≥ t}`
instead. -/
theorem lintegral_eq_lintegral_meas_le' (μ : Measure α)
    (f_mble : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ t, μ {a : α | t ≤ f a} := by
  rw [lintegral_eq_lintegral_distribution μ f_mble]
  unfold distribution
  simp only [eNorm_eq_self]
  apply lintegral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ volume f]
    with t ht
  rw [ht]

end LayercakeLE

end MeasureTheory
