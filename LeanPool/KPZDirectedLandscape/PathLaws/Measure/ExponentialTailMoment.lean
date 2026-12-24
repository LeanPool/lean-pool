/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Exponential tail moment -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws

/-- The exponential-moment bound derived by layer cake from the tail
estimate used in DOV Lemma L:Sn-tight. The nonnegative input already
includes the stretched-exponential power. -/
private theorem lintegral_exp_le_of_exponential_tail_core {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (K d rate : ℝ)
    (hK : 0 ≤ K) (hrate : 0 < rate)
    (htail : ∀ t > 0, μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * X ω)) ∂μ) ≤
      1 + ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K * rate * Real.exp (-(d - rate) * t)) := by
  let g (t : ℝ) := rate * Real.exp (rate * t)
  -- Continuity gives the interval integrability required by layer cake.
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (t : ℝ) : 0 ≤ g t := mul_nonneg hrate.le (Real.exp_nonneg _)
  -- Integrating the derivative of the exponential gives the layer-cake primitive.
  have hprimitive (t : ℝ) : (∫ s in 0..t, g s) = Real.exp (rate * t) - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Real.exp (rate * s)) (f' := g)
      (a := 0) (b := t) (fun s _ => by
        simpa only [g, mul_one, Function.comp_def, id_eq, mul_comm] using
          (Real.hasDerivAt_exp (rate * s)).comp s ((hasDerivAt_id s).const_mul rate))
      (hg.intervalIntegrable 0 t)
    simpa using h
  -- Apply layer cake to the exponential minus its value at zero.
  have hcake := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ hX0)
    hX.aemeasurable (fun t _ => hg.intervalIntegrable 0 t) (ae_of_all _ hgn)
  simp_rw [hprimitive] at hcake
  -- Split off the constant one; its integral is one because μ is a probability measure.
  have hsplit (ω : Ω) : ENNReal.ofReal (Real.exp (rate * X ω)) =
      1 + ENNReal.ofReal (Real.exp (rate * X ω) - 1) := by
    have hge : 1 ≤ Real.exp (rate * X ω) := Real.one_le_exp (mul_nonneg hrate.le (hX0 ω))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hge)]
    congr 1
    ring
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hcake]
  -- Apply the tail hypothesis pointwise and combine the two exponential factors.
  refine add_le_add le_rfl (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  calc
    μ {ω | t < X ω} * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal (K * Real.exp (-d * t)) * ENNReal.ofReal (g t) :=
      mul_le_mul' (htail t ht) le_rfl
    _ = ENNReal.ofReal (K * rate * Real.exp (-(d - rate) * t)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hK (Real.exp_nonneg _))]
      congr 1
      dsimp [g]
      rw [show K * Real.exp (-d * t) * (rate * Real.exp (rate * t)) =
        K * rate * (Real.exp (-d * t) * Real.exp (rate * t)) by ring, ← Real.exp_add]
      congr 2
      ring

/-- DOV Lemma L:Sn-tight: the positive moment rate below the tail decay rate
makes the layer-cake majorant integrable on the positive half-line. -/
theorem exponential_tail_layercake_integrableOn {K d rate : ℝ}
    (hld : rate < d) :
    IntegrableOn (fun t : ℝ => K * rate * Real.exp (-(d - rate) * t)) (Ioi 0) := by
  -- The strict rate gap is the positive exponential decay parameter.
  exact (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hld)).const_mul (K * rate)

/-- DOV Lemma L:Sn-tight: integrability from the positive rate gap makes the
right-hand layer-cake bound finite. -/
theorem exponential_tail_layercake_bound_lt_top {K d rate : ℝ}
    (hld : rate < d) :
    (1 + ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (K * rate * Real.exp (-(d - rate) * t))) < ∞ := by
  -- Integrability of the majorant makes its lower integral finite.
  have hi : IntegrableOn (fun t : ℝ => K * rate * Real.exp (-(d - rate) * t)) (Ioi 0) :=
    exponential_tail_layercake_integrableOn hld
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, Integrable.lintegral_lt_top hi⟩

private theorem exponential_tail_upper_and_bound_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (K d rate : ℝ)
    (hK : 0 ≤ K) (hrate : 0 < rate) (hld : rate < d)
    (htail : ∀ t > 0, μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * X ω)) ∂μ) ≤
      1 + ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K * rate * Real.exp (-(d - rate) * t)) ∧
    (1 + ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (K * rate * Real.exp (-(d - rate) * t))) < ∞ := by
  constructor
  · exact lintegral_exp_le_of_exponential_tail_core μ X hX hX0 K d rate hK hrate htail
  · exact exponential_tail_layercake_bound_lt_top hld

/-- DOV Lemma L:Sn-tight: the exponential moment is bounded by its
layer-cake integral at every rate strictly below the tail decay rate. -/
theorem lintegral_exp_le_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (K d rate : ℝ)
    (hK : 0 ≤ K) (hrate : 0 < rate) (hld : rate < d)
    (htail : ∀ t > 0, μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * X ω)) ∂μ) ≤
      1 + ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K * rate * Real.exp (-(d - rate) * t)) := by
  -- The private conjunction uses the strict gap for finiteness and retains the layer-cake bound.
  exact (exponential_tail_upper_and_bound_finite
    μ X hX hX0 K d rate hK hrate hld htail).1

/-- DOV Lemma L:Sn-tight, final paragraph: under the given exponential tail
bound, the exponential moment itself is finite when its positive rate lies
strictly below the tail decay rate. This scalar estimate compares the moment
with the finite layer-cake majorant used in the uniform-integrability argument. -/
theorem lintegral_exp_lt_top_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (K d rate : ℝ)
    (hK : 0 ≤ K) (hrate : 0 < rate) (hld : rate < d)
    (htail : ∀ t > 0, μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * X ω)) ∂μ) < ∞ := by
  -- The conjunction records both the layer-cake estimate and finiteness of its bound.
  obtain ⟨hupper, hfinite⟩ := exponential_tail_upper_and_bound_finite
    μ X hX hX0 K d rate hK hrate hld htail
  exact hupper.trans_lt hfinite

end PathLaws
