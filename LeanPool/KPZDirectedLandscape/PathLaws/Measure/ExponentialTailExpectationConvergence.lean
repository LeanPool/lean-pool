/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ExponentialTailMoment
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Exponential tail expectation convergence -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PathLaws

/-- DOV L:Sn-tight, E:super-exp: an exponential tail gives a finite real
exponential moment at each rate below the decay rate. This uses
`lintegral_exp_lt_top_of_exponential_tail`. -/
theorem integrable_exp_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (K d r : ℝ)
    (hK : 0 ≤ K) (hr : 0 < r) (hrd : r < d)
    (htail : ∀ t > 0, μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    Integrable (fun ω => Real.exp (r * X ω)) μ := by
  -- The accepted layer-cake estimate gives a finite nonnegative lower integral.
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_const.mul hX).exp.aestronglyMeasurable)
    (ae_of_all _ fun ω => (Real.exp_pos _).le)).mp
  exact (lintegral_exp_lt_top_of_exponential_tail μ X hX hX0 K d r hK hr hrd htail).ne

/-- DOV L:Sn-tight, E:super-exp: almost sure convergence to zero makes every
strictly positive tail probability tend to zero, by dominated convergence of
indicators (`tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure`). -/
theorem tendsto_measure_gt_zero_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => μ {ω | t < X n ω}) atTop (𝓝 0) := by
  -- The indicators are eventually zero at every point of convergence.
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := μ) (A := ∅) (As := fun n => {ω | t < X n ω}) atTop
    MeasurableSet.empty (fun n => measurableSet_lt measurable_const (hX n)) (by
      filter_upwards [hlim] with ω hω
      have he : ∀ᶠ n in atTop, X n ω < t := hω.eventually (Iio_mem_nhds ht)
      filter_upwards [he] with n hn
      simp only [notMem_empty, iff_false]
      exact not_lt_of_ge hn.le)
  simpa only [measure_empty] using h


private theorem tail_integrals_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0))
    (K d r : ℝ) (hK : 0 ≤ K) (hrd : r < d)
    (htail : ∀ n t, 0 < t → μ {ω | t < X n ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    Tendsto (fun n => ∫⁻ t in Ioi (0 : ℝ),
      μ {ω | t < X n ω} * ENNReal.ofReal (r * Real.exp (r * t))) atTop (𝓝 0) := by
  -- Dominated convergence on layer-cake tails is the uniform-integrability step.
  have h := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n t => μ {ω | t < X n ω} * ENNReal.ofReal (r * Real.exp (r * t)))
    (f := fun _ => 0)
    (fun t => ENNReal.ofReal (K * r * Real.exp (-(d - r) * t)))
    (fun n => by
      have hm : Measurable (fun t : ℝ => μ {ω | t < X n ω}) :=
        Antitone.measurable (fun _ _ hab => measure_mono (fun _ h => lt_of_le_of_lt hab h))
      exact hm.mul (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.mul
        measurable_id).exp))))
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        μ {ω | t < X n ω} * ENNReal.ofReal (r * Real.exp (r * t)) ≤
            ENNReal.ofReal (K * Real.exp (-d * t)) * ENNReal.ofReal (r * Real.exp (r * t)) :=
          mul_le_mul' (htail n t ht) le_rfl
        _ = ENNReal.ofReal (K * r * Real.exp (-(d - r) * t)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hK (Real.exp_nonneg _))]
          congr 1
          rw [show K * Real.exp (-d * t) * (r * Real.exp (r * t)) =
            K * r * (Real.exp (-d * t) * Real.exp (r * t)) by ring, ← Real.exp_add]
          congr 2
          ring)
    (by
      have hf := exponential_tail_layercake_bound_lt_top (K := K) hrd
      exact (lt_of_le_of_lt (le_add_self) hf).ne)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htend := tendsto_measure_gt_zero_of_ae_tendsto μ X hX hlim t ht
      simpa only [zero_mul, Function.comp_def] using (ENNReal.continuous_mul_const
        ENNReal.ofReal_ne_top).continuousAt.tendsto.comp htend)
  simpa only [lintegral_zero] using h


/-- DOV L:Sn-tight, E:super-exp: uniformly exponentially bounded tails and
almost sure convergence to zero give finite exponential expectations converging
to one. The accepted `lintegral_exp_lt_top_of_exponential_tail` supplies
finiteness. In the compact-sheet application, `X n` is the 3/2 power of the
compact norm of the coupled difference; the coupling and sharp tails are supplied
by later adapters. A union bound and the triangle inequality can derive difference
tails from those of the two compact norms. -/
theorem tendsto_integral_exp_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hX0 : ∀ n ω, 0 ≤ X n ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0))
    (K d r : ℝ) (hK : 0 ≤ K) (hr : 0 < r) (hrd : r < d)
    (htail : ∀ n t, 0 < t → μ {ω | t < X n ω} ≤ ENNReal.ofReal (K * Real.exp (-d * t))) :
    (∀ n, Integrable (fun ω => Real.exp (r * X n ω)) μ) ∧
    Tendsto (fun n => ∫ ω, Real.exp (r * X n ω) ∂μ) atTop (𝓝 1) := by
  constructor
  · intro n
    exact integrable_exp_of_exponential_tail μ (X n) (hX n) (hX0 n) K d r hK hr hrd (htail n)
  · -- Compute the exponential primitive in the layer-cake identity.
    let g (t : ℝ) := r * Real.exp (r * t)
    have hg : Continuous g := by unfold g; fun_prop
    have hgn (t : ℝ) : 0 ≤ g t := mul_nonneg hr.le (Real.exp_nonneg _)
    have hprimitive (t : ℝ) : (∫ s in 0..t, g s) = Real.exp (r * t) - 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Real.exp (r * s)) (f' := g)
        (a := 0) (b := t) (fun s _ => by
          simpa only [g, mul_one, Function.comp_def, id_eq, mul_comm] using
            (Real.hasDerivAt_exp (r * s)).comp s ((hasDerivAt_id s).const_mul r))
        (hg.intervalIntegrable 0 t)
      simpa using h
    -- The lower integral is one plus the layer-cake tail integral.
    have hcake (n : ℕ) :
        (∫⁻ ω, ENNReal.ofReal (Real.exp (r * X n ω)) ∂μ) =
          1 + ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < X n ω} * ENNReal.ofReal (g t) := by
      have hc := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ (hX0 n))
        (hX n).aemeasurable (fun t _ => hg.intervalIntegrable 0 t) (ae_of_all _ hgn)
      simp_rw [hprimitive] at hc
      have hs (ω : Ω) : ENNReal.ofReal (Real.exp (r * X n ω)) =
          1 + ENNReal.ofReal (Real.exp (r * X n ω) - 1) := by
        have hge : 1 ≤ Real.exp (r * X n ω) := Real.one_le_exp (mul_nonneg hr.le (hX0 n ω))
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hge)]
        congr 1
        ring
      simp_rw [hs]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hc]
    -- Domination of the tail integrals yields convergence of lower integrals.
    have ht := tail_integrals_tendsto_zero μ X hX hlim K d r hK hrd htail
    have hl : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X n ω)) ∂μ)
        atTop (𝓝 1) := by
      have ht1 := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add ht
      simp only [add_zero] at ht1
      convert ht1 using 1
      funext n
      exact hcake n
    -- Convert the finite nonnegative lower integrals back to real integrals.
    have hc := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hl
    simp only [Function.comp_def, ENNReal.toReal_one] at hc
    convert hc using 1
    funext n
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      ((measurable_const.mul (hX n)).exp.aestronglyMeasurable)

end PathLaws
