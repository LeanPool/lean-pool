/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic

/-! # Gaussian ordered drift limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-- A Gaussian with linearly growing mean has sublinear fluctuations, by
`meas_ge_le_variance_div_sq` and `variance_id_gaussianReal`. -/
theorem gaussian_linear_separation (x a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 =>
      gaussianReal (x + a * (t : ℝ)) t {y | ε * (t : ℝ) ≤ |y - (x + a * (t : ℝ))|})
      atTop (𝓝 0) := by
  -- Chebyshev bounds the error by a constant times the reciprocal of time.
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hreal : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * (ε ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).mul_const ((ε ^ 2)⁻¹)
  have hb := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  -- Squeeze the probability between zero and that vanishing bound.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ≥0 => ENNReal.ofReal ((t : ℝ)⁻¹ * (ε ^ 2)⁻¹)) atTop (𝓝 0) by
      simpa [Function.comp_def] using hb)
  · exact Filter.Eventually.of_forall fun _ => zero_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht'
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht'
    have h := meas_ge_le_variance_div_sq
      (μ := gaussianReal (x + a * (t : ℝ)) t)
      (memLp_id_gaussianReal 2) (mul_pos hε htR)
    simp only [id_eq, integral_id_gaussianReal, variance_id_gaussianReal] at h
    convert h using 2
    field_simp


/-- For sufficiently large time `t`, the two points are strictly ordered if
each deviates from its center by less than `t` times one quarter of the drift
difference. This separation estimate supplies the type-A chamber limit in
Biane–Bougerol–O’Connell §5.2. -/
theorem eventually_order_of_linear_deviations (x₁ x₂ a₁ a₂ : ℝ) (ha : a₁ < a₂) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ y₁ y₂ : ℝ,
      |y₁ - (x₁ + a₁ * (t : ℝ))| < ((a₂ - a₁) / 4) * (t : ℝ) →
      |y₂ - (x₂ + a₂ * (t : ℝ))| < ((a₂ - a₁) / 4) * (t : ℝ) →
      y₁ < y₂ := by
  -- Eventually the linear drift gap dominates the fixed initial displacement.
  have hg : 0 < (a₂ - a₁) / 2 := by linarith
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlinear : Tendsto (fun t : ℝ≥0 => ((a₂ - a₁) / 2) * (t : ℝ))
      atTop atTop := (tendsto_const_mul_atTop_of_pos hg).2 ht
  filter_upwards [hlinear.eventually (eventually_gt_atTop (x₁ - x₂))] with t hgap
  intro y₁ y₂ h₁ h₂
  -- The two deviation bounds leave half the drift gap between the coordinates.
  have h₁' := (abs_lt.mp h₁).2
  have h₂' := (abs_lt.mp h₂).1
  nlinarith

/-- Independent Gaussian coordinates with strictly ordered linear drifts lie in
strict order with probability tending to one. This is the Gaussian chamber
limit used in Biane–Bougerol–O’Connell §5.2, obtained here using
`gaussian_linear_separation` and `measurePreserving_eval`. -/
theorem gaussian_ordered_drift_limit {n : ℕ} (x a : Fin n → ℝ) (ha : StrictMono a) :
    Tendsto (fun t : ℝ≥0 =>
      Measure.pi (fun i => gaussianReal (x i + a i * (t : ℝ)) t)
        {y | StrictMono y}) atTop (𝓝 1) := by
  classical
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let μ := fun (t : ℝ≥0) => Measure.pi (fun i => gaussianReal (x i + a i * (t : ℝ)) t)
  let bad := fun (p : P) => {y : Fin n → ℝ | y p.val.2 ≤ y p.val.1}
  -- Each reversed pair is controlled by the two scalar deviation probabilities.
  have hpair (p : P) : Tendsto (fun t => μ t (bad p)) atTop (𝓝 0) := by
    let ε : ℝ := (a p.val.2 - a p.val.1) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith [ha p.property]
    let err := fun (i : Fin n) (t : ℝ≥0) =>
      {z : ℝ | ε * (t : ℝ) ≤ |z - (x i + a i * (t : ℝ))|}
    have herr (i : Fin n) : Tendsto (fun (t : ℝ≥0) => gaussianReal (x i + a i * (t : ℝ)) t (err i
      t))
        atTop (𝓝 0) := gaussian_linear_separation (x i) (a i) hε
    have hsum := (herr p.val.1).add (herr p.val.2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun (t : ℝ≥0) =>
        gaussianReal (x p.val.1 + a p.val.1 * (t : ℝ)) t (err p.val.1 t) +
        gaussianReal (x p.val.2 + a p.val.2 * (t : ℝ)) t (err p.val.2 t)) atTop (𝓝 0) by
        simpa using hsum)
    · exact Filter.Eventually.of_forall fun _ => zero_le
    · filter_upwards [eventually_order_of_linear_deviations (x p.val.1) (x p.val.2)
          (a p.val.1) (a p.val.2) (ha p.property)] with t ht
      have hsub : bad p ⊆ (Function.eval p.val.1 ⁻¹' err p.val.1 t) ∪
          (Function.eval p.val.2 ⁻¹' err p.val.2 t) := by
        intro y hy
        simp only [mem_union, mem_preimage, err, mem_ofPred_eq]
        by_contra h
        push Not at h
        exact (not_lt_of_ge hy) (ht _ _ h.1 h.2)
      have hm (i : Fin n) : MeasurableSet (err i t) := by
        dsimp [err]
        exact measurableSet_le measurable_const ((continuous_abs.comp (continuous_id.sub
          continuous_const)).measurable)
      calc
        μ t (bad p) ≤ μ t ((Function.eval p.val.1 ⁻¹' err p.val.1 t) ∪
            (Function.eval p.val.2 ⁻¹' err p.val.2 t)) := measure_mono hsub
        _ ≤ μ t (Function.eval p.val.1 ⁻¹' err p.val.1 t) +
            μ t (Function.eval p.val.2 ⁻¹' err p.val.2 t) := measure_union_le _ _
        _ = _ := by
          -- Coordinate evaluation sends each preimage mass to the scalar
          -- Gaussian deviation probability.
          have heval (i : Fin n) : μ t (Function.eval i ⁻¹' err i t) =
              gaussianReal (x i + a i * (t : ℝ)) t (err i t) := by
            exact (measurePreserving_eval (fun i => gaussianReal (x i + a i * (t : ℝ)) t) i
              ).measure_preimage (hm i).nullMeasurableSet
          rw [heval, heval]
  -- The finite union of all reversed pairs has vanishing probability.
  have hbad : Tendsto (fun t => μ t {y | ¬ StrictMono y}) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t => ∑ p : P, μ t (bad p)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun p _ => hpair p)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Filter.Eventually.of_forall fun _ => zero_le
    · filter_upwards with t
      calc
        μ t {y | ¬ StrictMono y} ≤ μ t (⋃ p : P, bad p) := by
          apply measure_mono
          intro y hy
          simp only [StrictMono, not_forall] at hy
          obtain ⟨i, j, hij, h⟩ := hy
          exact mem_iUnion.mpr ⟨⟨(i, j), hij⟩, le_of_not_gt h⟩
        _ ≤ ∑ p : P, μ t (bad p) := measure_iUnion_fintype_le _ _
  -- Subtract the complement from the total probability one.
  have hmeas : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
    simp only [StrictMono, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hcompl := (ENNReal.continuous_sub_left (show (1 : ℝ≥0∞) ≠ ∞ by simp)).tendsto 0 |>.comp hbad
  have heq (t : ℝ≥0) : μ t {y | StrictMono y} = 1 - μ t {y | ¬ StrictMono y} := by
    change μ t {y | StrictMono y} = 1 - μ t {y | StrictMono y}ᶜ
    have hc := measure_compl (μ := μ t) hmeas.compl (measure_ne_top _ _)
    simpa using hc
  simpa [Function.comp_def, ← heq, μ] using hcompl
