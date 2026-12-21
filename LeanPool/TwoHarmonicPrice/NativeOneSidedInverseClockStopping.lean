/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.OneSidedOrbitClock
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual positive-density inverse clock is a bounded stopping time

The adaptedness input concerns the actual rate at each original time.  It
does not assert measurability of the inverse clock or of the entire shifted
future path.  Prefix integration proves that measurability directly.
This file is a small wrapper over the original one-sided inverse construction;
it does not reconstruct the inverse, the cell diffusion, or the Feynman--Kac proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

namespace C201.AppendixB.SpeedChange.OneSided

variable {Ω : Type*} [TopologicalSpace Ω] [mΩ : MeasurableSpace Ω] (φ : Flow ℝ≥0 Ω)
  (ρ : Ω →ᵇ ℝ) (F : Filtration ℝ≥0 mΩ)
  (hRate : ∀ r : ℝ≥0, @Measurable Ω ℝ (F r) _ (fun ω => ρ (φ r ω)))

include hRate in
/-- The exact accumulated clock through s is measurable in the actual
original filtration at s.  Capping the integrand at s uses only that past. -/
theorem measurable_oneSided_prefixClock (s : ℝ≥0) :
    @Measurable Ω ℝ (F s) _ (fun ω => ∫ r in 0..(s : ℝ), ρ (φ r.toNNReal ω)) := by
  let : MeasurableSpace Ω := F s
  let Z (r : ℝ) (ω : Ω) : ℝ := ρ (φ (min s r.toNNReal) ω)
  have hZc (ω : Ω) : Continuous (fun r => Z r ω) :=
    ρ.continuous.comp
      (φ.continuous (continuous_const.min continuous_real_toNNReal) continuous_const)
  have hZm (r : ℝ) : Measurable (Z r) :=
    (hRate (min s r.toNNReal)).mono (F.mono (min_le_left _ _)) le_rfl
  have hJoint : Measurable (fun p : ℝ × Ω => Z p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hZc hZm
  have hInt (a b : ℝ) : Measurable (fun ω => ∫ r in Ioc a b, Z r ω) :=
    (hJoint.stronglyMeasurable.integral_prod_left' (μ :=
        volume.restrict (Ioc a b))).measurable
  have hCap :
    (fun ω => ∫ r in 0..(s : ℝ), ρ (φ r.toNNReal ω)) = (fun ω => ∫ r in 0..(s : ℝ), Z r ω) := by
    funext ω
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le s.coe_nonneg] at hr
    have hr' : r.toNNReal ≤ s := by
      exact_mod_cast
        (show (r.toNNReal : ℝ) ≤ (s : ℝ)
          by
          rw [Real.coe_toNNReal r hr.1]
          exact hr.2)
    simp only [Z, min_eq_right hr']
  rw [hCap]
  exact (hInt 0 s).sub (hInt s 0)

include hRate in
/-- The actual inverse defined in OneSidedOrbitClock, with its original
integral readback, is a stopping time whenever the physical rate is adapted. -/
theorem oneSided_inverseTime_isStoppingTime {m : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x)
    (t : ℝ≥0) : IsStoppingTime F (fun ω => (inverseTime φ ρ hm hρ t ω : WithTop ℝ≥0)) := by
  intro s
  have heq :
    {ω | (inverseTime φ ρ hm hρ t ω : WithTop ℝ≥0) ≤ s} =
      {ω | (t : ℝ) ≤ ∫ r in 0..(s : ℝ), ρ (φ r.toNNReal ω)} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, inverseTime_le_iff]
  rw [heq]
  exact measurableSet_le measurable_const (measurable_oneSided_prefixClock φ ρ F hRate s)

omit [MeasurableSpace Ω] in
/-- The deterministic bound for that same actual stopping time. -/
theorem oneSided_inverseTime_bounded {m : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (t : ℝ≥0)
    (ω : Ω) : inverseTime φ ρ hm hρ t ω ≤ t / m.toNNReal := by
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_div, Real.coe_toNNReal m hm.le] using
    inverseTime_le_div φ ρ hm hρ t ω

end C201.AppendixB.SpeedChange.OneSided
