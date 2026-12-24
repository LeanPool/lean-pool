/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.RealAux

/-! # Continuity and measurability of oriented intervals; [BI-3.1], [BI-7.1]. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

namespace GaussianAnalysis

/-- The signed interval indicator is jointly measurable in its endpoint and
spatial variable; [BI-3.1], [BI-7.1]. -/
theorem measurable_orientedInterval :
    Measurable (fun p : ℝ × ℝ => orientedInterval p.1 p.2) := by
  have hp : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hn : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  exact (measurable_const.indicator hp).sub (measurable_const.indicator hn)

/-- Spatial interval indicators vary continuously in L², with the Brownian
increment distance; [BI-3.1], [BI-7.1]; ZH-E6 §7.6, construction preceding (19). -/
theorem continuous_orientedIntervalTest : Continuous orientedIntervalTest := by
  have hnorm (u v : ℝ) :
      ‖orientedIntervalTest u - orientedIntervalTest v‖ = Real.sqrt |u - v| := by
    have hsq : ‖orientedIntervalTest u - orientedIntervalTest v‖ ^ 2 = |u - v| := by
      rw [norm_sub_sq_real, (orientedIntervalTest_properties_provider u u).2.1,
        (orientedIntervalTest_properties_provider v v).2.1,
        (orientedIntervalTest_properties_provider u v).2.2]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun v : ℝ => Real.sqrt |v - u|) :=
    Real.continuous_sqrt.comp (continuous_id.sub continuous_const).abs
  simpa only [hnorm, sub_self, abs_zero, Real.sqrt_zero] using hc.tendsto u

end GaussianAnalysis
