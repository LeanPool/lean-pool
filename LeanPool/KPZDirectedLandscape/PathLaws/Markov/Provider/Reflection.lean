/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.CappedHit
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.StoppedSymmetry
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration

/-! # Reflection for Brownian paths -/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

open Classical in
/-- `lem:BBest (reflection input)`. Reaching a positive level by a positive time has twice the upper
terminal-tail probability. -/
theorem brownian_reflection_principle_provider :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ T : ℝ≥0, 0 < T → ∀ a : ℝ, 0 < a →
        (W : Measure C(ℝ≥0, ℝ)) {w | ∃ u ≤ T, a ≤ w u} =
          2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ w T} := by
  intro W hW T hT a ha
  obtain ⟨τ, hτ, hτT, hE, hhit⟩ := PathLaws.exists_capped_level_stop T a hT ha
  let E : Set C(ℝ≥0, ℝ) := {w | ∃ u ≤ T, a ≤ w u}
  -- On a hit, the remaining increment is exactly the terminal value minus the level.
  have hrem : ∀ᵐ w ∂W.toMeasure, w ∈ E →
      (brownianIncrementPath (τ w) w) (T - τ w) = w T - a := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with w hw hwE
    change w (τ w + (T - τ w)) - w (τ w) = w T - a
    rw [add_tsub_cancel_of_le (hτT w), hhit w hwE hw]
  -- The terminal Gaussian has no atom at the barrier, including hits exactly at T.
  have hnull : W.toMeasure {w | w T = a} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (ne_of_gt hT)
    rw [(hW.hasLaw_eval T).measure_eq (p := fun x => x = a)
      measurableSet_eq]
    exact measure_singleton a
  have hne : ∀ᵐ w ∂W.toMeasure, w T ≠ a := by
    simpa only [ae_iff, Classical.not_not] using hnull
  -- Stopped sign symmetry gives equal masses above and strictly below the level on E.
  have hplus : W.toMeasure (E ∩ {w | 0 ≤
      (brownianIncrementPath (τ w) w) (T - τ w)}) =
      W.toMeasure {w | a ≤ w T} := by
    apply measure_congr
    filter_upwards [hrem] with w hw
    apply propext
    change (w ∈ E ∧ 0 ≤ (brownianIncrementPath (τ w) w) (T - τ w)) ↔ a ≤ w T
    constructor
    · rintro ⟨hwE, hwpos⟩
      rw [hw hwE] at hwpos
      exact sub_nonneg.mp hwpos
    · intro hwa
      have hwE : w ∈ E := ⟨T, le_rfl, hwa⟩
      exact ⟨hwE, by rw [hw hwE]; exact sub_nonneg.mpr hwa⟩
  have hminus : W.toMeasure (E ∩ {w |
      (brownianIncrementPath (τ w) w) (T - τ w) ≤ 0}) =
      W.toMeasure (E \ {w | a ≤ w T}) := by
    apply measure_congr
    filter_upwards [hrem, hne] with w hw hwne
    apply propext
    change (w ∈ E ∧ (brownianIncrementPath (τ w) w) (T - τ w) ≤ 0) ↔
      (w ∈ E ∧ ¬ a ≤ w T)
    constructor
    · rintro ⟨hwE, hwneg⟩
      rw [hw hwE] at hwneg
      exact ⟨hwE, not_le.mpr (lt_of_le_of_ne (sub_nonpos.mp hwneg) hwne)⟩
    · rintro ⟨hwE, hwlt⟩
      exact ⟨hwE, by rw [hw hwE]; exact sub_nonpos.mpr (not_le.mp hwlt).le⟩
  have hbalance : W.toMeasure {w | a ≤ w T} =
      W.toMeasure (E \ {w | a ≤ w T}) := by
    rw [← hplus, ← hminus]
    exact PathLaws.measure_stopped_future_nonneg_eq_nonpos W hW τ hτ E hE T
  -- Partition the hit event at the terminal level and add the two equal masses.
  have hinter : E ∩ {w | a ≤ w T} = {w | a ≤ w T} := by
    apply inter_eq_right.mpr
    intro w hw
    exact ⟨T, le_rfl, hw⟩
  have hpartition := measure_inter_add_sdiff (μ := W.toMeasure) (t := {w | a ≤ w T}) E
    (measurableSet_le measurable_const (ContinuousMap.measurable_eval T))
  rw [hinter, ← hbalance] at hpartition
  exact hpartition.symm.trans (two_mul _).symm

end PathLaws

end
