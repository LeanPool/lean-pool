/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMeasure
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Constructions

/-!
# Threshold faces have zero tagged measure

Under counting times Lebesgue measure, each tag's equality face has a
singleton vertical section. Off these faces the strict cutoff stabilizes
as the threshold vector tends to its limit.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

/-- All the threshold faces together are null on any fixed lower domain. -/
theorem ae_ne_taggedThresholdFace {m : ℕ} (a b : Fin m → ℝ) :
    ∀ᵐ x ∂fredholmMeasure a, x.2 ≠ b x.1 := by
  apply ae_mono Measure.restrict_le_self
  change ∀ᵐ x ∂(Measure.count.prod (volume : Measure ℝ)), x.2 ≠ b x.1
  rw [ae_iff]
  have hface : {x : Fin m × ℝ | ¬ x.2 ≠ b x.1} =
      {x : Fin m × ℝ | x.2 = b x.1} := by
    ext x
    simp only [mem_ofPred_eq, not_not]
  have hmeas : MeasurableSet {x : Fin m × ℝ | x.2 = b x.1} :=
    measurableSet_eq_fun measurable_snd ((Measurable.of_discrete : Measurable b).comp
      measurable_fst)
  rw [hface, Measure.prod_apply hmeas]
  have hsection (i : Fin m) :
      Prod.mk i ⁻¹' {x : Fin m × ℝ | x.2 = b x.1} = {b i} := rfl
  simp only [hsection, Real.volume_singleton, lintegral_zero]

/-- Vectors near the limit lie above any fixed vector that is strictly lower at every tag. -/
theorem eventually_taggedThreshold_lower_le {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) : ∀ᶠ t in 𝓝 b, a ≤ t := by
  have hlt : ∀ᶠ t in 𝓝 b, ∀ i, a i < t i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).continuousAt (x := b)).eventually (Ioi_mem_nhds (hab i))
  exact hlt.mono fun _ ht i => (ht i).le

/-- The strict cutoff for a point away from its threshold face is eventually constant. -/
theorem eventually_mem_taggedThreshold_iff {m : ℕ} {b : Fin m → ℝ} {x : Fin m × ℝ}
    (hx : x.2 ≠ b x.1) : ∀ᶠ t in 𝓝 b, x ∈ thresholdSet t ↔ x ∈ thresholdSet b := by
  have heval := (continuous_apply x.1).continuousAt (x := b)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · filter_upwards [heval.eventually (Ioi_mem_nhds hlt)] with t ht
    exact iff_of_false (not_lt_of_ge (le_of_lt ht)) (not_lt_of_ge hlt.le)
  · filter_upwards [heval.eventually (Iio_mem_nhds hgt)] with t ht
    exact iff_of_true ht hgt

end KPZDirectedLandscape.KPZFixedPoint
