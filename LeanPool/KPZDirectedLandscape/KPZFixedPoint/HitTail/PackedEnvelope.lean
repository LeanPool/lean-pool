/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.Measures
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows

/-! The packed crossing barrier and the support of the successful-hit law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedHitTail_threshold_eq {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (d : Fin (TASEP.packedSites h ε).card) :
    packedHitThreshold h ε d = Real.sqrt ε.val *
      ((packedAnchor h ε - (TASEP.configOfSites (TASEP.packedSites h ε)).val d -
        2 * (d.val : ℤ) : ℤ) : ℝ) := by
  rw [packedHitThreshold, packedHit_site_label]
  rfl

theorem packed_barrier_upper {k : ℕ} (h : TASEP.PackedWedge k) :
    ∃ C : ℝ, ∀ᶠ ε in positiveAtZero, ∀ d : Fin (TASEP.packedSites h ε).card,
      Real.sqrt ε.val *
          ((packedAnchor h ε - (TASEP.configOfSites (TASEP.packedSites h ε)).val d -
            2 * (d.val : ℤ) : ℤ) : ℝ) ≤ C := by
  refine ⟨(∑ i, |h.height i|) + 2, ?_⟩
  filter_upwards [packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)] with ε hε
  intro d
  rw [← packedHitTail_threshold_eq h ε d]
  obtain ⟨i, hi⟩ := packedHit_threshold_eq_cone h ε d
  have hh := (packedHit_scaled_height_bounds h ε i).2
  have ha : |h.height i| ≤ ∑ j, |h.height j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (h.height j)) (Finset.mem_univ i)
  linarith only [hi, hh, ha, le_abs_self (h.height i), hε,
    mul_nonneg (Real.sqrt_nonneg ε.val) (abs_nonneg
      ((packedHitSite h ε d : ℝ) - TASEP.latticePeak h ε i))]

theorem packedHitTail_success {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (z : ℝ) (w : Fin (TASEP.packedSites h ε).card → ℕ)
    {S β : ℝ} (hh : packedFirstHit h ε z w = some (S, β)) :
    ∃ d : Fin (TASEP.packedSites h ε).card,
      S = ε.val * (d.val : ℝ) ∧
      β = Real.sqrt ε.val * ((⌊z / Real.sqrt ε.val⌋ : ℤ) - geometricWalk w d.val) ∧
      β < Real.sqrt ε.val *
        ((packedAnchor h ε - (TASEP.configOfSites (TASEP.packedSites h ε)).val d -
          2 * (d.val : ℤ) : ℤ) : ℝ) := by
  classical
  unfold packedFirstHit at hh
  rw [Option.map_eq_some_iff] at hh
  obtain ⟨d, hd, he⟩ := hh
  have hc := (Finset.mem_filter.mp ((packed_sort_head_eq_some _ _).mp hd).1).2
  rw [packed_reflectedWalk_eq] at he
  cases he
  refine ⟨d, rfl, rfl, ?_⟩
  rw [← packedHitTail_threshold_eq h ε d]
  exact (packedHit_crossing_iff h ε z w d).mp hc

end KPZDirectedLandscape.KPZFixedPoint
