/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
public import LeanPool.KPZDirectedLandscape.TASEP.Generator.Rates
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Master.Collision2
import LeanPool.KPZDirectedLandscape.TASEP.Master.FreeEquation2
import LeanPool.KPZDirectedLandscape.TASEP.Master.Pairing
import LeanPool.KPZDirectedLandscape.TASEP.Master.Pairing2

/-! The free equation on strict configurations reduces to the exclusion
generator by the adjacent collision condition. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem schutzDet_left_attempt {N : ℕ} (t : ℝ≥0) (y x : Config N) (i : Fin N) :
    schutzDet t y (Function.update x.val i (x.val i - 1)) =
      (if attemptLeft x i = x then schutzDet t y x.val else 0) +
        (if attemptLeft x i = x then 0 else schutzDet t y (attemptLeft x i).val) := by
  by_cases h : attemptLeft x i = x
  · obtain ⟨j, hj, hgap⟩ := (tasep_attemptLeft_blocked_iff x i).mp h
    simpa only [h, ite_true, add_zero] using schutzDet_left_collision t y x.val hj hgap
  · simp only [h, ite_false, zero_add, tasep_attemptLeft_val_of_ne x i h]

open Classical in
private theorem schutzDet_free_eq_forwardRates {N : ℕ} (t : ℝ≥0) (y x : Config N) :
    (∑ i : Fin N, (schutzDet t y (Function.update x.val i (x.val i - 1)) -
      schutzDet t y x.val)) = forwardRates (fun z => schutzDet t y z.val) x := by
  rw [Finset.sum_sub_distrib, forwardRates_eq_sum_attempts]
  simp_rw [schutzDet_left_attempt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, tasep_sum_blocked_left_eq_right]
  simp

open Classical in
theorem hasDerivAt_schutzDet_forward {N : ℕ} (y x : Config N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => schutzDet s.toNNReal y x.val)
      (forwardRates (fun z => schutzDet t.toNNReal y z.val) x) t := by
  rw [← schutzDet_free_eq_forwardRates]
  exact hasDerivAt_schutzDet_free y x.val ht

end KPZDirectedLandscape.TASEP
