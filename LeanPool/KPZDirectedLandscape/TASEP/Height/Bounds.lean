/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Bounds for the intercept and scaled observation

Reconstruction at the right edge identifies the intercept, and the cone
bounds control it using the finite collection of peak heights.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

theorem packed_right_intercept_eq {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    (packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ) =
      (packedInitialHeight h ε 0 : ℝ) := by
  classical
  have hfilter : (packedSites h ε).filter (fun w => w < 0) = packedSites h ε :=
    Finset.filter_eq_self.mpr fun w hw => ((mem_packedSites h ε w).mp hw).1.2
  have heq := packedInitialHeight_eq_count h ε 0 (packedLeft_lt_zero h ε).le
  rw [hfilter, sub_zero] at heq
  exact_mod_cast heq.symm

theorem packed_right_intercept_sqrt_bounds {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    h.height 0 - 2 * Real.sqrt ε.val ≤
      Real.sqrt ε.val * ((packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ)) ∧
    Real.sqrt ε.val * ((packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ)) ≤
      ∑ i, |h.height i| := by
  rw [packed_right_intercept_eq]
  have hs := Real.sqrt_pos_of_pos ε.property
  constructor
  · have hcone := packed_cone_le_initialHeight h ε 0 0
    rw [latticePeak_zero, sub_self, abs_zero, sub_zero] at hcone
    have hlower := (latticePeakHeight_bounds h ε 0).2
    have hmul := (div_lt_iff₀ hs).mp hlower
    have hcast : (latticePeakHeight h ε 0 : ℝ) ≤ (packedInitialHeight h ε 0 : ℝ) := by
      exact_mod_cast hcone
    have hmono := mul_le_mul_of_nonneg_left hcast hs.le
    linarith only [hmul, hmono]
  · obtain ⟨i, hi⟩ := packedInitialHeight_exists_cone h ε 0
    have hcone : packedInitialHeight h ε 0 ≤ latticePeakHeight h ε i := by
      rw [hi]
      exact sub_le_self _ (abs_nonneg _)
    have hcast : (packedInitialHeight h ε 0 : ℝ) ≤ (latticePeakHeight h ε i : ℝ) := by
      exact_mod_cast hcone
    have hround := (latticePeakHeight_bounds h ε i).1
    calc
      _ ≤ Real.sqrt ε.val * (h.height i / Real.sqrt ε.val) :=
        mul_le_mul_of_nonneg_left (hcast.trans hround) hs.le
      _ = h.height i := by field_simp
      _ ≤ |h.height i| := le_abs_self _
      _ ≤ ∑ j, |h.height j| :=
        Finset.single_le_sum (f := fun j => |h.height j|) (fun j _ => abs_nonneg (h.height j))
          (Finset.mem_univ i)

/-- The scaled observation is rounded down by less than one spatial mesh. -/
theorem latticeObservation_scaled_bounds {k : ℕ} (h : PackedWedge k) (ε : Positive) (x : ℝ) :
    2 * (x + h.time 0) - ε.val < ε.val * (latticeObservation h ε x : ℝ) ∧
    ε.val * (latticeObservation h ε x : ℝ) ≤ 2 * (x + h.time 0) := by
  have hε : 0 < ε.val := ε.property
  have hlo := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (2 * (x + h.time 0) / ε.val))
  have hhi := (le_div_iff₀ hε).mp (Int.floor_le (2 * (x + h.time 0) / ε.val))
  unfold latticeObservation
  constructor <;> linarith only [hlo, hhi]

end KPZDirectedLandscape.TASEP
