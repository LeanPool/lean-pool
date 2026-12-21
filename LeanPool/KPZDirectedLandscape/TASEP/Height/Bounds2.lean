/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Scaling limits for the observation labels

The time scale isolates the common leading term of the labels. The spatial
scale applied to label differences isolates the separation of the observations.
-/

public section

open Set Filter
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

theorem packed_mesh_tendsto_zero :
    Tendsto (Subtype.val : Positive → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

private theorem packed_sqrt_mesh_tendsto_zero :
    Tendsto (fun ε : Positive => Real.sqrt ε.val) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  simpa only [Real.sqrt_zero] using packed_mesh_tendsto_zero.sqrt

private theorem latticeObservation_scaled_tendsto {k : ℕ} (h : PackedWedge k) (x : ℝ) :
    Tendsto (fun ε : Positive => ε.val * (latticeObservation h ε x : ℝ))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (2 * (x + h.time 0))) := by
  let c := 2 * (x + h.time 0)
  have hlo : Tendsto (fun ε : Positive => c - ε.val)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub packed_mesh_tendsto_zero
  exact hlo.squeeze tendsto_const_nhds
    (fun ε => (latticeObservation_scaled_bounds h ε x).1.le)
    (fun ε => (latticeObservation_scaled_bounds h ε x).2)

private theorem packed_intercept_time_scaled_tendsto {k : ℕ} (h : PackedWedge k) :
    Tendsto (fun ε : Positive =>
      ε.val * (Real.sqrt ε.val * ((packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ))))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  let B : ℝ := ∑ i, |h.height i|
  have hbase : Tendsto (fun ε : Positive => h.height 0 - 2 * Real.sqrt ε.val)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (h.height 0)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (packed_sqrt_mesh_tendsto_zero.const_mul 2)
  have hlo : Tendsto (fun ε : Positive => ε.val * (h.height 0 - 2 * Real.sqrt ε.val))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [zero_mul] using packed_mesh_tendsto_zero.mul hbase
  have hhi : Tendsto (fun ε : Positive => ε.val * B)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [zero_mul] using packed_mesh_tendsto_zero.mul_const B
  exact hlo.squeeze hhi
    (fun ε => mul_le_mul_of_nonneg_left (packed_right_intercept_sqrt_bounds h ε).1 ε.property.le)
    (fun ε => mul_le_mul_of_nonneg_left (packed_right_intercept_sqrt_bounds h ε).2 ε.property.le)

private noncomputable def labelRounding {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (x a : ℝ) : ℝ :=
  2 * (observationLabel h ε t x a : ℝ) -
    ((packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ) -
      latticeObservation h ε x + t.val / (ε.val * Real.sqrt ε.val) - a / Real.sqrt ε.val)

private theorem labelRounding_bounds {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (x a : ℝ) : 0 ≤ labelRounding h ε t x a ∧ labelRounding h ε t x a < 2 := by
  let v := (packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ) -
    latticeObservation h ε x + t.val / (ε.val * Real.sqrt ε.val) - a / Real.sqrt ε.val
  change 0 ≤ 2 * (⌈v / 2⌉ : ℝ) - v ∧ 2 * (⌈v / 2⌉ : ℝ) - v < 2
  constructor
  · linarith only [Int.le_ceil (v / 2)]
  · linarith only [Int.ceil_lt_add_one (v / 2)]

private theorem labelRounding_scaled_tendsto {k : ℕ} (h : PackedWedge k) (t : Positive)
    (x a : ℝ) : Tendsto (fun ε : Positive => ε.val * labelRounding h ε t x a)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hhi : Tendsto (fun ε : Positive => ε.val * 2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [zero_mul] using packed_mesh_tendsto_zero.mul_const 2
  exact tendsto_const_nhds.squeeze hhi
    (fun ε => mul_nonneg ε.property.le (labelRounding_bounds h ε t x a).1)
    (fun ε => mul_le_mul_of_nonneg_left (labelRounding_bounds h ε t x a).2.le ε.property.le)

private theorem packed_label_space_scaled_eq {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (x a : ℝ) :
    ε.val * (2 * (observationLabel h ε t x a : ℝ)) =
      ε.val * ((packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ) +
        t.val / (ε.val * Real.sqrt ε.val)) -
      ε.val * (latticeObservation h ε x : ℝ) - Real.sqrt ε.val * a +
      ε.val * labelRounding h ε t x a := by
  have hs := Real.sqrt_pos_of_pos ε.property
  have hscaled : ε.val * (a / Real.sqrt ε.val) = Real.sqrt ε.val * a := by
    calc
      _ = Real.sqrt ε.val ^ 2 * (a / Real.sqrt ε.val) := by rw [Real.sq_sqrt ε.property.le]
      _ = _ := by field_simp
  rw [← hscaled, labelRounding]
  ring

theorem packed_label_doubled_scaled_tendsto {k : ℕ} (h : PackedWedge k) (t : Positive)
    (x a : ℝ) :
    Tendsto (fun ε : Positive => Real.sqrt ε.val * (ε.val * (2 * (observationLabel h ε t x a : ℝ))))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 t.val) := by
  have hz := packed_sqrt_mesh_tendsto_zero.mul (latticeObservation_scaled_tendsto h x)
  have ha := packed_sqrt_mesh_tendsto_zero.mul (packed_sqrt_mesh_tendsto_zero.mul_const a)
  have hr := packed_sqrt_mesh_tendsto_zero.mul (labelRounding_scaled_tendsto h t x a)
  have hlim := ((((packed_intercept_time_scaled_tendsto h).add_const t.val).sub hz).sub ha).add hr
  simp only [zero_mul, zero_add, sub_zero, add_zero] at hlim
  refine hlim.congr fun ε => ?_
  have hε : 0 < ε.val := ε.property
  have hs := Real.sqrt_pos_of_pos hε
  rw [packed_label_space_scaled_eq h ε t x a]
  field_simp [hε.ne', hs.ne']

theorem packed_label_diff_scaled_tendsto {k : ℕ} (h : PackedWedge k) (t : Positive)
    (x x' a a' : ℝ) :
    Tendsto (fun ε : Positive =>
      ε.val * (2 * ((observationLabel h ε t x a : ℝ) - (observationLabel h ε t x' a' : ℝ))))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (2 * (x' - x))) := by
  have hz := (latticeObservation_scaled_tendsto h x').sub (latticeObservation_scaled_tendsto h x)
  have ha := packed_sqrt_mesh_tendsto_zero.mul_const (a' - a)
  have hr := (labelRounding_scaled_tendsto h t x a).sub (labelRounding_scaled_tendsto h t x' a')
  have hlim := (hz.add ha).add hr
  have hconstant : 2 * (x' + h.time 0) - 2 * (x + h.time 0) = 2 * (x' - x) := by ring
  simp only [zero_mul, sub_zero, add_zero, hconstant] at hlim
  refine hlim.congr fun ε => ?_
  have hdiff : ε.val * (2 * ((observationLabel h ε t x a : ℝ) -
      (observationLabel h ε t x' a' : ℝ))) =
      ε.val * (2 * (observationLabel h ε t x a : ℝ)) -
      ε.val * (2 * (observationLabel h ε t x' a' : ℝ)) := by ring
  rw [hdiff, packed_label_space_scaled_eq h ε t x a, packed_label_space_scaled_eq h ε t x' a']
  ring

end KPZDirectedLandscape.TASEP
