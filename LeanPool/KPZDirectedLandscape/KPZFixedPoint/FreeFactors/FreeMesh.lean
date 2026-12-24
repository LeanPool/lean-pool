/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.PackedFloors
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds2
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates at the threshold cell, and growth of the packed labels. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packedFactors_cell_floor {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (x b v : ℝ) (hv : b ≤ v) :
    let δ := Real.sqrt ε.val
    let j := ⌊(v - b) / δ⌋.toNat
    packedCell h ε x b v = packedCell h ε x b b - (j : ℤ) ∧
      δ * (j : ℝ) ≤ v - b ∧ v - b < δ * ((j : ℝ) + 1) := by
  dsimp only
  let δ := Real.sqrt ε.val
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hfloor : 0 ≤ ⌊(v - b) / δ⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hv) hd.le)
  have hj : (⌊(v - b) / δ⌋.toNat : ℤ) = ⌊(v - b) / δ⌋ := Int.toNat_of_nonneg hfloor
  have hj' : (⌊(v - b) / δ⌋.toNat : ℝ) = (⌊(v - b) / δ⌋ : ℝ) := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_⟩
  · simp only [packedCell, sub_self, zero_div, Int.floor_zero, sub_zero]
    rw [show (⌊(v - b) / Real.sqrt ε.val⌋.toNat : ℤ) = _ from hj]
  · rw [hj', mul_comm, ← le_div_iff₀ hd]
    exact Int.floor_le _
  · rw [hj', mul_comm, ← div_lt_iff₀ hd]
    exact Int.lt_floor_add_one _

theorem packedFactors_labels_large {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ ε in positiveAtZero, ∀ i,
      0 < TASEP.observationLabel h ε r (ξ i) (b i) ∧
      T < ε.val * (packedLabel h ε r (ξ i) (b i) : ℝ) := by
  apply eventually_all.mpr
  intro i
  have hlim := TASEP.packed_label_doubled_scaled_tendsto h r (ξ i) (b i)
  change Tendsto _ positiveAtZero _ at hlim
  have hdlim : Tendsto (fun ε : TASEP.Positive => Real.sqrt ε.val * (2 * T))
      positiveAtZero (𝓝 0) := by
    change Tendsto _ (comap Subtype.val (𝓝[>] (0 : ℝ))) _
    simpa only [Real.sqrt_zero, zero_mul] using
      (TASEP.packed_mesh_tendsto_zero.sqrt.mul_const (2 * T))
  filter_upwards [hdlim.eventually_lt hlim r.property] with ε hε
  have hd := Real.sqrt_pos_of_pos ε.property
  have hlt := lt_of_mul_lt_mul_left hε hd.le
  have hlabel : T < ε.val * (TASEP.observationLabel h ε r (ξ i) (b i) : ℝ) := by
    linarith only [show 2 * T < 2 * (ε.val *
      (TASEP.observationLabel h ε r (ξ i) (b i) : ℝ)) by convert hlt using 1; ring]
  have hpos : 0 < TASEP.observationLabel h ε r (ξ i) (b i) := by
    exact_mod_cast (pos_of_mul_pos_right (hT.trans_lt hlabel) ε.property.le)
  refine ⟨hpos, ?_⟩
  have heq : (packedLabel h ε r (ξ i) (b i) : ℤ) =
      TASEP.observationLabel h ε r (ξ i) (b i) := Int.toNat_of_nonneg hpos.le
  rwa [show (packedLabel h ε r (ξ i) (b i) : ℝ) =
    (TASEP.observationLabel h ε r (ξ i) (b i) : ℝ) by exact_mod_cast heq]

theorem packedFactors_spatial_error {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (x b z v : ℝ) (hd : Real.sqrt ε.val ≤ 1) :
    |airySpatialCoord ε (packedStart h ε z) (packedCell h ε x b v) - (x + h.time 0)| ≤
      Real.sqrt ε.val * (5 + |z| + |v - b| + |h.height 0| + ∑ i, |h.height i|) / 2 := by
  let δ := Real.sqrt ε.val
  have hd0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hs : δ ^ 2 = ε.val := Real.sq_sqrt ε.property.le
  let a := δ * (TASEP.packedInitialHeight h ε 0 : ℝ)
  let K := 2 + |h.height 0| + ∑ i, |h.height i|
  obtain ⟨hl, hu⟩ := TASEP.packed_right_intercept_sqrt_bounds h ε
  rw [TASEP.packed_right_intercept_eq] at hl hu
  have ha : |a| ≤ K := abs_le.mpr ⟨by
    dsimp [K, a]
    linarith only [hl, hd, neg_abs_le (h.height 0),
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (h.height i))],
    by dsimp [K, a]; linarith only [hu, abs_nonneg (h.height 0)]⟩
  let P := x + h.time 0 + δ / 2 * (z - (v - b) - a)
  have he : |airySpatialCoord ε (packedStart h ε z) (packedCell h ε x b v) - P| ≤
      3 * ε.val / 2 := airySpatialCoord_packed_rounding h ε x b z v
  have hP : |P - (x + h.time 0)| ≤ δ / 2 * (|z| + |v - b| + K) := by
    rw [show P - (x + h.time 0) = δ / 2 * (z - (v - b) - a) by dsimp [P]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub_le (z - (v - b)) 0 a).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        exact add_le_add ((abs_sub_le z 0 (v - b)).trans_eq (by rw [sub_zero, zero_sub,
          abs_neg])) ha)) (by positivity)
  have hδ : ε.val ≤ δ := by nlinarith only [hs, mul_nonneg hd0 (sub_nonneg.mpr hd)]
  refine (abs_sub_le _ P _).trans ?_
  have htotal := add_le_add he hP
  dsimp only [K] at htotal
  change _ ≤ δ * _ / 2
  nlinarith only [htotal, hδ]

theorem packedFactors_height_error {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (x b z v : ℝ) (n : ℕ+)
    (hn : (n.val : ℤ) = TASEP.observationLabel h ε r x b) :
    |airyHeightCoord ε r n (packedStart h ε z) (packedCell h ε x b v) - (z - v)| ≤
      2 * Real.sqrt ε.val :=
  airyHeightCoord_packed_rounding h ε r x b z v n hn

end KPZDirectedLandscape.KPZFixedPoint
