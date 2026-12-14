/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxBasic

/-!
# Helpers for `crossingCost_abs_mean`: the pointwise bound

Source: Part V, Section 9.1. For a world `w` of the grid roads with a majorant `U` of the corrected
costs of `G`, `W_j`,
`W_{j+1}` and of the gauge differences at common vertices (`costBounds`), the cost `Z_j` of the
column `j`
satisfies, in `ℝ≥0∞`,
`|Z_j| ≤ β⁻¹ (3 U) + (Z-row-lower)⁻ + (Z-row-upper)⁻`
(`pointwise_bound`): the minimum of the three prices is at most the price `B_j` of the forward
portion of `G`, which
is a sum of three terms bounded by `U`, and is one of the three prices. The negative part of a row
price is at most the
negative part of its link plus the difference of the two (`row_neg_le`), the form in which
`link_negPart_mean`
and `rowPrice_sub_link` are used.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Pointwise bound on the cost of the column `j` in a grid world with a majorant `U`. -/
theorem pointwise_bound (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ))
    (hβ : 0 < π.value)
    (hex0 : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    (hex1 : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • (((j + 1 : ℤ) : ℝ) • directionA g + φ • directionB g)) i = z)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) {K : ℝ} (hK : 6 * ((g.s : ℝ) / 1000) + 1 ≤ K) {U : ℝ≥0∞}
    (hM : OfferDecompositionAux.Majorant π w (OfferDecompositionAux.winSet g n φ j (j + 1))
      (OfferDecompositionAux.winLo j K) (OfferDecompositionAux.winHi (j + 1) K) U) :
    ENNReal.ofReal |gCost π φ j w| ≤
      (ENNReal.ofReal π.value⁻¹ * 3) * U +
        (ENNReal.ofReal (-((gRow π φ j false w).toReal / π.value)) +
          ENNReal.ofReal (-((gRow π φ j true w).toReal / π.value))) := by
  rcases h0 : gNode π φ j w with _ | ⟨gj, wj⟩
  · have hc : gCost π φ j w = 0 := by
      unfold gCost
      rw [gLong_eq_top π φ j w (Or.inl h0), gRow_eq_top π φ j false w (Or.inl h0),
        gRow_eq_top π φ j true w (Or.inl h0)]
      simp
    rw [hc]
    simp
  rcases h1 : gNode π φ (j + 1) w with _ | ⟨gj', wj'⟩
  · have hc : gCost π φ j w = 0 := by
      unfold gCost
      rw [gLong_eq_top π φ j w (Or.inr h1), gRow_eq_top π φ j false w (Or.inr h1),
        gRow_eq_top π φ j true w (Or.inr h1)]
      simp
    rw [hc]
    simp
  have hlt : gj < gj' := gNode_order hex0 hex1 h0 h1
  have f0 := nodeFacts_of_gNode hex0 h0
  have f1 := nodeFacts_of_gNode hex1 h1
  have hL : gLong π φ j w = ((longReal π φ j w gj wj gj' wj' : ℝ) : EReal) := gLong_eq π φ j w h0 h1
  have hB := ofReal_abs_longReal_le π φ j w hlt hM f0 f1 hK hφ0 hφ1
  have habs : |gCost π φ j w| ≤
      (|longReal π φ j w gj wj gj' wj'| + max (-(gRow π φ j false w).toReal) 0 +
        max (-(gRow π φ j true w).toReal) 0) / π.value := by
    unfold gCost
    rw [hL, abs_div, abs_of_pos hβ]
    exact div_le_div_of_nonneg_right (abs_toReal_min_le _ _ _) hβ.le
  have hn0 : 0 ≤ |longReal π φ j w gj wj gj' wj'| := abs_nonneg _
  have hn1 : 0 ≤ max (-(gRow π φ j false w).toReal) 0 := le_max_right _ _
  have hn2 : 0 ≤ max (-(gRow π φ j true w).toReal) 0 := le_max_right _ _
  calc ENNReal.ofReal |gCost π φ j w|
      ≤ ENNReal.ofReal ((|longReal π φ j w gj wj gj' wj'| + max (-(gRow π φ j false w).toReal) 0 +
          max (-(gRow π φ j true w).toReal) 0) / π.value) := ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal (π.value⁻¹ * |longReal π φ j w gj wj gj' wj'|) +
          ENNReal.ofReal (max (-(gRow π φ j false w).toReal) 0 / π.value) +
          ENNReal.ofReal (max (-(gRow π φ j true w).toReal) 0 / π.value) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
    _ = ENNReal.ofReal π.value⁻¹ * ENNReal.ofReal |longReal π φ j w gj wj gj' wj'| +
          (ENNReal.ofReal (-((gRow π φ j false w).toReal / π.value)) +
            ENNReal.ofReal (-((gRow π φ j true w).toReal / π.value))) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hβ.le), ofReal_max_neg_div _ hβ, ofReal_max_neg_div _
          hβ]
        ring
    _ ≤ (ENNReal.ofReal π.value⁻¹ * 3) * U +
          (ENNReal.ofReal (-((gRow π φ j false w).toReal / π.value)) +
            ENNReal.ofReal (-((gRow π φ j true w).toReal / π.value))) := by
        rw [mul_assoc]
        gcongr

/-- The negative part of a row price is at most the negative part of its link plus the difference of
the two.
-/
theorem row_neg_le (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) (w : World π.U (Bool × ℤ))
    (hβ : 0 < π.value) :
    ENNReal.ofReal (-((gRow π φ j upper w).toReal / π.value)) ≤
      ENNReal.ofReal π.value⁻¹ * (-(link π φ j (primaryRow j upper) w)).toENNReal +
        ENNReal.ofReal |(gRow π φ j upper w).toReal / π.value -
          (link π φ j (primaryRow j upper) w).toReal / π.value| := by
  set r := (gRow π φ j upper w).toReal / π.value with hr
  set l := (link π φ j (primaryRow j upper) w).toReal / π.value with hl
  have h1 : -r ≤ -l + |r - l| := by
    have := le_abs_self (l - r)
    rw [abs_sub_comm] at this
    linarith
  calc ENNReal.ofReal (-r) ≤ ENNReal.ofReal (-l + |r - l|) := ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal (-l) + ENNReal.ofReal |r - l| := ENNReal.ofReal_add_le
    _ ≤ _ := by
      gcongr
      exact ofReal_neg_toReal_div_le _ hβ

end AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux
