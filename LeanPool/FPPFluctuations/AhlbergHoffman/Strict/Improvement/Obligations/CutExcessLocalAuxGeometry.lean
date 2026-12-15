/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessLocalAuxBasic

/-! # The candidate road tubes and gauge windows lie in the cut locality box -/

@[expose] public section

open Set
open AhlbergHoffman.Strict.Improvement.BoxChargeLocality
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux

namespace AhlbergHoffman.Strict.Improvement.CutExcessLocalAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} {r₀ : ℕ}

/-- Coordinates of a candidate's nominal point relative to its corner. -/
theorem nominal_coord (hn : 2 * latticeConstant g ≤ (n : ℝ)) (ap : AccessParams)
    (hH : ap.H = 4 * (ap.m + 2)) (b : ℤ × ℤ) (face : Face) (j : ℕ) (hj : j ≤ ap.m)
    (t : ℝ) (ht : |t - (longitudinal (candidateWall b face j).1 b : ℝ)| ≤ (ap.H : ℝ) + 8)
    (k : Fin 2) :
    |abCoord g (copyNominal g n (gridRoad g n 0 (candidateWall b face j)) t) k - cellCoord b k| ≤
      (ap.H : ℝ) + 10 := by
  have hj' : (j : ℝ) ≤ ap.m := by exact_mod_cast hj
  have hH' : (ap.H : ℝ) = 4 * ((ap.m : ℝ) + 2) := by exact_mod_cast hH
  have ht' := abs_le.mp ht
  have hA := coord_shift_A g n hn
  have hB := coord_shift_B g n hn
  cases face with
  | plusXi₁ =>
    have h := abs_le.mp (hB (b.1 - 4 * (j : ℤ)) k)
    fin_cases k
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, ↓reduceIte,
        add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, zero_smul, add_zero, Fin.zero_eta, Fin.isValue,
        coord_smul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        neg_le_sub_iff_le_add, copyNominal, copyDirection, coord_add, coord_B, mul_zero, cellCoord,
        ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, ↓reduceIte,
        add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, zero_smul, add_zero, Fin.mk_one, Fin.isValue, coord_smul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
        copyNominal, copyDirection, coord_add, coord_B, mul_one, cellCoord, ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
  | minusXi₁ =>
    have h := abs_le.mp (hB (b.1 + 4 * (j : ℤ)) k)
    fin_cases k
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, ↓reduceIte,
        add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, zero_smul, add_zero, Fin.zero_eta, Fin.isValue,
        coord_smul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        neg_le_sub_iff_le_add, copyNominal, copyDirection, coord_add, coord_B, mul_zero, cellCoord,
        ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, ↓reduceIte,
        add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, zero_smul, add_zero, Fin.mk_one, Fin.isValue, coord_smul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
        copyNominal, copyDirection, coord_add, coord_B, mul_one, cellCoord, ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
  | plusXi₂ =>
    have h := abs_le.mp (hA (b.2 - 4 * (j : ℤ)) k)
    fin_cases k
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, Bool.false_eq_true,
        ↓reduceIte, add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Fin.zero_eta, Fin.isValue, coord_smul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, sub_zero, copyNominal,
        copyDirection, coord_add, coord_A, mul_one, cellCoord, ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, Bool.false_eq_true,
        ↓reduceIte, add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Fin.mk_one, Fin.isValue, coord_smul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_le_sub_iff_le_add, copyNominal, copyDirection, coord_add, coord_A, mul_zero, add_zero,
        cellCoord, ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
  | minusXi₂ =>
    have h := abs_le.mp (hA (b.2 + 4 * (j : ℤ)) k)
    fin_cases k
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, Bool.false_eq_true,
        ↓reduceIte, add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_add,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Fin.zero_eta, Fin.isValue, coord_smul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, sub_zero, copyNominal,
        copyDirection, coord_add, coord_A, mul_one, cellCoord, ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith
    · simp only [neg_add_rev, longitudinal, candidateWall, cond_eq_ite, Bool.false_eq_true,
        ↓reduceIte, add_neg_le_iff_le_add, tsub_le_iff_right, one_div, gridRoad, Int.cast_add,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Fin.mk_one, Fin.isValue, coord_smul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_le_sub_iff_le_add, copyNominal, copyDirection, coord_add, coord_A, mul_zero, add_zero,
        cellCoord, ge_iff_le] at ht' h ⊢
      rw [abs_le]
      constructor <;> linarith

/-- Any point within coordinate distance `D` of a candidate nominal point lies in the observation
box.
-/
theorem near_nominal_mem (hn : 2 * latticeConstant g ≤ (n : ℝ)) (ap : AccessParams)
    (hH : ap.H = 4 * (ap.m + 2)) (hK : 20 * (ap.H + r₀ + 10) < ap.K)
    (b : ℤ × ℤ) (face : Face) (j : ℕ) (hj : j ≤ ap.m)
    {t : ℝ} (ht : |t - (longitudinal (candidateWall b face j).1 b : ℝ)| ≤ (ap.H : ℝ) + 8)
    {y : Plane} (hy : ∀ k : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n 0 (candidateWall b face j)) t)
        k| ≤ 40) :
    y ∈ observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b := by
  have hK' : 20 * ((ap.H : ℝ) + r₀ + 10) < ap.K := by exact_mod_cast hK
  intro k
  have h1 := abs_le.mp (nominal_coord hn ap hH b face j hj t ht k)
  have h2 := abs_le.mp (hy k)
  rw [coord_sub] at h2
  push_cast
  constructor <;> linarith [(Nat.cast_nonneg ap.rObs : (0 : ℝ) ≤ ap.rObs), (Nat.cast_nonneg r₀ : (0
    : ℝ) ≤ r₀), (Nat.cast_nonneg ap.H : (0 : ℝ) ≤ ap.H)]

/-- The radius-eleven road tube of the padded occurrence window is contained in the locality box. -/
theorem tube_subset (hn : 2 * latticeConstant g ≤ (n : ℝ)) (ap : AccessParams)
    (hH : ap.H = 4 * (ap.m + 2)) (hK : 20 * (ap.H + r₀ + 10) < ap.K)
    (b : ℤ × ℤ) (face : Face) (j : ℕ) (hj : j ≤ ap.m) :
    CopyWindowLocal.copyTube g n (gridRoad g n 0 (candidateWall b face j))
        ((longitudinal (candidateWall b face j).1 b : ℝ) - ap.H - 6 - 1)
        ((longitudinal (candidateWall b face j).1 b : ℝ) + ap.H + 6 + 1 + 1) ⊆
      observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b := by
  rintro y ⟨t, ht, hy⟩
  apply near_nominal_mem hn ap hH hK b face j hj (t := t)
  · rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · intro k
    exact (abCoord_le g _ k).trans (by linarith)

/-- The gauge windows for all marked cuts used by interpolation lie in the locality box. -/
theorem gauge_subset (hn : 2 * latticeConstant g ≤ (n : ℝ)) (ap : AccessParams)
    (hH : ap.H = 4 * (ap.m + 2)) (hK : 20 * (ap.H + r₀ + 10) < ap.K)
    (b : ℤ × ℤ) (face : Face) (j : ℕ) (hj : j ≤ ap.m) (i : ℤ)
    (hi1 : ⌊(longitudinal (candidateWall b face j).1 b : ℝ) - ap.H - 6⌋ ≤ i)
    (hi2 : i ≤ ⌊(longitudinal (candidateWall b face j).1 b : ℝ) + ap.H + 6⌋ + 1) :
    gaugeWindow g n (gridRoad g n 0 (candidateWall b face j)) i ⊆
      observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b := by
  intro y hy
  apply near_nominal_mem hn ap hH hK b face j hj (t := (i : ℝ))
  · have h1 : (⌊(longitudinal (candidateWall b face j).1 b : ℝ) - ap.H - 6⌋ : ℝ) ≤ i :=
    by exact_mod_cast hi1
    have h2 : (i : ℝ) ≤ (⌊(longitudinal (candidateWall b face j).1 b : ℝ) + ap.H + 6⌋ : ℝ) + 1 :=
      by exact_mod_cast hi2
    have h3 := Int.sub_one_lt_floor ((longitudinal (candidateWall b face j).1 b : ℝ) - ap.H - 6)
    have h4 := Int.floor_le ((longitudinal (candidateWall b face j).1 b : ℝ) + ap.H + 6)
    rw [abs_le]
    constructor <;> linarith
  · intro k
    exact (norm_le_pi_norm _ k).trans hy

/-- All observation regions in the maximum defining the wall control lie in the box. -/
theorem observation_subset (ap : AccessParams) (r₀ : ℕ) (b z : ℤ × ℤ)
    (hz : z ∈ chebyshevBall b (4 * ap.K)) :
    observationRegion g n ap.rObs z ⊆
      observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b := by
  have hz1 : |(z.1 : ℝ) - b.1| ≤ 4 * (ap.K : ℝ) := by exact_mod_cast hz.1
  have hz2 : |(z.2 : ℝ) - b.2| ≤ 4 * (ap.K : ℝ) := by exact_mod_cast hz.2
  rw [abs_le] at hz1 hz2
  intro y hy k
  have h := hy k
  fin_cases k <;> simp [cellCoord] at h ⊢ <;>
    constructor <;> linarith [(Nat.cast_nonneg ap.H : (0 : ℝ) ≤ ap.H), (Nat.cast_nonneg r₀ : (0 :
      ℝ) ≤ r₀)]

end AhlbergHoffman.Strict.Improvement.CutExcessLocalAux
