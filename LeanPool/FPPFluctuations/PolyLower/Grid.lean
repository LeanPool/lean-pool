/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Curves.Natural
import LeanPool.FPPFluctuations.Tube.Geometry
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.Order.Floor

/-! # Encoding covers of planar curves by grid walks

Sample a curve by arc length and round each sample to a grid point. A word of
uniformly bounded increments encodes every visited grid ball in a union of
fixed-size neighborhoods. -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.PolyLower

/-- Grid points with two integer coordinates. -/
abbrev GridIndex := ℤ × ℤ

/-- Physical location of a grid point at mesh `h`. -/
def gridPoint (h : ℝ) (i : GridIndex) : Pt 1 := pt (h * i.1) (h * i.2)

/-- Grid square with each coordinate within `k` of the center. -/
def gridBox (i : GridIndex) (k l : ℕ) : Finset GridIndex :=
  Finset.Icc (i.1 - k, i.2 - l) (i.1 + k, i.2 + l)

theorem mem_gridBox_iff (i j : GridIndex) (k l : ℕ) :
    j ∈ gridBox i k l ↔ |j.1 - i.1| ≤ (k : ℤ) ∧ |j.2 - i.2| ≤ (l : ℤ) := by
  rw [gridBox, Finset.mem_Icc, abs_le, abs_le]
  change ((i.1 - k ≤ j.1 ∧ i.2 - l ≤ j.2) ∧ (j.1 ≤ i.1 + k ∧ j.2 ≤ i.2 + l)) ↔ _
  omega

theorem card_gridBox (i : GridIndex) (k l : ℕ) :
    (gridBox i k l).card = (2 * k + 1) * (2 * l + 1) := by
  rw [gridBox, Finset.card_Icc_prod, Int.card_Icc, Int.card_Icc]
  congr 1 <;> omega

/-- Rounding down both coordinates, in grid units. -/
def gridFloor (h : ℝ) (x : Pt 1) : GridIndex :=
  (⌊Pt.lon x / h⌋, ⌊trv x / h⌋)

private theorem abs_sub_floor_lt_one (x : ℝ) : |x - (⌊x⌋ : ℝ)| < 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  linarith only [Int.lt_floor_add_one x]

private theorem poly_abs_floor_sub_floor_le {x y : ℝ} {a : ℕ} (h : |x - y| ≤ (a : ℝ)) :
    |⌊x⌋ - ⌊y⌋| ≤ (a : ℤ) := by
  rw [abs_le]
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  rcases abs_le.mp h with ⟨hl, hu⟩
  have hU : (⌊x⌋ : ℝ) < ((⌊y⌋ + (a : ℤ)) : ℝ) + 1 := by
    push_cast
    linarith only [hx, hy', hu]
  have hL : (⌊y⌋ : ℝ) < ((⌊x⌋ + (a : ℤ)) : ℝ) + 1 := by
    push_cast
    linarith only [hy, hx', hl]
  have hU' : ⌊x⌋ < ⌊y⌋ + (a : ℤ) + 1 := by exact_mod_cast hU
  have hL' : ⌊y⌋ < ⌊x⌋ + (a : ℤ) + 1 := by exact_mod_cast hL
  omega

/-- Grid rounding has coordinate error less than one mesh unit. -/
theorem dist_gridPoint_gridFloor_lt (h : ℝ) (hh : 0 < h) (x : Pt 1) :
    dist x (gridPoint h (gridFloor h x)) < 2 * h := by
  have hc (v : ℝ) : |v - h * (⌊v / h⌋ : ℤ)| < h := by
    have heq : v - h * (⌊v / h⌋ : ℤ) = h * (v / h - (⌊v / h⌋ : ℤ)) := by
      rw [mul_sub, mul_div_cancel₀ _ hh.ne']
    rw [heq, abs_mul, abs_of_pos hh]
    exact (mul_lt_mul_of_pos_left (abs_sub_floor_lt_one (v / h)) hh).trans_eq (mul_one h)
  refine ((tube_dist_bounds _ _).2.2).trans_lt ?_
  simp only [gridPoint, gridFloor, tube_lon_pt, tube_trv_pt]
  linarith only [hc (Pt.lon x), hc (trv x)]

/-- A displacement of at most `k` mesh units rounds to coordinate increments
of at most `k` in the integer grid. -/
theorem gridFloor_mem_gridBox_of_dist (h : ℝ) (hh : 0 < h) {x y : Pt 1} {k : ℕ}
    (hxy : dist x y ≤ h * k) : gridFloor h x ∈ gridBox (gridFloor h y) k k := by
  rw [mem_gridBox_iff]
  have hscale {a b : ℝ} (hd : |a - b| ≤ dist x y) : |a / h - b / h| ≤ (k : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, mul_comm]
    exact hd.trans hxy
  exact ⟨poly_abs_floor_sub_floor_le (hscale (tube_dist_bounds x y).1),
    poly_abs_floor_sub_floor_le (hscale (tube_dist_bounds x y).2.1)⟩

@[simp] theorem gridFloor_gridPoint (h : ℝ) (hh : 0 < h) (i : GridIndex) :
    gridFloor h (gridPoint h i) = i := by
  ext <;> simp [gridFloor, gridPoint, mul_div_cancel_left₀ _ hh.ne']

/-- The possible rounded displacements of one arc-length sampling step. -/
abbrev GridStep := {i // i ∈ gridBox 0 1 1}

/-- Sum of the first `j` displacements of the grid walk. -/
def gridPrefix {k : ℕ} (w : Fin k → GridStep) (j : ℕ) : GridIndex :=
  ∑ i ∈ Finset.range j, if hi : i < k then (w ⟨i, hi⟩).val else 0

/-- All grid points within `d` grid units of some prefix of the word. -/
def gridWalkCover {k : ℕ} (w : Fin k → GridStep) (d : ℕ) : Finset GridIndex :=
  (Finset.range (k + 1)).biUnion fun j => gridBox (gridPrefix w j) d d

theorem card_gridWalkCover_le {k : ℕ} (w : Fin k → GridStep) (d : ℕ) :
    (gridWalkCover w d).card ≤ (k + 1) * ((2 * d + 1) * (2 * d + 1)) := by
  refine (Finset.card_biUnion_le).trans ?_
  simp only [card_gridBox, Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_id, le_refl]

theorem card_gridStep : Fintype.card GridStep = 9 := by
  rw [Fintype.card_coe, card_gridBox]

private theorem gridPrefix_of_steps {k : ℕ} (a : ℕ → GridIndex) (ha : a 0 = 0)
    (w : Fin k → GridStep) (hw : ∀ i : Fin k, (w i).val = a (i.val + 1) - a i.val)
    {j : ℕ} (hj : j ≤ k) : gridPrefix w j = a j := by
  induction j with
  | zero => simpa only [gridPrefix, Finset.range_zero, Finset.sum_empty] using ha.symm
  | succ j ih =>
    rw [gridPrefix, Finset.sum_range_succ, ← gridPrefix, dite_eq_left (by omega : j < k), hw,
      ih (by omega), add_sub_cancel]

/-- Every curve of length at most `kh` starting at the origin has a word
whose cover contains the centers of all radius-`R` balls visited by it. -/
theorem exists_gridWalkCover_of_curve (h : ℝ) (hh : 0 < h) {k d : ℕ} {R : ℝ}
    (hR : R + h ≤ h * d) (γ : RectifiableCurve (Pt 1)) (hStart : γ.toFun 0 = 0)
    (hLength : γ.length.toReal ≤ h * k) :
    ∃ w : Fin k → GridStep, ∀ i : GridIndex,
      (∃ t ∈ Icc (0 : ℝ) 1, dist (γ.toFun t) (gridPoint h i) ≤ R) →
        i ∈ gridWalkCover w d := by
  let L := γ.length.toReal
  let ℓ := fun j : ℕ => min (h * j) L
  let a := fun j => gridFloor h (γ.natural (ℓ j))
  have hℓ (j : ℕ) : ℓ j ∈ Icc 0 L :=
    ⟨le_min (by positivity) ENNReal.toReal_nonneg, min_le_right _ _⟩
  have hStep (j : ℕ) : dist (γ.natural (ℓ (j + 1))) (γ.natural (ℓ j)) ≤ h * (1 : ℕ) := by
    have hDist := γ.lipschitzOnWith_natural.dist_le_mul (ℓ (j + 1)) (hℓ (j + 1)) (ℓ j) (hℓ j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hDist
    have hmono : ℓ j ≤ ℓ (j + 1) := by
      dsimp only [ℓ]
      gcongr
      omega
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hDist
    rw [Nat.cast_one, mul_one]
    refine hDist.trans ?_
    dsimp only [ℓ]
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rcases le_total L (h * j) with hj | hj
    · rw [min_eq_right hj, min_eq_right (hj.trans (le_add_of_nonneg_right hh.le)), sub_self]
      exact hh.le
    · rw [min_eq_left hj]
      exact sub_le_iff_le_add.mpr ((min_le_left _ _).trans_eq (add_comm _ _))
  have hStart' : a 0 = 0 := by
    have hnat := γ.natural_cumulativeLength (t := 0) (by simp)
    rw [γ.cumulativeLength_of_nonpos le_rfl, hStart] at hnat
    simp [a, ℓ, min_eq_left (show 0 ≤ L from ENNReal.toReal_nonneg), hnat, gridFloor, trv]
  let w : Fin k → GridStep := fun j => ⟨a (j.val + 1) - a j.val, by
    have hNear := (mem_gridBox_iff _ _ 1 1).mp
      (gridFloor_mem_gridBox_of_dist h hh (hStep j.val))
    rw [mem_gridBox_iff]
    simpa only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero] using hNear⟩
  refine ⟨w, ?_⟩
  rintro i ⟨t, ht, hVisit⟩
  let s := γ.cumulativeLength t
  have hs0 : 0 ≤ s := by
    have hmono := γ.monotone_cumulativeLength ht.1
    rwa [γ.cumulativeLength_of_nonpos le_rfl] at hmono
  have hsL : s ≤ L := by
    have hmono := γ.monotone_cumulativeLength ht.2
    rwa [γ.cumulativeLength_of_one_le le_rfl] at hmono
  let j := ⌊s / h⌋₊
  have hfloor := Nat.floor_le (div_nonneg hs0 hh.le)
  have hfloor' := Nat.lt_floor_add_one (s / h)
  have hjS : h * j ≤ s := by
    have h := (le_div_iff₀ hh).mp hfloor
    simpa only [j, mul_comm] using h
  have hjK : j ≤ k := by
    exact_mod_cast (le_of_mul_le_mul_left ((hjS.trans hsL).trans hLength) hh)
  have hjℓ : ℓ j = h * j := min_eq_left (hjS.trans hsL)
  have hjFrac : s - ℓ j ≤ h := by
    have hs := (div_lt_iff₀ hh).mp hfloor'
    rw [hjℓ]
    dsimp only [j]
    linarith only [show s < h * (⌊s / h⌋₊ : ℝ) + h by
      simpa only [mul_comm _ h, mul_add, mul_one] using hs]
  have hDist := γ.lipschitzOnWith_natural.dist_le_mul _ ⟨hs0, hsL⟩ _ (hℓ j)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    ((min_le_left _ _).trans hjS)), γ.natural_cumulativeLength ht] at hDist
  have hNear : dist (gridPoint h i) (γ.natural (ℓ j)) ≤ h * d := calc
    _ ≤ dist (gridPoint h i) (γ.toFun t) + dist (γ.toFun t) (γ.natural (ℓ j)) := dist_triangle _ _ _
    _ ≤ R + h := add_le_add (by simpa only [dist_comm] using hVisit) (hDist.trans hjFrac)
    _ ≤ _ := hR
  have hMem := gridFloor_mem_gridBox_of_dist h hh hNear
  rw [gridFloor_gridPoint h hh] at hMem
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  rwa [gridPrefix_of_steps a hStart' w (fun _ => rfl) hjK]

end FPPFluctuations.PolyLower
