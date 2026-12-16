/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux

/-!
# Helpers for `gridJourney_local`: the grid roads miss every central observation

Source: Part V, Section 7.1 ("The lines through the sides of these squares form a grid of roads.
Their portions and their corner
records read only inputs outside all central observations."). The nominal origins of the grid roads
are rounded
(`latticeFloor`, error below `2 K_lat / n ≤ 2` in the oblique norm), so the `(A,B)` coordinates of a
point of the radius-`11`
tube (`copyTube`) of a grid road differ from the road's nominal coordinate by at most `18`. The
observation boxes of the
aligned lattice (`S ∣ z'₁ - c₁`, `S ∣ z'₂ - c₂`) are at transverse distance at least `S/2 - r_obs -
1` from the roads on the
half-way lines, and `S/2 - r_obs - 1 > 18` for `100 (r_obs + r₀) < S`, `r₀ ≥ 1`.

* `frame_rounding_le`: the rounded origin of a grid road is within oblique distance `2` of the exact
one.
* `tube_transverse_A`, `tube_transverse_B`: transverse `(A,B)` coordinate of a point of a tube.
* `mergeWorld_compl`: merging along `I` is merging the other way along the complement.
* `copyTube_not_mem_A`, `copyTube_not_mem_B`: the tube of an aligned grid road misses the union of
the central
  observation regions.
* `copyParameterAt_add_A`, `copyParameterAt_add_B`: the nominal parameter of a copy moves with the
crossing point.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The `(A,B)` coordinates are additive. -/
theorem abCoord_add' (g : RoadGeometry f) (y w : Plane) (i : Fin 2) :
    abCoord g (y + w) i = abCoord g y i + abCoord g w i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- The rounded origin `latticeFloor (n x)` of a grid road is within oblique distance `2` of `n x`,
in scaled
coordinates, for `n ≥ K_lat`. -/
theorem frame_rounding_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) (x : Plane) :
    ‖g.frame ((1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • x)) - x)‖ ≤ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  set d : Plane := (n : ℝ) • x - toPlane (latticeFloor ((n : ℝ) • x)) with hd
  have hvec : (1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • x)) - x = -((1 / (n : ℝ)) • d) := by
    ext i
    simp only [hd, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp
    ring
  have hd0 : 0 ≤ d 0 ∧ d 0 ≤ 1 := by
    have key : d 0 = Int.fract ((n : ℝ) * x 0) := by
      simp [hd, toPlane, latticeFloor]
    rw [key]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hd1 : 0 ≤ d 1 ∧ d 1 ≤ 1 := by
    have key : d 1 = Int.fract ((n : ℝ) * x 1) := by
      simp [hd, toPlane, latticeFloor]
    rw [key]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hdec : d = d 0 • toPlane (1, 0) + d 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have hfd : ‖g.frame d‖ ≤ 2 * latticeConstant g := by
    rw [hdec, map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
    have h1 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
    have e0 : |d 0| ≤ 1 := by rw [abs_of_nonneg hd0.1]; exact hd0.2
    have e1 : |d 1| ≤ 1 := by rw [abs_of_nonneg hd1.1]; exact hd1.2
    have := norm_nonneg (g.frame (toPlane (1, 0)))
    have := norm_nonneg (g.frame (toPlane (0, 1)))
    calc |d 0| * ‖g.frame (toPlane (1, 0))‖ + |d 1| * ‖g.frame (toPlane (0, 1))‖
        ≤ 1 * latticeConstant g + 1 * latticeConstant g := by gcongr
      _ = 2 * latticeConstant g := by ring
  rw [hvec, map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / (n : ℝ) * ‖g.frame d‖ ≤ 1 / (n : ℝ) * (2 * (n : ℝ)) := by
        gcongr
        linarith
    _ = 2 := by field_simp

/-- A point of the radius-`11` tube of the `A`-grid-road on `ξ₂ = j` has transverse coordinate
within `18` of `j`.
-/
theorem tube_transverse_A (hn : latticeConstant g ≤ n) (j : ℤ) {A B : ℝ} {y : Plane}
    (hy : y ∈ copyTube g n (gridRoad g n 0 (false, j)) A B) :
    |abCoord g ((1 / (n : ℝ)) • y) 1 - j| ≤ 18 := by
  obtain ⟨t, -, ht⟩ := hy
  have hc : gridRoad g n 0 (false, j) =
      ⟨false, latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g)), (false, j)⟩ := by
    simp [gridRoad]
  rw [hc] at ht
  simp only [copyNominal, copyDirection, Bool.cond_false] at ht
  have hr := frame_rounding_le g n hn ((j : ℝ) • directionB g)
  set z := toPlane (latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g))) with hz
  have hy_eq : (1 / (n : ℝ)) • y =
      ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionA g)) +
        ((1 / (n : ℝ)) • z - (j : ℝ) • directionB g) + t • directionA g + (j : ℝ) • directionB g :=
        by
    abel
  have h1 := abCoord_le g ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionA g)) 1
  have h2 := abCoord_le g ((1 / (n : ℝ)) • z - (j : ℝ) • directionB g) 1
  have hcoord : abCoord g ((1 / (n : ℝ)) • y) 1 - j =
      abCoord g ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionA g)) 1 +
        abCoord g ((1 / (n : ℝ)) • z - (j : ℝ) • directionB g) 1 := by
    conv_lhs => rw [hy_eq]
    simp only [abCoord_add', coord_smul, coord_A, coord_B]
    simp
  rw [hcoord]
  have h3 := abs_add_le (abCoord g ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionA g)) 1)
    (abCoord g ((1 / (n : ℝ)) • z - (j : ℝ) • directionB g) 1)
  linarith

/-- A point of the radius-`11` tube of the `B`-grid-road on `ξ₁ = i` has transverse coordinate
within `18` of `i`.
-/
theorem tube_transverse_B (hn : latticeConstant g ≤ n) (i : ℤ) {A B : ℝ} {y : Plane}
    (hy : y ∈ copyTube g n (gridRoad g n 0 (true, i)) A B) :
    |abCoord g ((1 / (n : ℝ)) • y) 0 - i| ≤ 18 := by
  obtain ⟨t, -, ht⟩ := hy
  have hc : gridRoad g n 0 (true, i) =
      ⟨true, latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)), (true, i)⟩
      := by
    simp [gridRoad]
  rw [hc] at ht
  simp only [copyNominal, copyDirection, Bool.cond_true] at ht
  have hr := frame_rounding_le g n hn ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)
  set z := toPlane (latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g + (0 : ℝ) • directionB g))) with
  hz
  have hy_eq : (1 / (n : ℝ)) • y =
      ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionB g)) +
        ((1 / (n : ℝ)) • z - ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)) + t • directionB g +
          (i : ℝ) • directionA g := by
    module
  have h1 := abCoord_le g ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionB g)) 0
  have h2 := abCoord_le g
    ((1 / (n : ℝ)) • z - ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)) 0
  have hcoord : abCoord g ((1 / (n : ℝ)) • y) 0 - i =
      abCoord g ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionB g)) 0 +
        abCoord g ((1 / (n : ℝ)) • z - ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)) 0 := by
    conv_lhs => rw [hy_eq]
    simp only [abCoord_add', coord_smul, coord_A, coord_B]
    simp
  rw [hcoord]
  have h3 := abs_add_le
    (abCoord g ((1 / (n : ℝ)) • y - ((1 / (n : ℝ)) • z + t • directionB g)) 0)
    (abCoord g ((1 / (n : ℝ)) • z - ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)) 0)
  linarith

/-- Merging along `I` is merging the other way along the complement of `I`. -/
theorem mergeWorld_compl {U : PrivateField} {Λ : Type} (I : Set Plane) (x y : World U Λ) :
    mergeWorld I x y = mergeWorld Iᶜ y x := by
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
  => ?_))
  · by_cases hm : edgeMidpoint e ∈ I <;> simp [mergeWorld, hm]
  · by_cases hm : U.location i ∈ I <;> simp [mergeWorld, hm]
  · by_cases hm : edgeMidpoint e ∈ I <;> simp [mergeWorld, hm]

/-- Along the half-way lines of the lattice `c + S ℤ`, an integer coordinate is at distance at least
`S / 2` from every
lattice coordinate. -/
theorem half_way_far {S : ℕ} {a c d : ℤ} (ha : (S : ℤ) ∣ a - c - ((S / 2 : ℕ) : ℤ)) (hd : (S : ℤ) ∣
d - c) :
    ((S / 2 : ℕ) : ℤ) ≤ a - d ∨ a - d ≤ -((S / 2 : ℕ) : ℤ) := by
  obtain ⟨m1, hm1⟩ := ha
  obtain ⟨m2, hm2⟩ := hd
  have e : a - d = ((S / 2 : ℕ) : ℤ) + (S : ℤ) * (m1 - m2) := by linarith
  have hS2 : 2 * ((S / 2 : ℕ) : ℤ) ≤ S := by omega
  have hS0 : (0 : ℤ) ≤ S := by omega
  rcases le_or_gt 0 (m1 - m2) with h | h
  · left
    nlinarith [mul_nonneg hS0 h]
  · right
    have : (m1 - m2) ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left this hS0]

/-- The tube of an aligned `A`-grid road misses the central observation regions. -/
theorem copyTube_not_mem_A (hn : latticeConstant g ≤ n) {S rObs : ℕ} (hS : 100 * rObs + 101 ≤ S)
    (c : ℤ × ℤ) (j : ℤ) (hj : (S : ℤ) ∣ j - c.2 - ((S / 2 : ℕ) : ℤ)) (A B : ℝ) {y : Plane}
    (hy : y ∈ copyTube g n (gridRoad g n 0 (false, j)) A B) :
    y ∉ ⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2},
      observationRegion g n rObs z' := by
  intro hmem
  simp only [mem_iUnion] at hmem
  obtain ⟨z', ⟨-, hz2⟩, hobs⟩ := hmem
  have h1 := abs_le.mp (tube_transverse_A hn j hy)
  have h2 := hobs 1
  simp only [cellCoord, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
  have hH : 50 * rObs + 50 ≤ S / 2 := by omega
  have hHR : (50 * (rObs : ℝ) + 50) ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hH
  rcases half_way_far hj hz2 with h | h
  · have h' : (((S / 2 : ℕ) : ℤ) : ℝ) ≤ ((j - z'.2 : ℤ) : ℝ) := Int.cast_le.mpr h
    simp only [Int.cast_natCast, Int.cast_sub] at h'
    have : (0 : ℝ) ≤ rObs := Nat.cast_nonneg rObs
    linarith [h2.2]
  · have h' : ((j - z'.2 : ℤ) : ℝ) ≤ ((-((S / 2 : ℕ) : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_neg] at h'
    have : (0 : ℝ) ≤ rObs := Nat.cast_nonneg rObs
    linarith [h2.1]

/-- The tube of an aligned `B`-grid road misses the central observation regions. -/
theorem copyTube_not_mem_B (hn : latticeConstant g ≤ n) {S rObs : ℕ} (hS : 100 * rObs + 101 ≤ S)
    (c : ℤ × ℤ) (i : ℤ) (hi : (S : ℤ) ∣ i - c.1 - ((S / 2 : ℕ) : ℤ)) (A B : ℝ) {y : Plane}
    (hy : y ∈ copyTube g n (gridRoad g n 0 (true, i)) A B) :
    y ∉ ⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2},
      observationRegion g n rObs z' := by
  intro hmem
  simp only [mem_iUnion] at hmem
  obtain ⟨z', ⟨hz1, -⟩, hobs⟩ := hmem
  have h1 := abs_le.mp (tube_transverse_B hn i hy)
  have h2 := hobs 0
  simp only [cellCoord, Matrix.cons_val_zero] at h2
  have hH : 50 * rObs + 50 ≤ S / 2 := by omega
  have hHR : (50 * (rObs : ℝ) + 50) ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hH
  rcases half_way_far hi hz1 with h | h
  · have h' : (((S / 2 : ℕ) : ℤ) : ℝ) ≤ ((i - z'.1 : ℤ) : ℝ) := Int.cast_le.mpr h
    simp only [Int.cast_natCast, Int.cast_sub] at h'
    have : (0 : ℝ) ≤ rObs := Nat.cast_nonneg rObs
    linarith [h2.2]
  · have h' : ((i - z'.1 : ℤ) : ℝ) ≤ ((-((S / 2 : ℕ) : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_neg] at h'
    have : (0 : ℝ) ≤ rObs := Nat.cast_nonneg rObs
    linarith [h2.1]

/-- The nominal parameter of an `A`-copy moves with the `A`-component of the crossing point. -/
theorem copyParameterAt_add_A {Λ : Type} (c : RoadCopy Λ) (hc : c.isB = false) (o : Plane) (a : ℝ) :
    copyParameterAt g n c (o + a • directionA g) = copyParameterAt g n c o + a := by
  unfold copyParameterAt
  rw [hc, Bool.cond_false,
    show o + a • directionA g - (1 / (n : ℝ)) • toPlane c.shift =
      (o - (1 / (n : ℝ)) • toPlane c.shift) + a • directionA g by abel,
    abCoord_add', coord_smul, coord_A]
  simp

/-- The nominal parameter of a `B`-copy moves with the `B`-component of the crossing point. -/
theorem copyParameterAt_add_B {Λ : Type} (c : RoadCopy Λ) (hc : c.isB = true) (o : Plane) (a : ℝ) :
    copyParameterAt g n c (o + a • directionB g) = copyParameterAt g n c o + a := by
  unfold copyParameterAt
  rw [hc, Bool.cond_true,
    show o + a • directionB g - (1 / (n : ℝ)) • toPlane c.shift =
      (o - (1 / (n : ℝ)) • toPlane c.shift) + a • directionB g by abel,
    abCoord_add', coord_smul, coord_B]
  simp

end AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux
