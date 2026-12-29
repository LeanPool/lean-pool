/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTopAuxWord
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux

/-!
# Helpers for `link_locality`: the geometry of the square about `(jd, kσ)`

Source: Part V, Section 8.1. All coordinates are the `(u, y)` coordinates `coords g`, a continuous
linear equivalence
(`LinkLtTopAux.uyCoord_eq`). For the grid `B`-road `i` at phase `φ`, the nominal point at level `t`
has `(u, y)`
coordinates `(i d, i s + φ + t)` up to the lattice rounding `2 ‖coords g‖ / n`.

* `square`: the square `{|u - jd| ≤ R, |y - kσ| ≤ R}` of the statement.
* `wallLevel`: the level `y_k - i s - φ` of the center of row `k` on the wall `i`.
* `band_level`: a vertex occurrence of a tracked wall inside the band has its level within `1` of
`wallLevel`.
* `copyTube_subset_square`, `gaugeWindow_subset_square`: the tube of radius `11` over the levels of
a wall window and
  the gauge windows of its levels lie in the square of radius `100`.
* `edgeMidpoint_mem_square`: the edges of an admissible crossing have their midpoints in the square.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.LinkLocalityAux

open AhlbergHoffman.Strict.Improvement.LinkLtTopAux
  AhlbergHoffman.Strict.Improvement.CopyWindowLocal

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The square of half-width `R` about `(jd, kσ)` in `(u, y)` coordinates, as a set of microscopic
locations.
-/
noncomputable def square (g : RoadGeometry f) (n : ℕ+) (R : ℝ) (j k : ℤ) : Set Plane :=
  {pt : Plane | |uyCoord g ((1 / (n : ℝ)) • pt) 0 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ R ∧
    |uyCoord g ((1 / (n : ℝ)) • pt) 1 - rowHeight g k| ≤ R}

/-- The nominal level `y_k - i s - φ` of the center of row `k` on the wall `i` at phase `φ`. -/
noncomputable def wallLevel (g : RoadGeometry f) (φ : ℝ) (i k : ℤ) : ℝ :=
  rowHeight g k - (i : ℝ) * (g.s : ℝ) - φ

/-- The lattice rounding error of a wall origin, in scaled `(u, y)` coordinates. -/
noncomputable def roundErr (g : RoadGeometry f) (n : ℕ+) : ℝ :=
  2 * ‖(coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖ / n

theorem roundErr_nonneg (g : RoadGeometry f) (n : ℕ+) : 0 ≤ roundErr g n := by
  unfold roundErr; positivity

/-- The nominal point of the grid `B`-road `i` at level `t`, in `(u, y)` coordinates, up to the
lattice rounding.
-/
theorem wall_nominal_coords (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i : ℤ) (t : ℝ) :
    ∃ e0 e1 : ℝ, |e0| ≤ roundErr g n ∧ |e1| ≤ roundErr g n ∧
      coords g (copyNominal g n (gridRoad g n φ (true, i)) t) 0 = (i : ℝ) * (1 - (g.s : ℝ) ^ 2) +
        e0 ∧
      coords g (copyNominal g n (gridRoad g n φ (true, i)) t) 1 = (i : ℝ) * (g.s : ℝ) + φ + t + e1
        := by
  set X : Plane := (i : ℝ) • directionA g + φ • directionB g with hX
  have hX0 : coords g X 0 = (i : ℝ) * (1 - (g.s : ℝ) ^ 2) := by
    simp only [X, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coords_directionA,
      coords_directionB, Matrix.cons_val_zero, mul_zero, add_zero]
  have hX1 : coords g X 1 = (i : ℝ) * (g.s : ℝ) + φ := by
    simp only [X, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coords_directionA,
      coords_directionB, Matrix.cons_val_one]
    simp
  have hshift : (gridRoad g n φ (true, i)).shift = latticeFloor ((n : ℝ) • X) := by simp [gridRoad,
    X]
  have hdir : copyDirection g (gridRoad g n φ (true, i)) = directionB g := by simp [copyDirection,
    gridRoad]
  have hnom : ∀ m : Fin 2, coords g (copyNominal g n (gridRoad g n φ (true, i)) t) m =
      coordHom g n m (latticeFloor ((n : ℝ) • X)) + t * (![0, 1] : Fin 2 → ℝ) m := by
    intro m
    have h : copyNominal g n (gridRoad g n φ (true, i)) t =
        (1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • X)) + t • directionB g := by
      simp only [copyNominal, hshift, hdir]
    rw [h, map_add, Pi.add_apply]
    congr 1
    rw [map_smul, Pi.smul_apply, smul_eq_mul, coords_directionB]
  refine ⟨coordHom g n 0 (latticeFloor ((n : ℝ) • X)) - coords g X 0,
    coordHom g n 1 (latticeFloor ((n : ℝ) • X)) - coords g X 1, rounding_bound g n X 0,
    rounding_bound g n X 1, ?_, ?_⟩
  · rw [hnom 0, hX0]; simp
  · rw [hnom 1, hX1]; simp; ring

theorem s_facts (g : RoadGeometry f) :
    0 < (g.s : ℝ) ∧ (g.s : ℝ) < 1 / 4 ∧ 0 < 1 - (g.s : ℝ) ^ 2 ∧ 1 - (g.s : ℝ) ^ 2 < 1 := by
  have h0 := WallStripAux.s_pos_real g
  have h1 := WallStripAux.s_lt_real g
  exact ⟨h0, h1, by nlinarith, by nlinarith⟩

/-- A vertex occurrence of a tracked wall inside the band of row `k` has its nominal level within
`1` of the level
`wallLevel` of the row center (Part V, Section 8.1). -/
theorem band_level (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i k : ℤ) (hn : roundErr g n ≤ 1 / 2)
    (p : ParametrizedWalk)
    (ht : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) •
        toPlane (gridRoad g n φ (true, i)).shift - p.val.2 u • copyDirection g (gridRoad g n φ
            (true,
        i)))‖ ≤
        (g.s : ℝ) / 1000)
    (a : ℤ) (hband : |uyCoord g ((1 / (n : ℝ)) • toPlane (p.val.1 a)) 1 - rowHeight g k| ≤ bandWidth
    g) :
    wallLevel g φ i k - 1 ≤ p.val.2 a ∧ p.val.2 a ≤ wallLevel g φ i k + 1 := by
  obtain ⟨hs0, hs1, -, -⟩ := s_facts g
  obtain ⟨e0, e1, he0, he1, hn0, hn1⟩ := wall_nominal_coords g n φ i (p.val.2 a)
  have h := ht (a : ℝ)
  rw [WallStripAux.walkPoint_intCast] at h
  have hdir : copyDirection g (gridRoad g n φ (true, i)) = directionB g := by simp [copyDirection,
  gridRoad]
  have hE : (1 / (n : ℝ)) • toPlane (p.val.1 a) - (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true,
  i)).shift -
      p.val.2 (a : ℝ) • copyDirection g (gridRoad g n φ (true, i)) =
      (1 / (n : ℝ)) • toPlane (p.val.1 a) - copyNominal g n (gridRoad g n φ (true, i))
          (p.val.2 a) := by
    simp only [copyNominal]; abel
  rw [hE] at h
  have hb := coords_bound g ((1 / (n : ℝ)) • toPlane (p.val.1 a) -
    copyNominal g n (gridRoad g n φ (true, i)) (p.val.2 a)) 1
  rw [map_sub, Pi.sub_apply, hn1, ← uyCoord_eq] at hb
  have hb' := (abs_le.1 (hb.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))))
  have hband' := abs_le.1 hband
  have he1' := abs_le.1 he1
  unfold wallLevel at *
  unfold bandWidth at hband'
  have hn' : roundErr g n ≤ 1 / 2 := hn
  constructor <;> nlinarith [hb'.1, hb'.2, hband'.1, hband'.2, he1'.1, he1'.2]

/-- The tube of radius `11` over a window of levels near the row center lies in the square. -/
theorem copyTube_subset_square (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i j k : ℤ) (hij : i = j ∨ i =
j + 1)
    (hn : roundErr g n ≤ 1 / 2) {lo hi : ℝ} (hlo : wallLevel g φ i k - 1 ≤ lo) (hhi : hi ≤ wallLevel
    g φ i k + 1) :
    copyTube g n (gridRoad g n φ (true, i)) (lo - 1) (hi + 1 + 1) ⊆ square g n 100 j k := by
  obtain ⟨hs0, hs1, hd0, hd1⟩ := s_facts g
  rintro pt ⟨t, ht, hnorm⟩
  obtain ⟨e0, e1, he0, he1, hn0, hn1⟩ := wall_nominal_coords g n φ i t
  have hsum : coords g ((1 / (n : ℝ)) • pt) =
      coords g ((1 / (n : ℝ)) • pt - copyNominal g n (gridRoad g n φ (true, i)) t) +
        coords g (copyNominal g n (gridRoad g n φ (true, i)) t) := by
    rw [← map_add, sub_add_cancel]
  have hz := fun m => coords_bound g ((1 / (n : ℝ)) • pt - copyNominal g n (gridRoad g n φ (true,
  i)) t) m
  have hz0 := abs_le.1 ((hz 0).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 2)))
  have hz1 := abs_le.1 ((hz 1).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 2)))
  have hu : coords g ((1 / (n : ℝ)) • pt) 0 =
      coords g ((1 / (n : ℝ)) • pt - copyNominal g n (gridRoad g n φ (true, i)) t) 0 +
        ((i : ℝ) * (1 - (g.s : ℝ) ^ 2) + e0) := by
    rw [hsum, Pi.add_apply, hn0]
  have hy : coords g ((1 / (n : ℝ)) • pt) 1 =
      coords g ((1 / (n : ℝ)) • pt - copyNominal g n (gridRoad g n φ (true, i)) t) 1 +
        ((i : ℝ) * (g.s : ℝ) + φ + t + e1) := by
    rw [hsum, Pi.add_apply, hn1]
  have he0' := abs_le.1 he0
  have he1' := abs_le.1 he1
  have hn' : roundErr g n ≤ 1 / 2 := hn
  have hij' : ((i : ℝ) - j) * (1 - (g.s : ℝ) ^ 2) ≤ 1 ∧ 0 ≤ ((i : ℝ) - j) * (1 - (g.s : ℝ) ^ 2) :=
  by
    rcases hij with rfl | rfl
    · simp
    · push_cast; constructor <;> nlinarith
  unfold wallLevel at hlo hhi
  refine ⟨?_, ?_⟩
  · rw [uyCoord_eq, abs_le, hu]
    constructor <;> linarith [hij'.1, hij'.2]
  · rw [uyCoord_eq, abs_le, hy]
    unfold rowHeight at *
    constructor <;> linarith [ht.1, ht.2]

/-- The gauge windows of the levels of a window near the row center lie in the square. -/
theorem gaugeWindow_subset_square (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i j k : ℤ) (hij : i = j ∨ i
= j + 1)
    (hn : roundErr g n ≤ 1 / 2) {lo hi : ℝ} (hlo : wallLevel g φ i k - 1 ≤ lo) (hhi : hi ≤ wallLevel
    g φ i k + 1)
    (m : ℤ) (hm1 : ⌊lo⌋ ≤ m) (hm2 : m ≤ ⌊hi⌋ + 1) :
    gaugeWindow g n (gridRoad g n φ (true, i)) m ⊆ square g n 100 j k := by
  obtain ⟨hs0, hs1, hd0, hd1⟩ := s_facts g
  intro pt hpt
  have hnorm : ‖abCoord g ((1 / (n : ℝ)) • pt - copyNominal g n (gridRoad g n φ (true, i)) m)‖ ≤ 40
  := hpt
  obtain ⟨e0, e1, he0, he1, hn0, hn1⟩ := wall_nominal_coords g n φ i m
  set z := (1 / (n : ℝ)) • pt - copyNominal g n (gridRoad g n φ (true, i)) m with hzdef
  have hsum : coords g ((1 / (n : ℝ)) • pt) =
      coords g z + coords g (copyNominal g n (gridRoad g n φ (true, i)) m) := by
    rw [← map_add, hzdef, sub_add_cancel]
  have hξ0 : |abCoord g z 0| ≤ 40 := by simpa using (norm_le_pi_norm (abCoord g z) 0).trans hnorm
  have hξ1 : |abCoord g z 1| ≤ 40 := by simpa using (norm_le_pi_norm (abCoord g z) 1).trans hnorm
  have hz0 : coords g z 0 = (1 - (g.s : ℝ) ^ 2) * abCoord g z 0 := by rw [← uyCoord_eq]; rfl
  have hz1 : coords g z 1 = abCoord g z 1 + (g.s : ℝ) * abCoord g z 0 := by rw [← uyCoord_eq]; rfl
  have hξ0' := abs_le.1 hξ0
  have hξ1' := abs_le.1 hξ1
  have hu : coords g ((1 / (n : ℝ)) • pt) 0 = coords g z 0 + ((i : ℝ) * (1 - (g.s : ℝ) ^ 2) + e0) :=
  by
    rw [hsum, Pi.add_apply, hn0]
  have hy : coords g ((1 / (n : ℝ)) • pt) 1 = coords g z 1 + ((i : ℝ) * (g.s : ℝ) + φ + m + e1) :=
  by
    rw [hsum, Pi.add_apply, hn1]
  have he0' := abs_le.1 he0
  have he1' := abs_le.1 he1
  have hn' : roundErr g n ≤ 1 / 2 := hn
  have hij' : ((i : ℝ) - j) * (1 - (g.s : ℝ) ^ 2) ≤ 1 ∧ 0 ≤ ((i : ℝ) - j) * (1 - (g.s : ℝ) ^ 2) :=
  by
    rcases hij with rfl | rfl
    · simp
    · push_cast; constructor <;> nlinarith
  have hm1' : (lo - 1 : ℝ) < m := (Int.sub_one_lt_floor lo).trans_le (by exact_mod_cast hm1)
  have hm2' : (m : ℝ) ≤ hi + 1 := by
    have : (m : ℝ) ≤ ((⌊hi⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast hm2
    push_cast at this
    linarith [Int.floor_le hi]
  have hcz0 : |coords g z 0| ≤ 40 := by
    rw [hz0, abs_mul, abs_of_pos hd0]
    calc (1 - (g.s : ℝ) ^ 2) * |abCoord g z 0| ≤ 1 * |abCoord g z 0| :=
          mul_le_mul_of_nonneg_right hd1.le (abs_nonneg _)
      _ ≤ 40 := by rw [one_mul]; exact hξ0
  have hcz1 : |coords g z 1| ≤ 50 := by
    rw [hz1]
    calc |abCoord g z 1 + (g.s : ℝ) * abCoord g z 0| ≤ |abCoord g z 1| + |(g.s : ℝ) * abCoord g z 0|
    :=
          abs_add_le _ _
      _ ≤ 50 := by
          rw [abs_mul, abs_of_pos hs0]
          nlinarith [abs_nonneg (abCoord g z 0)]
  have hcz0' := abs_le.1 hcz0
  have hcz1' := abs_le.1 hcz1
  unfold wallLevel at hlo hhi
  refine ⟨?_, ?_⟩
  · change |uyCoord g ((1 / (n : ℝ)) • pt) 0 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ 100
    rw [uyCoord_eq, abs_le, hu]
    constructor <;> linarith [hij'.1, hij'.2]
  · change |uyCoord g ((1 / (n : ℝ)) • pt) 1 - rowHeight g k| ≤ 100
    rw [uyCoord_eq, abs_le, hy]
    unfold rowHeight at *
    constructor <;> linarith [hm1', hm2']

/-- The midpoint of an edge of an admissible crossing lies in the square. -/
theorem edgeMidpoint_mem_square (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ}
    (γ : grid.Walk a b) (hγ : IsAdmissibleCrossing g n φ j k γ) (d : grid.Dart) (hd : d ∈ γ.darts) :
    edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ square g n 100 j k := by
  obtain ⟨hs0, hs1, hd0, hd1⟩ := s_facts g
  have hv := hγ.1 d.fst (γ.dart_fst_mem_support_of_mem_darts hd)
  have hw := hγ.1 d.snd (γ.dart_snd_mem_support_of_mem_darts hd)
  have hmid : edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) = midpoint ℝ (toPlane d.fst) (toPlane
  d.snd) :=
    edgeMidpoint_eq (rfl : d.edge = s(d.fst, d.snd))
  have hlin : (1 / (n : ℝ)) • midpoint ℝ (toPlane d.fst) (toPlane d.snd) =
      (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane d.fst) + (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane d.snd)
      := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hu : ∀ m : Fin 2, uyCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane d.fst) (toPlane d.snd)) m =
      (1 / 2 : ℝ) * uyCoord g ((1 / (n : ℝ)) • toPlane d.fst) m +
        (1 / 2 : ℝ) * uyCoord g ((1 / (n : ℝ)) • toPlane d.snd) m := by
    intro m
    simp only [uyCoord_eq, hlin, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hv1, hv2, hv3⟩ := hv
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hv1' := abs_le.1 hv1
  have hw1' := abs_le.1 hw1
  unfold bandWidth backAllowance at *
  unfold square
  rw [hmid]
  refine ⟨?_, ?_⟩
  · change |uyCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane d.fst) (toPlane d.snd)) 0 -
      (j : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ 100
    rw [hu 0, abs_le]
    constructor <;> linarith
  · change |uyCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane d.fst) (toPlane d.snd)) 1 -
      rowHeight g k| ≤ 100
    rw [hu 1, abs_le]
    constructor <;> linarith

end AhlbergHoffman.Strict.Improvement.LinkLocalityAux
