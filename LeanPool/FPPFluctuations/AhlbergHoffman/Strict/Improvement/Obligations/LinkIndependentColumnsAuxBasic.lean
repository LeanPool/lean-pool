/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux

/-!
# Helpers for `link_independent_columns`: the geometry of a column

The link `X_{j,k}` reads only inputs in the strip `{|u - j d| ≤ 50}` of the plane (in the coordinate
`u` of the basis
`(v, B)`), whatever the row and the phase. This file collects the geometry: the coordinate `u` as a
linear form of
the frame coordinates, the strips (`columnRegion`) and their pairwise disjointness at spacing `128`,
the position of
the nominal point of a grid road at scale `n ≥ K_lat`, the containment of the radius-eleven tube, of
the gauge windows
and of the edges of an admissible crossing in the strip, and the bound on the nominal level of an
occurrence whose
vertex lies in the band of the row.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.LinkIndependentColumnsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The coordinate `u = x̂₀ - s x̂₁` of the basis `(v, B)` as a linear form of the frame
coordinates.
-/
noncomputable def uOf (g : RoadGeometry f) (z : Plane) : ℝ :=
  g.frame z 0 - (g.s : ℝ) * g.frame z 1

theorem uOf_add (g : RoadGeometry f) (z w : Plane) : uOf g (z + w) = uOf g z + uOf g w := by
  simp only [uOf, map_add, Pi.add_apply]; ring

theorem uOf_sub (g : RoadGeometry f) (z w : Plane) : uOf g (z - w) = uOf g z - uOf g w := by
  simp only [uOf, map_sub, Pi.sub_apply]; ring

theorem uOf_smul (g : RoadGeometry f) (c : ℝ) (z : Plane) : uOf g (c • z) = c * uOf g z := by
  simp only [uOf, map_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem s_pos (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h : (g.s : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr g.s_lt
  simpa using h

theorem d_pos (g : RoadGeometry f) : (15 / 16 : ℝ) < 1 - (g.s : ℝ) ^ 2 := by
  have h0 := s_pos g
  have h1 := s_lt g
  nlinarith

theorem d_le_one (g : RoadGeometry f) : 1 - (g.s : ℝ) ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (g.s : ℝ)]

theorem uyCoord_zero (g : RoadGeometry f) (z : Plane) : uyCoord g z 0 = uOf g z := by
  have hd : (1 - (g.s : ℝ) ^ 2) ≠ 0 := (by linarith [d_pos g] : (0 : ℝ) < 1 - (g.s : ℝ) ^ 2).ne'
  simp only [uyCoord, abCoord, uOf]
  simp only [Matrix.cons_val_zero]
  field_simp

theorem uyCoord_one (g : RoadGeometry f) (z : Plane) : uyCoord g z 1 = g.frame z 1 := by
  have hd : (1 - (g.s : ℝ) ^ 2) ≠ 0 := (by linarith [d_pos g] : (0 : ℝ) < 1 - (g.s : ℝ) ^ 2).ne'
  simp only [uyCoord, abCoord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem frame_directionB' (g : RoadGeometry f) :
    g.frame (directionB g) 0 = g.s ∧ g.frame (directionB g) 1 = 1 := by
  simp [directionB, frameW, frameV]

theorem uOf_directionB (g : RoadGeometry f) : uOf g (directionB g) = 0 := by
  obtain ⟨h0, h1⟩ := frame_directionB' g
  simp [uOf, h0, h1]

/-- The absolute value of `u` is at most `|x̂₀| + s |x̂₁|`, hence at most `5/4` of the oblique norm.
-/
theorem abs_uOf_le (g : RoadGeometry f) (z : Plane) : |uOf g z| ≤ 5 / 4 * ‖g.frame z‖ := by
  have h0 : |g.frame z 0| ≤ ‖g.frame z‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (g.frame z) 0
  have h1 : |g.frame z 1| ≤ ‖g.frame z‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (g.frame z) 1
  have hs0 := s_pos g
  have hs1 := s_lt g
  unfold uOf
  calc |g.frame z 0 - (g.s : ℝ) * g.frame z 1| ≤ |g.frame z 0| + |(g.s : ℝ) * g.frame z 1| :=
    abs_sub _ _
    _ = |g.frame z 0| + (g.s : ℝ) * |g.frame z 1| := by rw [abs_mul, abs_of_pos hs0]
    _ ≤ 5 / 4 * ‖g.frame z‖ := by nlinarith [abs_nonneg (g.frame z 1)]

/-- The strip of microscopic locations within `50` of the column `j` in the coordinate `u` (scaled
by `1/n`).
-/
def columnRegion (g : RoadGeometry f) (n : ℕ+) (j : ℤ) : Set Plane :=
  {y | |uOf g ((1 / (n : ℝ)) • y) - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ 50}

/-- Strips of columns at distance at least `128` are disjoint. -/
theorem columnRegion_disjoint (g : RoadGeometry f) (n : ℕ+) {j j' : ℤ} (h : 128 ≤ |j - j'|) :
    Disjoint (columnRegion g n j) (columnRegion g n j') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  simp only [columnRegion, Set.mem_ofPred_eq] at hy hy'
  have hd := d_pos g
  have hj : (128 : ℝ) ≤ |(j : ℝ) - j'| := by
    have : ((|j - j'| : ℤ) : ℝ) = |(j : ℝ) - j'| := by push_cast; rfl
    rw [← this]; exact_mod_cast h
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hy1', hy2'⟩ := abs_le.mp hy'
  rcases le_abs'.mp hj with hj | hj
  · have h3 : 128 * (1 - (g.s : ℝ) ^ 2) ≤ -((j : ℝ) - j') * (1 - (g.s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · have h3 : 128 * (1 - (g.s : ℝ) ^ 2) ≤ ((j : ℝ) - j') * (1 - (g.s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hj (by linarith)
    nlinarith

/-- Rounding an origin to the lattice moves it by at most `2` in the oblique norm, at scale `n ≥
K_lat`.
-/
theorem frame_floor_sub_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) (w : Plane) :
    ‖g.frame ((1 / (n : ℝ)) • (toPlane (latticeFloor w) - w))‖ ≤ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hvec : toPlane (latticeFloor w) - w =
      ((⌊w 0⌋ : ℝ) - w 0) • toPlane (1, 0) + ((⌊w 1⌋ : ℝ) - w 1) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane, latticeFloor]
  have h0 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
  have h1 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
  have hK : 0 ≤ latticeConstant g := (norm_nonneg _).trans h0
  have hf0 : |((⌊w 0⌋ : ℝ) - w 0)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le (w 0), Int.lt_floor_add_one (w 0)]
  have hf1 : |((⌊w 1⌋ : ℝ) - w 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le (w 1), Int.lt_floor_add_one (w 1)]
  rw [hvec]
  simp only [map_smul, map_add]
  rw [norm_smul]
  have hnorm : ‖((⌊w 0⌋ : ℝ) - w 0) • g.frame (toPlane (1, 0)) + ((⌊w 1⌋ : ℝ) - w 1) • g.frame
    (toPlane (0, 1))‖ ≤
      2 * (n : ℝ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hKn : latticeConstant g ≤ (n : ℝ) := hn
    nlinarith [abs_nonneg ((⌊w 0⌋ : ℝ) - w 0), abs_nonneg ((⌊w 1⌋ : ℝ) - w 1), norm_nonneg (g.frame
      (toPlane (1, 0))),
      norm_nonneg (g.frame (toPlane (0, 1)))]
  rw [Real.norm_of_nonneg (by positivity)]
  calc 1 / (n : ℝ) * ‖((⌊w 0⌋ : ℝ) - w 0) • g.frame (toPlane (1, 0)) +
        ((⌊w 1⌋ : ℝ) - w 1) • g.frame (toPlane (0, 1))‖ ≤ 1 / (n : ℝ) * (2 * (n : ℝ)) := by gcongr
    _ = 2 := by field_simp

/-- The grid road of the `B`-type through the column `i` at phase `φ` is a `B`-copy. -/
theorem gridRoad_isB (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i : ℤ) : (gridRoad g n φ (true,
  i)).isB = true := by
  simp [gridRoad]

theorem gridRoad_label (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i : ℤ) :
    (gridRoad g n φ (true, i)).label = (true, i) := by
  simp [gridRoad]

theorem copyDirection_gridRoad (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i : ℤ) :
    copyDirection g (gridRoad g n φ (true, i)) = directionB g := by
  simp [copyDirection, gridRoad]

/-- The scaled microscopic shift of the grid road is within `2` of its exact origin in the oblique
norm.
-/
theorem frame_shift_sub_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) (φ : ℝ) (i :
  ℤ) :
    ‖g.frame ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift -
      ((i : ℝ) • directionA g + φ • directionB g))‖ ≤ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h := frame_floor_sub_le g n hn ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g))
  have hvec : (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift -
      ((i : ℝ) • directionA g + φ • directionB g) =
      (1 / (n : ℝ)) • (toPlane (latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB
        g))) -
        (n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) := by
    simp only [gridRoad, ite_true, smul_sub, smul_smul]
    rw [one_div, inv_mul_cancel₀ hnpos.ne', one_smul]
  rw [hvec]
  exact h

theorem frame_directionA' (g : RoadGeometry f) :
    g.frame (directionA g) 0 = 1 ∧ g.frame (directionA g) 1 = g.s := by
  simp [directionA, frameW, frameV]

theorem uOf_directionA (g : RoadGeometry f) : uOf g (directionA g) = 1 - (g.s : ℝ) ^ 2 := by
  obtain ⟨h0, h1⟩ := frame_directionA' g
  simp [uOf, h0, h1]; ring

/-- The `u`-coordinate of the scaled shift of the grid road of column `i` is within `3` of `i d`. -/
theorem abs_uOf_shift_sub_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) (φ : ℝ) (i
  : ℤ) :
    |uOf g ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift) - (i : ℝ) * (1 - (g.s : ℝ) ^
      2)| ≤ 3 := by
  have h := frame_shift_sub_le g n hn φ i
  generalize (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift = w at h ⊢
  have h2 := (abs_uOf_le g (w - ((i : ℝ) • directionA g + φ • directionB g))).trans
    (by gcongr : 5 / 4 * ‖g.frame (w - ((i : ℝ) • directionA g + φ • directionB g))‖ ≤ 5 / 4 * 2)
  rw [uOf_sub, uOf_add, uOf_smul, uOf_smul, uOf_directionA, uOf_directionB] at h2
  have : uOf g w - (i : ℝ) * (1 - (g.s : ℝ) ^ 2) =
      uOf g w - ((i : ℝ) * (1 - (g.s : ℝ) ^ 2) + φ * 0) := by ring
  rw [this]
  linarith [h2]

/-- The second frame coordinate of the scaled shift is within `2` of `i s + φ`. -/
theorem abs_frame_shift_one_sub_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤
  n) (φ : ℝ) (i : ℤ) :
    |g.frame ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift) 1 - ((i : ℝ) * g.s + φ)| ≤
      2 := by
  have h := frame_shift_sub_le g n hn φ i
  have h1 : |g.frame ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift -
      ((i : ℝ) • directionA g + φ • directionB g)) 1| ≤ 2 := by
    refine le_trans ?_ h
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (g.frame ((1 / (n : ℝ)) • toPlane (gridRoad g n
      φ (true, i)).shift -
      ((i : ℝ) • directionA g + φ • directionB g))) 1
  obtain ⟨a0, a1⟩ := frame_directionA' g
  obtain ⟨b0, b1⟩ := frame_directionB' g
  simpa [map_sub, map_add, map_smul, a1, b1] using h1

theorem copyNominal_gridRoad (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i : ℤ) (t : ℝ) :
    copyNominal g n (gridRoad g n φ (true, i)) t =
      (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift + t • directionB g := by
  rw [copyNominal, copyDirection_gridRoad]

/-- The `u`-coordinate of the nominal point of the grid road of column `i` is within `3` of `i d`,
at every level.
-/
theorem abs_uOf_nominal_sub_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤
  n) (φ : ℝ) (i : ℤ) (t : ℝ) :
    |uOf g (copyNominal g n (gridRoad g n φ (true, i)) t) - (i : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ 3 := by
  have h := abs_uOf_shift_sub_le g n hn φ i
  rw [copyNominal_gridRoad]
  generalize (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift = S at h ⊢
  rw [uOf_add, uOf_smul, uOf_directionB, mul_zero, add_zero]
  exact h

/-- The radius-eleven tube of a grid road in column `i` over any window of levels lies in the strip
of a column
`j` with `|i - j| ≤ 1`. -/
theorem copyTube_subset (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) (φ : ℝ) {i j : ℤ}
    (hij : |(i : ℝ) - j| ≤ 1) (A B : ℝ) :
    CopyWindowLocal.copyTube g n (gridRoad g n φ (true, i)) A B ⊆ columnRegion g n j := by
  rintro y ⟨t, -, ht⟩
  simp only [columnRegion, Set.mem_ofPred_eq]
  have h1 := abs_uOf_nominal_sub_le g n hn φ i t
  have h2 := abs_uOf_le g ((1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n φ (true, i)) t)
  rw [uOf_sub] at h2
  have h3 : |uOf g ((1 / (n : ℝ)) • y) - uOf g (copyNominal g n (gridRoad g n φ (true, i)) t)| ≤ 5 /
  4 * 11 :=
    h2.trans (by gcongr)
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp h3
  have h6 := abs_le.mp hij
  have hd := d_pos g
  have hd1 := d_le_one g
  rw [abs_le]
  constructor <;> nlinarith

/-- The gauge windows of a grid road in column `i` lie in the strip of a column `j` with `|i - j| ≤
1`.
-/
theorem gaugeWindow_subset (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) (φ : ℝ) {i j :
ℤ}
    (hij : |(i : ℝ) - j| ≤ 1) (i' : ℤ) :
    gaugeWindow g n (gridRoad g n φ (true, i)) i' ⊆ columnRegion g n j := by
  intro y hy
  simp only [gaugeWindow, Set.mem_ofPred_eq] at hy
  simp only [columnRegion, Set.mem_ofPred_eq]
  have h1 := abs_uOf_nominal_sub_le g n hn φ i i'
  let u := (1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n φ (true, i)) i'
  have hab : |abCoord g u 0| ≤ 40 :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (abCoord g u) 0 :
      |abCoord g u 0| ≤ ‖abCoord g u‖).trans hy
  have hu : uOf g ((1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n φ (true, i)) i') =
      (1 - (g.s : ℝ) ^ 2) * abCoord g ((1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n φ (true,
      i)) i') 0 := by
    rw [← uyCoord_zero]; simp [uyCoord]
  have hd := d_pos g
  have hd1 := d_le_one g
  have h3 : |uOf g ((1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n φ (true, i)) i')| ≤ 40 := by
    rw [hu, abs_mul, abs_of_pos (by linarith)]
    nlinarith [abs_nonneg (abCoord g ((1 / (n : ℝ)) • y - copyNominal g n (gridRoad g n φ (true, i))
    i') 0)]
  rw [uOf_sub] at h3
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp h3
  have h6 := abs_le.mp hij
  rw [abs_le]
  constructor <;> nlinarith

/-- The midpoint of an edge between two points of the band of column `j` lies in the strip of `j`.
-/
theorem edgeMidpoint_mem_columnRegion (g : RoadGeometry f) (n : ℕ+) (j : ℤ) {e : Edge} {a b : ℤ × ℤ}
    (he : e.val = s(a, b))
    (ha : (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane a) 0
    ∧
      uyCoord g ((1 / (n : ℝ)) • toPlane a) 0 ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance
      g)
    (hb : (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane b) 0
    ∧
      uyCoord g ((1 / (n : ℝ)) • toPlane b) 0 ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance
      g) :
    edgeMidpoint e ∈ columnRegion g n j := by
  rw [CopyWindowLocal.edgeMidpoint_eq he]
  simp only [columnRegion, Set.mem_ofPred_eq]
  rw [uyCoord_zero] at ha hb
  have hmid : (1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b) =
      (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane a) + (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane b) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hmid]
  generalize (1 / (n : ℝ)) • toPlane a = A at *
  generalize (1 / (n : ℝ)) • toPlane b = B at *
  rw [uOf_add, uOf_smul, uOf_smul]
  have hd := d_pos g
  have hd1 := d_le_one g
  have hs0 := s_pos g
  have hs1 := s_lt g
  have hba : backAllowance g = (g.s : ℝ) / 20 := rfl
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- Walking one step along an occurrence index gives the lattice point as `walkPoint`. -/
theorem walkPoint_intCast (p : ParametrizedWalk) (a : ℤ) : walkPoint p (a : ℝ) = toPlane (p.val.1 a)
:= by
  simp [walkPoint]

/-- An occurrence of a tracking copy whose vertex lies in the band of row `k` has nominal level
within `3` of the
level `y_k - i s - φ` of the center of the row. -/
theorem abs_clock_sub_le {P : Measure Config} [IsProbabilityMeasure P] {g : RoadGeometry f} {n : ℕ+}
    (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (φ : ℝ) (i k : ℤ) (x : World π.U (Bool × ℤ))
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n φ (true, i)) x)
    u -
      (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift -
      (copyWalk π (gridRoad g n φ (true, i)) x).val.2 u • copyDirection g (gridRoad g n φ
          (true, i)))‖
      ≤
        (g.s : ℝ) / 1000)
    (a : ℤ)
    (hband : |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, i)) x).val.1
        a))
    1 -
      rowHeight g k| ≤ bandWidth g) :
    |(copyWalk π (gridRoad g n φ (true, i)) x).val.2 a - (rowHeight g k - (i : ℝ) *
        (g.s : ℝ) - φ)| ≤
    3 := by
  have ht := htrack (a : ℝ)
  rw [walkPoint_intCast, copyDirection_gridRoad] at ht
  rw [uyCoord_one] at hband
  obtain ⟨b0, b1⟩ := frame_directionB' g
  have h2 := abs_frame_shift_one_sub_le g n hn φ i
  generalize (1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, i)) x).val.1 a) = V
    at ht hband
  generalize (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, i)).shift = S at ht h2
  generalize (copyWalk π (gridRoad g n φ (true, i)) x).val.2 a = τ at ht ⊢
  have h1 := (norm_le_pi_norm (g.frame (V - S - τ • directionB g)) 1).trans ht
  rw [Real.norm_eq_abs] at h1
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b1, mul_one] at h1
  have hs0 := s_pos g
  have hs1 := s_lt g
  have hbw : bandWidth g = (g.s : ℝ) / 50 := rfl
  rw [hbw] at hband
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨h3a, h3b⟩ := abs_le.mp hband
  rw [abs_le]
  constructor <;> linarith

end AhlbergHoffman.Strict.Improvement.LinkIndependentColumnsAux
