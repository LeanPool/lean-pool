/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxDefect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgreeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum

/-!
# Helpers for `priceDifference_small`: the strip `S` and the prepared roads

The region `R` is `1/8 ≤ ξ₁ - j ≤ 1/4`, `|y - (j + 7/16) s| ≤ s/40` (in scaled coordinates). For `n`
large relative to the
geometry, the edges with both endpoints in `R` miss the strips of the longitudinal road `G` and of
the walls
`W_j, W_{j+1}` (`geom_of_region`), and no admissible crossing of the upper row `y = (j + 9/16) s`
uses such an edge. The
endpoints of the occurrence edges of a tracked wall have `ξ₁` within a small error of the column of
the wall
(`wall_vertex_xi`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Coordinates -/

theorem abCoord_zero_eq (g : RoadGeometry f) (x : Plane) :
    abCoord g x 0 = (g.frame x 0 - (g.s : ℝ) * g.frame x 1) / (1 - (g.s : ℝ) ^ 2) := rfl

theorem abCoord_one_eq (g : RoadGeometry f) (x : Plane) :
    abCoord g x 1 = (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / (1 - (g.s : ℝ) ^ 2) := rfl

/-- The oblique norm of a vector bounds its `ξ`-coordinates from below. -/
theorem one_sub_mul_abs_abCoord_le (g : RoadGeometry f) (e : Plane) (i : Fin 2) :
    (1 - (g.s : ℝ)) * |abCoord g e i| ≤ ‖g.frame e‖ := by
  have hs := s_lt_quarter g
  have hs0 := s_pos' g
  have hd : 0 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  have h0 : |g.frame e 0| ≤ ‖g.frame e‖ := by simpa using norm_le_pi_norm (g.frame e) 0
  have h1 : |g.frame e 1| ≤ ‖g.frame e‖ := by simpa using norm_le_pi_norm (g.frame e) 1
  have key : ∀ x y : ℝ, |x| ≤ ‖g.frame e‖ → |y| ≤ ‖g.frame e‖ →
      (1 - (g.s : ℝ)) * (|x - (g.s : ℝ) * y| / (1 - (g.s : ℝ) ^ 2)) ≤ ‖g.frame e‖ := by
    intro x y hx hy
    rw [← mul_div_assoc, div_le_iff₀ hd]
    have h2 : |x - (g.s : ℝ) * y| ≤ |x| + (g.s : ℝ) * |y| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hs0]
    have h3 : |x - (g.s : ℝ) * y| ≤ (1 + (g.s : ℝ)) * ‖g.frame e‖ := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - (g.s : ℝ))
    nlinarith [norm_nonneg (g.frame e)]
  fin_cases i
  · change (1 - (g.s : ℝ)) * |abCoord g e 0| ≤ ‖g.frame e‖
    rw [abCoord_zero_eq, abs_div, abs_of_pos hd]
    exact key _ _ h0 h1
  · change (1 - (g.s : ℝ)) * |abCoord g e 1| ≤ ‖g.frame e‖
    rw [abCoord_one_eq, abs_div, abs_of_pos hd]
    exact key _ _ h1 h0

theorem abCoord_midpoint (g : RoadGeometry f) (c : ℝ) (a b : ℤ × ℤ) (i : Fin 2) :
    abCoord g (c • midpoint ℝ (toPlane a) (toPlane b)) i =
      (abCoord g (c • toPlane a) i + abCoord g (c • toPlane b) i) / 2 := by
  have : c • midpoint ℝ (toPlane a) (toPlane b) = (1 / 2 : ℝ) • (c • toPlane a + c • toPlane b) :=
    by
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [this, CommonPointExistsAux.coord_smul, abCoord_add]
  ring

theorem abCoord_edgeMidpoint (g : RoadGeometry f) (c : ℝ) {e : Edge} {a b : ℤ × ℤ} (h : e.val = s(a,
  b))
    (i : Fin 2) :
    abCoord g (c • edgeMidpoint e) i = (abCoord g (c • toPlane a) i + abCoord g (c • toPlane b) i)
      / 2 := by
  rw [CopyWindowLocal.edgeMidpoint_eq h, abCoord_midpoint]

theorem uyCoord_one_eq (g : RoadGeometry f) (x : Plane) :
    uyCoord g x 1 = abCoord g x 1 + (g.s : ℝ) * abCoord g x 0 := rfl

/-! ### The region -/

/-- A vertex of the region `R` has `ξ₁ ∈ [j + 1/8, j + 1/4]` and `ξ₂ ∈ [(3/16 - 1/40) s, (5/16 +
1/40) s]`.
-/
theorem region_coords (g : RoadGeometry f) (n : ℕ+) (j : ℤ) {R : ℤ × ℤ → Prop}
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤
          (g.s : ℝ) / 40))
    {v : ℤ × ℤ} (hv : R v) :
    (j : ℝ) + 1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 ∧
      abCoord g ((1 / (n : ℝ)) • toPlane v) 0 ≤ (j : ℝ) + 1 / 4 ∧
      (3 / 16 - 1 / 40) * (g.s : ℝ) ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 1 ∧
      abCoord g ((1 / (n : ℝ)) • toPlane v) 1 ≤ (5 / 16 + 1 / 40) * (g.s : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := (hR v).mp hv
  have hs0 := s_pos' g
  rw [uyCoord_one_eq] at h3
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  set x1 := abCoord g ((1 / (n : ℝ)) • toPlane v) 0
  set x2 := abCoord g ((1 / (n : ℝ)) • toPlane v) 1
  have h6 := mul_le_mul_of_nonneg_left (by linarith : x1 ≤ (j : ℝ) + 1 / 4) hs0.le
  have h7 := mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) + 1 / 8 ≤ x1) hs0.le
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- The edges with both endpoints in the region have their midpoint in the region. -/
theorem region_edge_coords (g : RoadGeometry f) (n : ℕ+) (j : ℤ) {R : ℤ × ℤ → Prop}
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤
          (g.s : ℝ) / 40))
    {e : Edge} (he : ∀ v ∈ e.val, R v) :
    (j : ℝ) + 1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 0 ∧
      abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 0 ≤ (j : ℝ) + 1 / 4 ∧
      (3 / 16 - 1 / 40) * (g.s : ℝ) ≤ abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 1 := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with
  | _ a b =>
    have ha := region_coords g n j hR (he a (by simp))
    have hb := region_coords g n j hR (he b (by simp))
    have h0 := abCoord_edgeMidpoint g (1 / (n : ℝ)) (e := ⟨s(a, b), he'⟩) (a := a) (b := b) rfl 0
    have h1 := abCoord_edgeMidpoint g (1 / (n : ℝ)) (e := ⟨s(a, b), he'⟩) (a := a) (b := b) rfl 1
    rw [h0, h1]
    refine ⟨by linarith [ha.1, hb.1], by linarith [ha.2.1, hb.2.1], by linarith [ha.2.2.1,
      hb.2.2.1]⟩


/-! ### The edges of the region miss the strips -/

theorem copyDirection_wall (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j : ℤ) :
    copyDirection g (gridRoad g n φ (true, j)) = directionB g := by
  simp [copyDirection, gridRoad]

theorem copyDirection_long (g : RoadGeometry f) (n : ℕ+) : copyDirection g (longRoad g n) =
  directionA g := by
  simp [copyDirection, longRoad, gridRoad]

theorem wall_origin_xi (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j : ℤ)
    (hex : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z) :
    abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift) 0 = j := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hshift : (gridRoad g n φ (true, j)).shift =
      latticeFloor ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) := by
    simp [gridRoad]
  rw [hshift, PrimaryNodeSpecAux.toPlane_latticeFloor _ hex, smul_smul, one_div, inv_mul_cancel₀
    hn, one_smul,
    abCoord_add, CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_smul,
      CommonPointExistsAux.coord_A,
    CommonPointExistsAux.coord_B]
  simp

theorem long_origin_xi (g : RoadGeometry f) (n : ℕ+) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • toPlane (longRoad g n).shift) i = 0 := by
  rw [LongRoadWalkAgreeAux.longRoad_shift, LongRoadWalkAgreeAux.toPlane_zero', smul_zero]
  fin_cases i <;> simp [abCoord]

/-- An edge whose midpoint is far from the nominal line of `c` in a coordinate that is constant
along the line
misses the strip of `c`. -/
theorem not_mem_strip {Λ : Type} (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (e : Edge) (i : Fin
2) (o : ℝ)
    (hdir : abCoord g (copyDirection g c) i = 0) (horig : abCoord g ((1 / (n : ℝ)) • toPlane
    c.shift) i = o)
    (hbig : (g.s : ℝ) / 1000 + latticeConstant g / n <
      (1 - (g.s : ℝ)) * |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) i - o|) :
    e ∉ stripEdges g n (copyDirection g c) c.shift := by
  rintro ⟨t, ht⟩
  have h1 := one_sub_mul_abs_abCoord_le g ((1 / (n : ℝ)) • edgeMidpoint e -
    ((1 / (n : ℝ)) • toPlane c.shift + t • copyDirection g c)) i
  rw [abCoord_sub, abCoord_add, CommonPointExistsAux.coord_smul g t (copyDirection g c) i, hdir,
  horig] at h1
  have h2 : (1 - (g.s : ℝ)) * |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) i - (o + t * 0)| ≤
      (g.s : ℝ) / 1000 + latticeConstant g / n := h1.trans ht
  rw [mul_zero, add_zero] at h2
  exact absurd h2 (not_le.mpr hbig)

theorem geom_of_region (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j : ℤ) {R : ℤ × ℤ → Prop}
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤ (g.s : ℝ) /
        40))
    (hex : ∀ (j' : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j' : ℝ) • directionA g + φ • directionB g))
    i = z)
    (hKs : 10 * latticeConstant g ≤ (g.s : ℝ) * n) {E : Set Edge} (hE : ∀ e ∈ E, ∀ v ∈ e.val, R v) :
    Geom g n φ j E := by
  have hs := s_lt_quarter g
  have hs0 := s_pos' g
  have hn : (0 : ℝ) < n := by positivity
  have hK : latticeConstant g / n ≤ (g.s : ℝ) / 10 := by
    rw [div_le_iff₀ hn]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨_, _, h3⟩ := region_edge_coords g n j hR (hE e he)
    refine not_mem_strip g n _ e 1 0 (by rw [copyDirection_long]; simp
    [CommonPointExistsAux.coord_A])
      (long_origin_xi g n 1) ?_
    rw [sub_zero, abs_of_nonneg (by nlinarith)]
    nlinarith
  · intro e he
    obtain ⟨h1, _, _⟩ := region_edge_coords g n j hR (hE e he)
    refine not_mem_strip g n _ e 0 j (by rw [copyDirection_wall]; simp
    [CommonPointExistsAux.coord_B])
      (wall_origin_xi g n φ j (hex j)) ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · intro e he
    obtain ⟨_, h2, _⟩ := region_edge_coords g n j hR (hE e he)
    refine not_mem_strip g n _ e 0 ((j + 1 : ℤ) : ℝ) (by rw [copyDirection_wall]; simp
    [CommonPointExistsAux.coord_B])
      (wall_origin_xi g n φ (j + 1) (hex (j + 1))) ?_
    push_cast
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · intro u v γ hγ e he hmem
    obtain ⟨e', he'⟩ := e
    induction e' using Sym2.ind with
    | _ a b =>
      have ha := (hR a).mp (hE _ he a (by simp))
      have hγa := (hγ.1 a (SimpleGraph.Walk.fst_mem_support_of_mem_edges γ hmem)).1
      rw [rowHeight_primaryRow] at hγa
      simp only [bandWidth, ite_true] at hγa
      obtain ⟨_, _, h3⟩ := ha
      obtain ⟨h4, h5⟩ := abs_le.mp h3
      obtain ⟨h6, h7⟩ := abs_le.mp hγa
      nlinarith


/-! ### The vertices of a tracked wall -/

/-- The oblique norm of a unit step of the grid is at most the lattice constant. -/
theorem frame_step_le (g : RoadGeometry f) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    ‖g.frame (toPlane v - toPlane u)‖ ≤ latticeConstant g := by
  rcases gridAdj_iff.mp h with h | h | h | h
  · have : toPlane v - toPlane u = toPlane (1, 0) := by rw [h, toPlane_add_lattice]; abel
    rw [this]; exact le_max_left _ _
  · have : toPlane v - toPlane u = toPlane (0, 1) := by rw [h, toPlane_add_lattice]; abel
    rw [this]; exact le_max_right _ _
  · have : toPlane v - toPlane u = -toPlane (1, 0) := by rw [h, toPlane_add_lattice]; abel
    rw [this, map_neg, norm_neg]; exact le_max_left _ _
  · have : toPlane v - toPlane u = -toPlane (0, 1) := by rw [h, toPlane_add_lattice]; abel
    rw [this, map_neg, norm_neg]; exact le_max_right _ _

/-- The vertices of a tracked wall are within `2 r + 3 K/n` of the column of the wall in `ξ₁`. -/
theorem wall_vertex_xi (π : RoadPair P g n) (φ : ℝ) (j : ℤ) {w : World π.U (Bool × ℤ)}
    (hex : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    (htr : Track π (gridRoad g n φ (true, j)) w) (a : ℤ) :
    |abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 a)) 0 - j|
        ≤
      2 * ((g.s : ℝ) / 1000) + 3 * latticeConstant g / n := by
  have hn : (0 : ℝ) < n := by positivity
  obtain ⟨t, ht⟩ := htr a
  have hmid : edgeMidpoint (⟨s((copyWalk π (gridRoad g n φ (true, j)) w).val.1 a,
        (copyWalk π (gridRoad g n φ (true, j)) w).val.1 (a + 1)),
        (copyWalk π (gridRoad g n φ (true, j)) w).property.1 a⟩ : Edge) =
      midpoint ℝ (toPlane ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 a))
        (toPlane ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 (a + 1))) :=
    CopyWindowLocal.edgeMidpoint_eq rfl
  rw [hmid, copyDirection_wall] at ht
  have hadj := (copyWalk π (gridRoad g n φ (true, j)) w).property.1 a
  generalize (copyWalk π (gridRoad g n φ (true, j)) w).val.1 a = u at ht hadj ⊢
  generalize (copyWalk π (gridRoad g n φ (true, j)) w).val.1 (a + 1) = v at ht hadj ⊢
  have h1 := abs_abCoord_zero_le g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v) -
    ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift + t • directionB g))
  have e1 : abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v) -
      ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift + t • directionB g)) 0 =
      abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v)) 0 - j := by
    rw [abCoord_sub, abCoord_add, CommonPointExistsAux.coord_smul g t (directionB g) 0,
      wall_origin_xi g n φ j hex, CommonPointExistsAux.coord_B]
    simp
  rw [e1] at h1
  have h2 := abs_abCoord_zero_le g (toPlane v - toPlane u)
  have h3 := frame_step_le g hadj
  have e2 : abCoord g ((1 / (n : ℝ)) • toPlane u) 0 =
      abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v)) 0 -
        (1 / (2 * (n : ℝ))) * abCoord g (toPlane v - toPlane u) 0 := by
    have : (1 / (n : ℝ)) • toPlane u = (1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v) -
        (1 / (2 * (n : ℝ))) • (toPlane v - toPlane u) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [this, abCoord_sub, CommonPointExistsAux.coord_smul g (1 / (2 * (n : ℝ))) (toPlane v -
    toPlane u) 0]
  rw [e2]
  have h4 : |(1 / (2 * (n : ℝ))) * abCoord g (toPlane v - toPlane u) 0| ≤ latticeConstant g / n :=
  by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / (2 * (n : ℝ)) * |abCoord g (toPlane v - toPlane u) 0|
        ≤ 1 / (2 * (n : ℝ)) * (2 * latticeConstant g) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)
      _ = latticeConstant g / n := by field_simp
  have h5 := abs_sub (abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v)) 0 - j)
    ((1 / (2 * (n : ℝ))) * abCoord g (toPlane v - toPlane u) 0)
  have e3 : abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v)) 0 -
      (1 / (2 * (n : ℝ))) * abCoord g (toPlane v - toPlane u) 0 - j =
      (abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane u) (toPlane v)) 0 - j) -
        (1 / (2 * (n : ℝ))) * abCoord g (toPlane v - toPlane u) 0 := by ring
  rw [e3]
  have h6 : 3 * latticeConstant g / n = 2 * (latticeConstant g / n) + latticeConstant g / n := by
    ring
  rw [h6]
  linarith

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
