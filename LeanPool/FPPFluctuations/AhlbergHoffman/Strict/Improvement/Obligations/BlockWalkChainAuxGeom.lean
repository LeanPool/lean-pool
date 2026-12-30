/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux

/-!
# Helpers for `blockWalk_chain`: positions of the walls and of `G`, the retained band and windows

Source: Part V, Section 9.1 ("Every traveled bond is physical", `block:strip`), Part V, Section 9.3
("These are physical forward
journeys", `block:offer-region`).

For a world `y` of the grid, the walk of the wall `W_j` has `ξ₁ ≈ j` and `ξ₂ ≈ φ + (nominal clock)`
and the walk of
`G` has `ξ₁ ≈ (nominal clock)` and `ξ₂ ≈ 0`, within `tol = 3 s / 1000` (the tracking radius `r = s /
1000`, the
conversion to `(A, B)` coordinates, and the rounding of the wall origin for `n` large). This is
`WallOK`, `LongOK`.

* `node_bounds`: at the canonical intersection `c_j` the clock of `G` is within `2 tol` of `j` and
the height of the wall
  is within `2 tol` of `0`.
* `wallSeg_retained_*`, `longSeg_retained_*`, `crossing_retained_*`: the edges of a wall segment, a
segment of `G` and an
  admissible crossing lie in the retained band of the primary completion (`|ξ₂| ≤ 3s/5`, Part V,
  Section 9.1) or of the alternative
  completion (`|ξ₁ - e| ≤ L` or `|y - f_t(ξ₁)| ≤ s`, Part V, Section 9.3).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

open WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The tolerance `3 s / 1000` of the positions of the roads in `(A, B)` coordinates. -/
noncomputable def tol (g : RoadGeometry f) : ℝ := 3 * ((g.s : ℝ) / 1000)

/-- The height `φ + clock` of the occurrence coordinate `u` on the wall `W_j`: the `ξ₂`-coordinate
of its nominal point.
-/
noncomputable def hgt (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) (u : ℝ) : ℝ :=
  φ + (copyWalk π (wall g n φ j) y).val.2 u

/-- The wall `W_j` in the world `y` has `ξ₁ ≈ j` and `ξ₂ ≈ height` within `tol`. -/
def WallOK (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) : Prop :=
  ∀ u : ℝ,
    |abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) u) 0 - (j : ℝ)| ≤ tol g ∧
    |abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) u) 1 - hgt π φ j y u| ≤
      tol g

/-- The longitudinal road `G` in the world `y` has `ξ₁ ≈ clock` and `ξ₂ ≈ 0` within `tol`. -/
def LongOK (π : RoadPair P g n) (y : World π.U (Bool × ℤ)) : Prop :=
  ∀ u : ℝ,
    |abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (longRoad g n) y) u) 0 -
      (copyWalk π (longRoad g n) y).val.2 u| ≤ tol g ∧
    |abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (longRoad g n) y) u) 1| ≤ tol g

theorem tol_pos (g : RoadGeometry f) : 0 < tol g := by
  unfold tol; have := s_pos_real g; positivity

theorem toPlane_zero_zero : toPlane ((0 : ℤ), (0 : ℤ)) = 0 := by
  ext i; fin_cases i <;> simp [toPlane]

/-- The tracking of `G` gives `LongOK`. -/
theorem longOK_of_tracking (π : RoadPair P g n) (y : World π.U (Bool × ℤ))
    (htr : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (longRoad g n) y) u -
      (1 / (n : ℝ)) • toPlane (longRoad g n).shift - (copyWalk π (longRoad g n) y).val.2 u •
        copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000) : LongOK π y := by
  intro u
  have hsh : (longRoad g n).shift = (0, 0) := by simp [longRoad, gridRoad, latticeFloor]
  have hdir : copyDirection g (longRoad g n) = directionA g := by simp [copyDirection, longRoad,
    gridRoad]
  have h := htr u
  rw [hsh, hdir, toPlane_zero_zero, smul_zero, sub_zero] at h
  set Z := (1 / (n : ℝ)) • walkPoint (copyWalk π (longRoad g n) y) u
  set c := (copyWalk π (longRoad g n) y).val.2 u
  have hs := s_pos_real g
  have hZ : abCoord g Z = abCoord g (Z - c • directionA g) + c • ![1, 0] := by
    rw [abCoord_sub, abCoord_smul g c (directionA g), abCoord_directionA]; abel
  have e0 : abCoord g Z 0 - c = abCoord g (Z - c • directionA g) 0 := by
    rw [hZ]; simp
  have e1 : abCoord g Z 1 = abCoord g (Z - c • directionA g) 1 := by
    rw [hZ]; simp
  have hb := abCoord_apply_abs_le g (Z - c • directionA g)
  have hb0 := hb 0
  have hb1 := hb 1
  unfold tol
  rw [e0, e1]
  constructor <;> linarith

/-- The tracking of the wall `W_j` gives `WallOK`, once `n` is large (the rounding of the wall
origin is below `r`).
-/
theorem wallOK_of_tracking (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ))
    (hn : 4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ((g.s : ℝ) / 1000) ≤ (n : ℝ))
    (htr : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) u -
      (1 / (n : ℝ)) • toPlane (wall g n φ j).shift - (copyWalk π (wall g n φ j) y).val.2 u •
        copyDirection g (wall g n φ j))‖ ≤ (g.s : ℝ) / 1000) : WallOK π φ j y := by
  intro u
  have hs := s_pos_real g
  have hε : 0 < (g.s : ℝ) / 1000 := by positivity
  set ε : ℝ := (g.s : ℝ) / 1000 with hεdef
  set C : ℝ := ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  set X : Plane := (n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g) with hX
  have hshift : (wall g n φ j).shift = latticeFloor X := by simp [wall, gridRoad, hX]
  have hdir : copyDirection g (wall g n φ j) = directionB g := by simp [copyDirection, wall,
    gridRoad]
  have h := htr u
  rw [hdir] at h
  set Z : Plane := (1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) u with hZdef
  set c : ℝ := (copyWalk π (wall g n φ j) y).val.2 u with hcdef
  set e : Plane := Z - (1 / (n : ℝ)) • toPlane (wall g n φ j).shift - c • directionB g with he
  set w : Plane := (1 / (n : ℝ)) • toPlane (wall g n φ j).shift -
    ((j : ℝ) • directionA g + φ • directionB g) with hw
  have hww : w = (1 / (n : ℝ)) • (toPlane (latticeFloor X) - X) := by
    rw [hw, hshift, hX, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hnpos.ne']
    module
  have hwn : ‖g.frame w‖ ≤ ε / 2 := by
    have h1 : ‖g.frame w‖ ≤ (1 / (n : ℝ)) * (C * 2) := by
      rw [hww, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ((g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_toPlane_latticeFloor_sub_le X) hC0)
    have h2 : (1 / (n : ℝ)) * (4 * (C + 1)) ≤ ε := by
      rw [div_le_iff₀ hε] at hn
      rw [one_div, inv_mul_le_iff₀ hnpos]
      linarith
    nlinarith [mul_nonneg hC0 (one_div_pos.2 hnpos).le]
  have hy : Z = e + w + (j : ℝ) • directionA g + (φ + c) • directionB g := by
    rw [he, hw]
    module
  have hab : abCoord g Z = abCoord g e + abCoord g w + (j : ℝ) • ![1, 0] + (φ + c) • ![0, 1] := by
    rw [hy, abCoord_add, abCoord_add, abCoord_add, abCoord_smul g (j : ℝ), abCoord_smul g (φ + c),
      abCoord_directionA, abCoord_directionB]
  have hE : ∀ i, |abCoord g e i| ≤ 2 * ε := fun i =>
    (abCoord_apply_abs_le g e i).trans (by linarith)
  have hW : ∀ i, |abCoord g w i| ≤ ε := fun i =>
    (abCoord_apply_abs_le g w i).trans (by linarith)
  have e0 : abCoord g Z 0 - (j : ℝ) = abCoord g e 0 + abCoord g w 0 := by
    rw [hab]; simp [Matrix.vecHead, Matrix.vecTail]
  have e1 : abCoord g Z 1 - (φ + c) = abCoord g e 1 + abCoord g w 1 := by
    rw [hab]; simp [Matrix.vecHead, Matrix.vecTail]
  have hE0 := hE 0
  have hE1 := hE 1
  have hW0 := hW 0
  have hW1 := hW 1
  have htol : tol g = 3 * ε := rfl
  have hh : hgt π φ j y u = φ + c := rfl
  rw [hh, htol]
  rw [e0, e1]
  constructor
  · exact (abs_add_le _ _).trans (by linarith)
  · exact (abs_add_le _ _).trans (by linarith)

/-! ### The common vertex of `G` and a wall -/

/-- At the canonical intersection `c_j = (g_j, w_j)` of `G` and `W_j` the clock of `G` is within `2
tol` of `j` and the
height of the wall is within `2 tol` of `0`. -/
theorem node_bounds (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ))
    (hG : LongOK π y) (hW : WallOK π φ j y) {gj wj : ℤ}
    (h : crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) y = some (gj, wj))
    :
    (copyWalk π (wall g n φ j) y).val.1 wj = (copyWalk π (longRoad g n) y).val.1 gj ∧
    |(copyWalk π (longRoad g n) y).val.2 (gj : ℝ) - j| ≤ 2 * tol g ∧ |hgt π φ j y (wj : ℝ)| ≤ 2 *
        tol
    g := by
  have hv := crossingVertex_props π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) y h
  refine ⟨hv, ?_⟩
  have a := hG (gj : ℝ)
  have b := hW (wj : ℝ)
  rw [walkPoint_intCast, ← hv] at a
  rw [walkPoint_intCast] at b
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  rw [abs_le] at a0 a1 b0 b1
  constructor
  · rw [abs_le]; constructor <;> linarith [a0.1, a0.2, b0.1, b0.2]
  · rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]

/-! ### Retained edges -/

/-- A property of the darts of a walk: each lies in the edge set `E`. -/
def DartsIn (E : Set Edge) (w : AnyWalk) : Prop :=
  ∀ d ∈ w.2.2.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E

theorem DartsIn.of_append {E : Set Edge} {u v w : AnyWalk} (h : u.append? v = some w) (hu : DartsIn
E u)
    (hv : DartsIn E v) : DartsIn E w := by
  intro d hd
  rcases append?_darts h hd with h' | h'
  · exact hu d h'
  · exact hv d h'

theorem DartsIn.of_darts_sub {E : Set Edge} {u w : AnyWalk} (hu : DartsIn E u)
    (h : ∀ d ∈ w.2.2.darts, d ∈ u.2.2.darts) : DartsIn E w := fun d hd => hu d (h d hd)

theorem edgeMidpoint_eq' {e : Edge} {a b : ℤ × ℤ} (h : e.val = s(a, b)) :
    edgeMidpoint e = midpoint ℝ (toPlane a) (toPlane b) := by
  unfold edgeMidpoint
  rw [h, Sym2.lift_mk]

theorem edgeMidpoint_occEdge (p : ParametrizedWalk) (i : ℤ) :
    edgeMidpoint (occEdge p i) = walkPoint p ((i : ℝ) + 1 / 2) := by
  rw [walkPoint_intCast_add_half]
  exact edgeMidpoint_eq' rfl

/-- The darts of a segment lie in `E` if the occurrence edges between its ends do. -/
theorem occSegment_dartsIn (E : Set Edge) (p : ParametrizedWalk) {a b : ℤ} {w : AnyWalk}
    (h : occSegment p a b = some w) (hE : ∀ i : ℤ, a ≤ i → i < b → occEdge p i ∈ E) : DartsIn E w :=
    by
  intro d hd
  obtain ⟨i, h1, h2, h3⟩ := occSegment_darts p h hd
  have : (⟨d.edge, d.edge_mem⟩ : Edge) = occEdge p i := Subtype.ext h3
  rw [this]
  exact hE i h1 h2

theorem clock_mono (p : ParametrizedWalk) {x y : ℝ} (h : x ≤ y) : p.val.2 x ≤ p.val.2 y :=
    p.property.2.1 h

/-- An edge of the primary completion's band. -/
theorem mem_retained_primary_iff (L : ℕ) (e : Edge) :
    e ∈ retainedEdges g n L .primary ↔
      |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 1| ≤ 3 * (g.s : ℝ) / 5 := Iff.rfl

/-- All edges of `G` (in any segment) lie in the band retained by the primary completion. -/
theorem longSeg_dartsIn_primary (π : RoadPair P g n) (y : World π.U (Bool × ℤ)) (L : ℕ) (hG : LongOK
π y)
    {a b : ℤ} {w : AnyWalk} (h : occSegment (copyWalk π (longRoad g n) y) a b = some w) :
    DartsIn (retainedEdges g n L .primary) w := by
  refine occSegment_dartsIn _ _ h fun i _ _ => ?_
  rw [mem_retained_primary_iff, edgeMidpoint_occEdge]
  have h1 := (hG ((i : ℝ) + 1 / 2)).2
  have hs := s_pos_real g
  have : tol g ≤ 3 * (g.s : ℝ) / 5 := by unfold tol; linarith
  exact h1.trans this

/-- The edges of a wall segment whose heights stay in the band `|ξ₂| ≤ 3s/5 - tol` lie in the band
retained by the
primary completion. -/
theorem wallSeg_dartsIn_primary (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) (L :
ℕ)
    (hW : WallOK π φ j y) {a b : ℤ} {w : AnyWalk}
    (h : occSegment (copyWalk π (wall g n φ j) y) a b = some w)
    (ha : -(3 * (g.s : ℝ) / 5 - tol g) ≤ hgt π φ j y (a : ℝ))
    (hb : hgt π φ j y (b : ℝ) ≤ 3 * (g.s : ℝ) / 5 - tol g) :
    DartsIn (retainedEdges g n L .primary) w := by
  refine occSegment_dartsIn _ _ h fun i hai hib => ?_
  rw [mem_retained_primary_iff, edgeMidpoint_occEdge]
  have h1 := (hW ((i : ℝ) + 1 / 2)).2
  have hai' : (a : ℝ) ≤ (i : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ i := by exact_mod_cast hai
    linarith
  have hib' : (i : ℝ) + 1 / 2 ≤ (b : ℝ) := by
    have : (i : ℝ) + 1 ≤ b := by exact_mod_cast hib
    linarith
  have m1 := clock_mono (copyWalk π (wall g n φ j) y) hai'
  have m2 := clock_mono (copyWalk π (wall g n φ j) y) hib'
  have e1 : hgt π φ j y (a : ℝ) ≤ hgt π φ j y ((i : ℝ) + 1 / 2) := by unfold hgt; linarith
  have e2 : hgt π φ j y ((i : ℝ) + 1 / 2) ≤ hgt π φ j y (b : ℝ) := by unfold hgt; linarith
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- The edges of a wall segment next to the end `e` lie in the end window retained by the
alternative completion.
-/
theorem wallSeg_dartsIn_offer_end (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) (L
: ℕ)
    (m : ℤ) (c : Fin 4) (hW : WallOK π φ j y) {a b : ℤ} {w : AnyWalk}
    (h : occSegment (copyWalk π (wall g n φ j) y) a b = some w) {e : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) (hLe : |(j : ℝ) - e| + tol g ≤ L) :
    DartsIn (retainedEdges g n L (.offer m c)) w := by
  refine occSegment_dartsIn _ _ h fun i _ _ => ?_
  have h1 := (hW ((i : ℝ) + 1 / 2)).1
  have h3 : |abCoord g ((1 / (n : ℝ)) • edgeMidpoint (occEdge (copyWalk π (wall g n φ j) y) i)) 0 -
  (e : ℝ)| ≤ L := by
    rw [edgeMidpoint_occEdge]
    calc _ = |(abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) ((i : ℝ) + 1 / 2))
    0 - j) +
          ((j : ℝ) - e)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ L := by linarith
  change _ ∨ _ ∨ _
  rcases he with rfl | rfl
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)

/-- The edges of a segment of `G` with nominal levels in the end window lie in the window retained
by the alternative
completion. -/
theorem longSeg_dartsIn_offer_end (π : RoadPair P g n) (y : World π.U (Bool × ℤ)) (L : ℕ)
    (m : ℤ) (c : Fin 4) (hG : LongOK π y) {a b : ℤ} {w : AnyWalk}
    (h : occSegment (copyWalk π (longRoad g n) y) a b = some w) {e : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (ha : (e : ℝ) - L + tol g ≤ (copyWalk π (longRoad g n) y).val.2 (a : ℝ))
    (hb : (copyWalk π (longRoad g n) y).val.2 (b : ℝ) ≤ (e : ℝ) + L - tol g) :
    DartsIn (retainedEdges g n L (.offer m c)) w := by
  refine occSegment_dartsIn _ _ h fun i hai hib => ?_
  have h1 := (hG ((i : ℝ) + 1 / 2)).1
  have hai' : (a : ℝ) ≤ (i : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ i := by exact_mod_cast hai
    linarith
  have hib' : (i : ℝ) + 1 / 2 ≤ (b : ℝ) := by
    have : (i : ℝ) + 1 ≤ b := by exact_mod_cast hib
    linarith
  have m1 := clock_mono (copyWalk π (longRoad g n) y) hai'
  have m2 := clock_mono (copyWalk π (longRoad g n) y) hib'
  have h3 : |abCoord g ((1 / (n : ℝ)) • edgeMidpoint (occEdge (copyWalk π (longRoad g n) y) i)) 0 -
  (e : ℝ)| ≤ L := by
    rw [edgeMidpoint_occEdge]
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  change _ ∨ _ ∨ _
  rcases he with rfl | rfl
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)

/-- The edges of a wall segment whose heights lie within `s/2` of the nominal row of the column stay
in the strip
`|y - f_t(ξ₁)| ≤ s` retained by the alternative completion. -/
theorem wallSeg_dartsIn_offer_mid (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) (L
: ℕ)
    (m : ℤ) (c : Fin 4) (hW : WallOK π φ j y) (hs1 : (g.s : ℝ) < 1 / 10) {a b : ℤ} {w : AnyWalk}
    (h : occSegment (copyWalk π (wall g n φ j) y) a b = some w)
    (ha : offerRow g (pairEnds L m c).1 (j : ℝ) - (g.s : ℝ) * j - (g.s : ℝ) / 2 ≤ hgt π φ j y (a :
    ℝ))
    (hb : hgt π φ j y (b : ℝ) ≤ offerRow g (pairEnds L m c).1 (j : ℝ) - (g.s : ℝ) * j + (g.s : ℝ) /
    2) :
    DartsIn (retainedEdges g n L (.offer m c)) w := by
  have hs0 := s_pos_real g
  refine occSegment_dartsIn _ _ h fun i hai hib => ?_
  have hW' := hW ((i : ℝ) + 1 / 2)
  have hai' : (a : ℝ) ≤ (i : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ i := by exact_mod_cast hai
    linarith
  have hib' : (i : ℝ) + 1 / 2 ≤ (b : ℝ) := by
    have : (i : ℝ) + 1 ≤ b := by exact_mod_cast hib
    linarith
  have m1 := clock_mono (copyWalk π (wall g n φ j) y) hai'
  have m2 := clock_mono (copyWalk π (wall g n φ j) y) hib'
  have e1 : hgt π φ j y (a : ℝ) ≤ hgt π φ j y ((i : ℝ) + 1 / 2) := by unfold hgt; linarith
  have e2 : hgt π φ j y ((i : ℝ) + 1 / 2) ≤ hgt π φ j y (b : ℝ) := by unfold hgt; linarith
  change _ ∨ _ ∨ _
  right; right
  rw [edgeMidpoint_occEdge]
  set X1 := abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) ((i : ℝ) + 1 / 2)) 0
  with hX1
  set X2 := abCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) ((i : ℝ) + 1 / 2)) 1
  with hX2
  have hu : uyCoord g ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) y) ((i : ℝ) + 1 / 2)) 1
  =
      X2 + (g.s : ℝ) * X1 := by simp [uyCoord, hX1, hX2]
  rw [hu]
  obtain ⟨hW1, hW2⟩ := hW'
  rw [abs_le] at hW1 hW2
  have ht : tol g = 3 * ((g.s : ℝ) / 1000) := rfl
  unfold offerRow
  rw [abs_le]
  have hd1 : X1 = j + (X1 - j) := by ring
  have h1 : (g.s : ℝ) * (X1 - j) ≤ (g.s : ℝ) * tol g := mul_le_mul_of_nonneg_left hW1.2 hs0.le
  have h2 : -((g.s : ℝ) * tol g) ≤ (g.s : ℝ) * (X1 - j) := by
    have := mul_le_mul_of_nonneg_left hW1.1 hs0.le
    linarith
  unfold offerRow at ha hb
  have hst : (g.s : ℝ) * tol g ≤ tol g / 10 := by
    have := tol_pos g
    nlinarith
  constructor <;> nlinarith [tol_pos g]

/-! ### Admissible crossings -/

theorem uyCoord_zero_ab (g : RoadGeometry f) (z : Plane) :
    uyCoord g z 0 = (1 - (g.s : ℝ) ^ 2) * abCoord g z 0 := by simp [uyCoord]

theorem uyCoord_one_ab (g : RoadGeometry f) (z : Plane) :
    uyCoord g z 1 = abCoord g z 1 + (g.s : ℝ) * abCoord g z 0 := by simp [uyCoord]

theorem abCoord_scaled_midpoint (g : RoadGeometry f) (n : ℕ+) (a b : ℤ × ℤ) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b)) i =
      (abCoord g ((1 / (n : ℝ)) • toPlane a) i + abCoord g ((1 / (n : ℝ)) • toPlane b) i) / 2 := by
  have : (1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b) =
      (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane a + (1 / (n : ℝ)) • toPlane b) := by
    rw [midpoint_eq_smul_add]
    simp only [invOf_eq_inv]
    module
  rw [this, abCoord_smul, abCoord_add]
  simp
  ring

/-- The `(A, B)` coordinates of the scaled vertices of an admissible crossing: with `X₁ = ξ₁`, `X₂ =
ξ₂`, the height
`X₂ + s X₁` is within `s/50` of the row and `X₁ ∈ [j - s/19, j + 1 + s/19]`. -/
def CrossBand (g : RoadGeometry f) (j : ℤ) (k : ℤ) (X₁ X₂ : ℝ) : Prop :=
  |X₂ + (g.s : ℝ) * X₁ - rowHeight g k| ≤ (g.s : ℝ) / 50 ∧ (j : ℝ) - (g.s : ℝ) / 19 ≤ X₁ ∧
    X₁ ≤ (j : ℝ) + 1 + (g.s : ℝ) / 19

theorem CrossBand.mid {g : RoadGeometry f} {j k : ℤ} {X₁ X₂ Y₁ Y₂ : ℝ} (h : CrossBand g j k X₁ X₂)
    (h' : CrossBand g j k Y₁ Y₂) : CrossBand g j k ((X₁ + Y₁) / 2) ((X₂ + Y₂) / 2) := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  rw [abs_le] at a1 b1
  refine ⟨?_, by linarith, by linarith⟩
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]

/-- The vertices of an admissible crossing satisfy `CrossBand` (the horizontal range `[jd - s/20,
(j+1)d + s/20]` of
`u = d ξ₁` gives `ξ₁ ∈ [j - s/19, j + 1 + s/19]` for `s < 1/10`, `d = 1 - s²`). -/
theorem crossBand_of_admissible (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hγ : IsAdmissibleCrossing g n φ j k γ) (hs1 : (g.s : ℝ) < 1 / 10) {v : ℤ × ℤ} (hv : v ∈
    γ.support) :
    CrossBand g j k (abCoord g ((1 / (n : ℝ)) • toPlane v) 0) (abCoord g ((1 / (n : ℝ)) • toPlane v)
    1) := by
  have hs0 := s_pos_real g
  obtain ⟨h1, h2, h3⟩ := hγ.1 v hv
  rw [uyCoord_one_ab] at h1
  rw [uyCoord_zero_ab] at h2 h3
  unfold backAllowance at h2 h3
  set X1 := abCoord g ((1 / (n : ℝ)) • toPlane v) 0
  set X2 := abCoord g ((1 / (n : ℝ)) • toPlane v) 1
  have hd : (99 : ℝ) / 100 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  refine ⟨by unfold bandWidth at h1; exact h1, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 1 - (g.s : ℝ) ^ 2)]
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 1 - (g.s : ℝ) ^ 2)]

/-- The midpoint of each dart of an admissible crossing satisfies `CrossBand`. -/
theorem crossBand_mid_dart (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hγ : IsAdmissibleCrossing g n φ j k γ) (hs1 : (g.s : ℝ) < 1 / 10) {d : grid.Dart}
    (hd : d ∈ γ.darts) :
    CrossBand g j k (abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane d.toProd.1) (toPlane
    d.toProd.2)) 0)
      (abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane d.toProd.1) (toPlane d.toProd.2)) 1) := by
  have h1 := crossBand_of_admissible n φ j k γ hγ hs1 (γ.dart_fst_mem_support_of_mem_darts hd)
  have h2 := crossBand_of_admissible n φ j k γ hγ hs1 (γ.dart_snd_mem_support_of_mem_darts hd)
  rw [abCoord_scaled_midpoint, abCoord_scaled_midpoint]
  exact h1.mid h2

theorem primary_arith {s Yk X₁ X₂ j : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 10)
    (H1 : |X₂ + s * X₁ - Yk| ≤ s / 50) (H2 : j - s / 19 ≤ X₁) (H3 : X₁ ≤ j + 1 + s / 19)
    (hlo : 7 * s / 16 ≤ Yk - s * j) (hhi : Yk - s * j ≤ 9 * s / 16) : |X₂| ≤ 3 * s / 5 := by
  rw [abs_le] at H1 ⊢
  have a1 := mul_nonneg hs0.le (sub_nonneg.2 H2)
  have a2 := mul_nonneg hs0.le (sub_nonneg.2 H3)
  have hss : s * s ≤ s / 10 := by nlinarith
  constructor <;> nlinarith [H1.1, H1.2]

theorem offer_arith {s t X₁ X₂ j : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 10)
    (H1 : |X₂ + s * X₁ - s * ((t + 1) + (j - (t + 1) + 1) / 4)| ≤ s / 50) (H2 : j - s / 19 ≤ X₁)
    (H3 : X₁ ≤ j + 1 + s / 19) :
    |X₂ + s * X₁ - s * ((t + 1) + (X₁ - (t + 1) + 1) / 4)| ≤ s := by
  rw [abs_le] at H1 ⊢
  have a1 := mul_nonneg hs0.le (sub_nonneg.2 H2)
  have a2 := mul_nonneg hs0.le (sub_nonneg.2 H3)
  have hss : s * s ≤ s / 10 := by nlinarith
  constructor <;> nlinarith [H1.1, H1.2]

/-- The edges of an admissible crossing at a row between `7s/16` and `9s/16` above the nominal
height of the column
lie in the band `|ξ₂| ≤ 3s/5` retained by the primary completion (Part V, Section 9.1). -/
theorem crossing_dartsIn_primary (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ} (γ : grid.Walk a b) (L :
ℕ)
    (hγ : IsAdmissibleCrossing g n φ j k γ) (hs1 : (g.s : ℝ) < 1 / 10)
    (hlo : 7 * (g.s : ℝ) / 16 ≤ rowHeight g k - (g.s : ℝ) * j)
    (hhi : rowHeight g k - (g.s : ℝ) * j ≤ 9 * (g.s : ℝ) / 16) :
    DartsIn (retainedEdges g n L .primary) (⟨a, b, γ⟩ : AnyWalk) := by
  intro d hd
  have hb := crossBand_mid_dart n φ j k γ hγ hs1 hd
  rw [mem_retained_primary_iff, edgeMidpoint_eq' (a := d.toProd.1) (b := d.toProd.2) rfl]
  exact primary_arith (s_pos_real g) hs1 hb.1 hb.2.1 hb.2.2 hlo hhi

/-- The edges of an admissible crossing at the row `y_j = f_t(j)` lie in the strip `|y - f_t(ξ₁)| ≤
s` retained by the
alternative completion (Part V, Section 9.3). -/
theorem crossing_dartsIn_offer (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ} (γ : grid.Walk a b) (L : ℕ)
    (m : ℤ) (c : Fin 4) (hγ : IsAdmissibleCrossing g n φ j k γ) (hs1 : (g.s : ℝ) < 1 / 10)
    (hrow : rowHeight g k = offerRow g (pairEnds L m c).1 (j : ℝ)) :
    DartsIn (retainedEdges g n L (.offer m c)) (⟨a, b, γ⟩ : AnyWalk) := by
  intro d hd
  have hb := crossBand_mid_dart n φ j k γ hγ hs1 hd
  unfold CrossBand at hb
  rw [hrow] at hb
  change _ ∨ _ ∨ _
  right; right
  rw [edgeMidpoint_eq' (a := d.toProd.1) (b := d.toProd.2) rfl, uyCoord_one_ab]
  unfold offerRow at hb ⊢
  exact offer_arith (s_pos_real g) hs1 hb.1 hb.2.1 hb.2.2

/-! ### Heights of the endpoints of a crossing and the order of occurrences -/

/-- A lower height is an earlier occurrence on the wall. -/
theorem idx_le_of_hgt_lt (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) {a b : ℤ}
    (h : hgt π φ j y (a : ℝ) < hgt π φ j y (b : ℝ)) : a ≤ b := by
  by_contra hba
  rw [not_le] at hba
  have : (b : ℝ) ≤ a := by exact_mod_cast hba.le
  have := clock_mono (copyWalk π (wall g n φ j) y) this
  unfold hgt at h
  linarith

/-- A lower clock is an earlier occurrence of `G`. -/
theorem idx_le_of_clock_lt (π : RoadPair P g n) (y : World π.U (Bool × ℤ)) {a b : ℤ}
    (h : (copyWalk π (longRoad g n) y).val.2 (a : ℝ) < (copyWalk π (longRoad g n) y).val.2
        (b : ℝ)) : a
    ≤ b := by
  by_contra hba
  rw [not_le] at hba
  have : (b : ℝ) ≤ a := by exact_mod_cast hba.le
  have := clock_mono (copyWalk π (longRoad g n) y) this
  linarith

/-- The two ends of an admissible crossing at the row `k`: the heights of the wall occurrences
differ from the height
`y_k - s j` (resp. `y_k - s (j + 1)`) of the row above the nominal point of the wall by at most
  `s/40`. -/
theorem crossing_endpoint_heights (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (y : World π.U (Bool × ℤ))
    (hs1 : (g.s : ℝ) < 1 / 10) (hW0 : WallOK π φ j y) (hW1 : WallOK π φ (j + 1) y)
    (t : CrossingTriple π φ j y) (hγ : IsAdmissibleCrossing g n φ j k t.2.2) :
    |hgt π φ j y (t.1 : ℝ) + (g.s : ℝ) * j - rowHeight g k| ≤ (g.s : ℝ) / 40 ∧
    |hgt π φ (j + 1) y (t.2.1 : ℝ) + (g.s : ℝ) * ((j : ℝ) + 1) - rowHeight g k| ≤ (g.s : ℝ) / 40 :=
    by
  have hs0 := s_pos_real g
  have hss : (g.s : ℝ) * (g.s : ℝ) ≤ (g.s : ℝ) / 10 := by nlinarith
  have b0 := crossBand_of_admissible n φ j k t.2.2 hγ hs1 t.2.2.start_mem_support
  have b1 := crossBand_of_admissible n φ j k t.2.2 hγ hs1 t.2.2.end_mem_support
  have w0 := hW0 (t.1 : ℝ)
  have w1 := hW1 (t.2.1 : ℝ)
  rw [walkPoint_intCast] at w0 w1
  have e0 : (copyWalk π (gridRoad g n φ (true, j)) y).val.1 t.1 =
      (copyWalk π (wall g n φ j) y).val.1 t.1 := rfl
  have e1 : (copyWalk π (gridRoad g n φ (true, j + 1)) y).val.1 t.2.1 =
      (copyWalk π (wall g n φ (j + 1)) y).val.1 t.2.1 := rfl
  rw [e0] at b0
  rw [e1] at b1
  obtain ⟨b00, b01, b02⟩ := b0
  obtain ⟨b10, b11, b12⟩ := b1
  obtain ⟨w00, w01⟩ := w0
  obtain ⟨w10, w11⟩ := w1
  have ht : tol g = 3 * ((g.s : ℝ) / 1000) := rfl
  rw [abs_le] at b00 b10 w00 w01 w10 w11 ⊢
  rw [abs_le]
  push_cast at w10 w11
  have p1 := mul_nonneg hs0.le (sub_nonneg.2 w00.1)
  have p2 := mul_nonneg hs0.le (sub_nonneg.2 w00.2)
  have p3 := mul_nonneg hs0.le (sub_nonneg.2 w10.1)
  have p4 := mul_nonneg hs0.le (sub_nonneg.2 w10.2)
  constructor
  · constructor <;> nlinarith [b00.1, b00.2, w01.1, w01.2]
  · constructor <;> nlinarith [b10.1, b10.2, w11.1, w11.2]

end AhlbergHoffman.Strict.Improvement.BlockWalkChainAux
