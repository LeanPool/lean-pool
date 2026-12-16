/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkGeometryAuxBasic

/-!
Geometric bounds for longitudinal segments, wall segments and admissible alternative crossings.
The constant terminal extension of each vertex sequence is included in every bound.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux

open BlockWalkChainAux WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Coordinate `i` of the rescaled lattice vertex in the road frame. -/
noncomputable def coord (g : RoadGeometry f) (n : ℕ+) (i : Fin 2) (v : ℤ × ℤ) : ℝ :=
  abCoord g ((1 / (n : ℝ)) • toPlane v) i

theorem long_bounds (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) (hG : LongOK π x)
    {a b : ℤ} {w : AnyWalk} (hw : occSegment (copyWalk π (longRoad g n) x) a b = some w) :
    Bounds (coord g n 0) (coord g n 1) (2 * tol g) w := by
  obtain ⟨k, -, hv⟩ := segment_vertices _ hw
  have ht := (tol_pos g).le
  constructor
  · intro i
    rw [hv]
    have h := (hG ((a + (min i k : ℕ) : ℤ) : ℝ)).2
    rw [walkPoint_intCast] at h
    exact h.trans (by linarith)
  · intro i j hij
    rw [hv, hv]
    have hi := (hG ((a + (min i k : ℕ) : ℤ) : ℝ)).1
    have hj := (hG ((a + (min j k : ℕ) : ℤ) : ℝ)).1
    have hm : ((a + (min i k : ℕ) : ℤ) : ℝ) ≤ ((a + (min j k : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast (show a + (min i k : ℕ) ≤ a + (min j k : ℕ) by omega)
    have hc := clock_mono (copyWalk π (longRoad g n) x) hm
    rw [walkPoint_intCast, abs_le] at hi hj
    change _ ≤ _ + _
    dsimp only [coord]
    linarith [hi.1, hi.2, hj.1, hj.2]

theorem wall_bounds (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (x : World π.U (Bool × ℤ))
    (hW : WallOK π φ j x) {a b : ℤ} {w : AnyWalk}
    (hw : occSegment (copyWalk π (wall g n φ j) x) a b = some w) {B : ℝ}
    (ha : -B ≤ hgt π φ j x (a : ℝ)) (hb : hgt π φ j x (b : ℝ) ≤ B) :
    Bounds (coord g n 0) (coord g n 1) (B + 2 * tol g) w := by
  obtain ⟨k, hbk, hv⟩ := segment_vertices _ hw
  have hab : (a : ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
  have hmono := clock_mono (copyWalk π (wall g n φ j) x) hab
  have hB : 0 ≤ B := by unfold hgt at ha hb; linarith
  constructor
  · intro i
    rw [hv]
    have h := (hW ((a + (min i k : ℕ) : ℤ) : ℝ)).2
    rw [walkPoint_intCast, abs_le] at h
    have h1 : (a : ℝ) ≤ ((a + (min i k : ℕ) : ℤ) : ℝ) := by exact_mod_cast (show a ≤ a + (min i k :
      ℕ) by omega)
    have h2 : ((a + (min i k : ℕ) : ℤ) : ℝ) ≤ b := by exact_mod_cast (show a + (min i k : ℕ) ≤
      b by omega)
    have hm1 := clock_mono (copyWalk π (wall g n φ j) x) h1
    have hm2 := clock_mono (copyWalk π (wall g n φ j) x) h2
    rw [abs_le]
    dsimp only [coord]
    unfold hgt at h ha hb
    constructor <;> linarith [h.1, h.2, tol_pos g]
  · intro i r _
    rw [hv, hv]
    have h1 := (hW ((a + (min i k : ℕ) : ℤ) : ℝ)).1
    have h2 := (hW ((a + (min r k : ℕ) : ℤ) : ℝ)).1
    rw [walkPoint_intCast, abs_le] at h1 h2
    dsimp only [coord]
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- Saturation reduces arbitrary vertex indices to indices of the support. -/
theorem getVert_min (w : AnyWalk) (i : ℕ) :
    w.2.2.getVert i = w.2.2.getVert (min i w.length) := by
  change w.2.2.getVert i = w.2.2.getVert (min i w.2.2.length)
  by_cases hi : i ≤ w.2.2.length
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right (by omega : w.2.2.length ≤ i), SimpleGraph.Walk.getVert_length,
      w.2.2.getVert_of_length_le (by omega)]

theorem crossing_draw (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    (T : CrossingTriple π φ j x) (hT : IsAdmissibleCrossing g n φ j k T.2.2)
    (hs : (g.s : ℝ) < 1 / 10) (i r : ℕ) (hir : i ≤ r) :
    coord g n 0 (T.2.2.getVert i) ≤ coord g n 0 (T.2.2.getVert r) + (g.s : ℝ) := by
  let w : AnyWalk := ⟨_, _, T.2.2⟩
  let i' : Fin T.2.2.support.length := ⟨min i T.2.2.length,
    by rw [SimpleGraph.Walk.length_support]; omega⟩
  let r' : Fin T.2.2.support.length := ⟨min r T.2.2.length,
    by rw [SimpleGraph.Walk.length_support]; omega⟩
  have h := hT.2 i' r' (show min i T.2.2.length ≤ min r T.2.2.length from min_le_min_right _ hir)
  simp only [Fin.getElem_fin, i', r'] at h
  rw [← T.2.2.getVert_eq_support_getElem (Nat.min_le_right i _),
      ← T.2.2.getVert_eq_support_getElem (Nat.min_le_right r _)] at h
  change (1 - (g.s : ℝ)^2) * coord g n 0 (T.2.2.getVert (min i _)) - (g.s : ℝ) / 20 ≤
    (1 - (g.s : ℝ)^2) * coord g n 0 (T.2.2.getVert (min r _)) at h
  have h1 := getVert_min w i
  have h2 := getVert_min w r
  change T.2.2.getVert i = _ at h1
  change T.2.2.getVert r = _ at h2
  rw [h1, h2]
  have hs0 := s_pos_real g
  have hd : (99 : ℝ) / 100 ≤ 1 - (g.s : ℝ)^2 := by nlinarith
  by_contra hbad
  have hh : coord g n 0 (T.2.2.getVert (min r _)) + (g.s : ℝ) < coord g n 0 (T.2.2.getVert (min i
    _)) := lt_of_not_ge hbad
  change coord g n 0 (T.2.2.getVert (min r T.2.2.length)) + (g.s : ℝ) <
    coord g n 0 (T.2.2.getVert (min i T.2.2.length)) at hh
  have hm := mul_lt_mul_of_pos_left hh (show 0 < 1 - (g.s : ℝ)^2 by linarith)
  have hd2 := mul_le_mul_of_nonneg_right hd hs0.le
  nlinarith only [h, hm, hd2, hs0]

theorem row_abs (g : RoadGeometry f) (t j : ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hj : |(j : ℝ) - t| ≤ D) :
    |offerRow g t (j : ℝ) - (g.s : ℝ) * j| ≤ (D + 1) * (g.s : ℝ) := by
  have hs := s_pos_real g
  rw [abs_le] at hj ⊢
  have h1 := mul_le_mul_of_nonneg_left hj.1 hs.le
  have h2 := mul_le_mul_of_nonneg_left hj.2 hs.le
  have h3 := mul_nonneg hD hs.le
  unfold offerRow
  constructor <;> nlinarith only [h1, h2, h3, hs]

theorem crossing_bounds (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (x : World π.U (Bool × ℤ))
    (t : ℤ) (T : CrossingTriple π φ j x)
    (hT : IsAdmissibleCrossing g n φ j (offerRowIndex t j) T.2.2)
    (hs : (g.s : ℝ) < 1 / 10) {D : ℝ} (hD : 0 ≤ D) (hj : |(j : ℝ) - t| ≤ D) :
    Bounds (coord g n 0) (coord g n 1) ((D + 5) * (g.s : ℝ)) (⟨_, _, T.2.2⟩ : AnyWalk) := by
  have hs0 := s_pos_real g
  constructor
  · intro i
    have h := crossBand_of_admissible n φ j (offerRowIndex t j) T.2.2 hT hs
      (T.2.2.getVert_mem_support i)
    unfold CrossBand at h
    rw [rowHeight_offerRowIndex] at h
    have hr := row_abs g t j hD hj
    obtain ⟨h1, h2, h3⟩ := h
    rw [abs_le] at h1 hr ⊢
    have h4 := mul_le_mul_of_nonneg_left h2 hs0.le
    have h5 := mul_le_mul_of_nonneg_left h3 hs0.le
    have hss : (g.s : ℝ) * (g.s : ℝ) ≤ (g.s : ℝ) / 10 := by nlinarith
    dsimp only [coord]
    constructor <;> nlinarith only [h1.1, h1.2, hr.1, hr.2, h4, h5, hss, hs0]
  · intro i r hir
    exact (crossing_draw π φ j _ x T hT hs i r hir).trans
      (by have := mul_nonneg hD hs0.le; linarith)

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux
