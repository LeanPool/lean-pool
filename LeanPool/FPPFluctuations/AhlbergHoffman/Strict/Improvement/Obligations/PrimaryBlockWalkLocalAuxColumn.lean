/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxMinimizer
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxMain

/-!
# Helpers for `primaryBlockWalk_local`: the cost and the walk of one column of a merged world

Source: Part V, Sections 9.1, 9.2 and 9.5.

`gColumnWalk` is the walk of the column `j` read in a world of the grid roads (`columnWalk` of the
master world is
`gColumnWalk` of its primary completion, `columnWalk_eq_gColumnWalk`). For a world `w` and its merge
`w' = mergeWorld R w v`
along a region `R` containing the regions of the column `i` (`Region`), when both worlds track the
nominal lines of `G`,
`W_i`, `W_{i+1}`, the cost of the column and its walk are the same in `w'` and in `w` (`column_eq`):
the nodes and the
prices are carried by the reindexings of the records (`CrossingCostLocalAux`), the links agree
(`link_merge_le`), the
minimizing crossings correspond (`minimizer_merge`), and the segments of the walks of `G` and of the
walls between the nodes
and the crossings are carried by the reindexings (`occSegment_shift`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux
  AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The walk of a column in a world of the grid roads -/

/-- The forward portion of `G` between the nodes of the columns `j` and `j + 1`, read in a world of
the grid roads.
-/
noncomputable def gLongWalk (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) :
  Option AnyWalk :=
  match gNode π φ j w, gNode π φ (j + 1) w with
  | some (gj, _), some (gj', _) => occSegment (copyWalk π (longRoad g n) w) gj gj'
  | _, _ => none

/-- The walk of the row `upper` of the column `j`, read in a world of the grid roads. -/
noncomputable def gRowWalk (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) (w : World π.U (Bool
  × ℤ)) :
    Option AnyWalk :=
  match gNode π φ j w, gNode π φ (j + 1) w, crossingMinimizer π φ j (primaryRow j upper) w with
  | some (_, wj), some (_, wj'), some t =>
      (occSegment (copyWalk π (wall g n φ j) w) wj t.1).bind fun s₁ =>
        (occSegment (copyWalk π (wall g n φ (j + 1)) w) t.2.1 wj').bind fun s₃ =>
          (s₁.append? ⟨_, _, t.2.2⟩).bind fun s => s.append? s₃
  | _, _, _ => none

/-- The walk chosen in the column `j`, read in a world of the grid roads. -/
noncomputable def gColumnWalk (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) :
  Option AnyWalk :=
  if gLong π φ j w ≤ min (gRow π φ j false w) (gRow π φ j true w) then gLongWalk π φ j w
  else if gRow π φ j false w ≤ gRow π φ j true w then gRowWalk π φ j false w
  else gRowWalk π φ j true w

/-- The forward portion of `G` of the master world is that of its primary completion. -/
theorem longPortionWalk_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel) :
    longPortionWalk π L φ j x = gLongWalk π φ j (completionWorld π L .primary x) := rfl

/-- The walk of a row of the master world is that of its primary completion. -/
theorem rowWalk_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (u : Bool) (x : World π.U
  BlockLabel) :
    rowWalk π L φ j u x = gRowWalk π φ j u (completionWorld π L .primary x) := by
  unfold rowWalk gRowWalk
  have e0 : primaryNode π L φ j x = gNode π φ j (completionWorld π L .primary x) := rfl
  have e1 : primaryNode π L φ (j + 1) x = gNode π φ (j + 1) (completionWorld π L .primary x) := rfl
  rw [e0, e1]
  rcases gNode π φ j (completionWorld π L .primary x) with _ | ⟨a, b⟩ <;>
  rcases gNode π φ (j + 1) (completionWorld π L .primary x) with _ | ⟨a', b'⟩ <;>
  rcases crossingMinimizer π φ j (primaryRow j u) (completionWorld π L .primary x) with _ | t <;>
    rfl

/-- The walk of a column of the master world is the walk of the column in its primary completion. -/
theorem columnWalk_eq_gColumnWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
  BlockLabel) :
    columnWalk π L φ j x = gColumnWalk π φ j (completionWorld π L .primary x) := by
  unfold columnWalk gColumnWalk
  have h1 : longPrice π L φ j x = gLong π φ j (completionWorld π L .primary x) := rfl
  have h2 : ∀ u, rowPrice π L φ j u x = gRow π φ j u (completionWorld π L .primary x) := fun u =>
    rfl
  rw [h1, h2, h2, longPortionWalk_eq, rowWalk_eq, rowWalk_eq]

/-! ### Numerical facts on the levels of the rows -/

/-- The levels of the rows `y = (i + 7/16) s`, `(i + 9/16) s` on the walls `W_i, W_{i+1}` lie in
`[-2, 1]`.
-/
theorem row_levels (g : RoadGeometry f) (φ : ℝ) (i : ℤ) (upper : Bool) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) :
    (-2 ≤ rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s : ℝ) - φ ≤ 1) ∧
    (-2 ≤ rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ 1) := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  rw [rowHeight_primaryRow]
  push_cast
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨⟨?_, ?_⟩, ⟨?_,
    ?_⟩⟩ <;> nlinarith

/-- The levels of the two rows on the walls lie in `[-3, 2]`, with the extra room that the windows
need.
-/
theorem params_of_phase' (π : RoadPair P g n) (φ : ℝ) (i : ℤ)
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
      j = z)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) : Params π φ i (-3) 2 := by
  refine ⟨wall_param φ i hex0, wall_param φ (i + 1) hex1, by linarith, by linarith, fun upper => ?_,
    fun upper => ?_⟩
  · have := (row_levels g φ i upper hφ0 hφ1).1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := (row_levels g φ i upper hφ0 hφ1).2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### The links and the minimizing crossings of the merged world -/

section Column

variable (π : RoadPair P g n) (φ : ℝ) (i : ℤ) (R : Set Plane) (w v : World π.U (Bool × ℤ))
variable {κG κ0 κ1 : ℤ}

/-- A vertex occurrence of a tracked wall in the band of the row has its level in `[-3, 2]`. -/
theorem band_window (hr : roundErr g n ≤ 1 / 2) (j k : ℤ) (z : World π.U (Bool × ℤ))
    (hz : Tracks π (wall g n φ j) z)
    (hl : -2 ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ 1) :
    ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (wall g n φ j) z).val.1 a)) 1 -
      rowHeight g k| ≤
        bandWidth g →
      (-3 : ℝ) ≤ (copyWalk π (wall g n φ j) z).val.2 a ∧ (copyWalk π (wall g n φ j) z).val.2 a ≤
          2 := by
  intro a ha
  have := band_level g n φ j k hr _ hz a ha
  constructor <;> linarith [this.1, this.2, hl.1, hl.2]

/-- The levels of the row centers on the two walls, as `wallLevel`. -/
theorem wallLevel_bounds (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (upper : Bool) :
    (-2 ≤ wallLevel g φ i (primaryRow i upper) ∧ wallLevel g φ i (primaryRow i upper) ≤ 1) ∧
    (-2 ≤ wallLevel g φ (i + 1) (primaryRow i upper) ∧ wallLevel g φ (i + 1) (primaryRow i upper) ≤
      1) := by
  have hlev := row_levels g φ i upper hφ0 hφ1
  refine ⟨hlev.1, ?_⟩
  unfold wallLevel
  exact hlev.2

/-- The link of the merged world is the link of the world (both worlds track the walls). -/
theorem link_merge_eq (hr : roundErr g n ≤ 1 / 2) (hR : Region g n φ i R)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (upper : Bool)
    (hκ0 : WindowAgree (copyWalk π (wall g n φ i) w) (copyWalk π (wall g n φ i) (mergeWorld R w v))
      w.1
      (mergeWorld R w v).1 (-3 - 1) (2 + 1 + 1) κ0)
    (hκ1 : WindowAgree (copyWalk π (wall g n φ (i + 1)) w) (copyWalk π (wall g n φ (i + 1))
      (mergeWorld R w v))
      w.1 (mergeWorld R w v).1 (-3 - 1) (2 + 1 + 1) κ1)
    (h0 : Tracks π (wall g n φ i) w) (h1 : Tracks π (wall g n φ (i + 1)) w)
    (h0' : Tracks π (wall g n φ i) (mergeWorld R w v)) (h1' : Tracks π (wall g n φ (i + 1))
      (mergeWorld R w v)) :
    link π φ i (primaryRow i upper) (mergeWorld R w v) = link π φ i (primaryRow i upper) w := by
  have hlev := row_levels g φ i upper hφ0 hφ1
  obtain ⟨hl0, hl1⟩ := wallLevel_bounds φ i hφ0 hφ1 upper
  have hc0 : (-3 : ℝ) ≤ rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s : ℝ) - φ ≤ 2 :=
    ⟨by linarith [hlev.1.1], by linarith [hlev.1.2]⟩
  have hc1 : (-3 : ℝ) ≤ rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ 2 :=
    ⟨by linarith [hlev.2.1], by linarith [hlev.2.2]⟩
  have hedge : ∀ {a b : ℤ × ℤ} (γ : grid.Walk a b), IsAdmissibleCrossing g n φ i (primaryRow i
    upper) γ →
      ∀ d ∈ γ.darts, edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ R :=
    fun γ hγ d hd => hR.square upper (edgeMidpoint_mem_square g n φ i _ γ hγ d hd)
  refine le_antisymm ?_ ?_
  · exact link_merge_le π φ i _ R w v hκ0 hκ1 hR.gauge0 hR.gauge1
      (band_window π φ hr i _ w h0 hl0) (band_window π φ hr (i + 1) _ w h1 hl1) hc0 hc1 hedge
  · have hback : mergeWorld R (mergeWorld R w v) w = w := mergeWorld_mergeWorld_self R w v
    have hκ0' : WindowAgree (copyWalk π (wall g n φ i) (mergeWorld R w v))
        (copyWalk π (wall g n φ i) (mergeWorld R (mergeWorld R w v) w)) (mergeWorld R w v).1
        (mergeWorld R (mergeWorld R w v) w).1 (-3 - 1) (2 + 1 + 1) (-κ0) := by
      rw [hback]; exact hκ0.symm
    have hκ1' : WindowAgree (copyWalk π (wall g n φ (i + 1)) (mergeWorld R w v))
        (copyWalk π (wall g n φ (i + 1)) (mergeWorld R (mergeWorld R w v) w)) (mergeWorld R w v).1
        (mergeWorld R (mergeWorld R w v) w).1 (-3 - 1) (2 + 1 + 1) (-κ1) := by
      rw [hback]; exact hκ1.symm
    have := link_merge_le π φ i (primaryRow i upper) R (mergeWorld R w v) w hκ0' hκ1' hR.gauge0
      hR.gauge1
      (band_window π φ hr i _ _ h0' hl0) (band_window π φ hr (i + 1) _ _ h1' hl1) hc0 hc1 hedge
    rwa [hback] at this

/-- The portion of `G` between the nodes is the same in the merged world. -/
theorem gLongWalk_shift (hA : Agree π φ i R w v κG κ0 κ1 (-3) 2) (hP : Params π φ i (-3) 2) :
    gLongWalk π φ i (mergeWorld R w v) = gLongWalk π φ i w := by
  obtain ⟨hn0, hn1⟩ := gNode_shift hA hP
  unfold gLongWalk
  rw [hn0, hn1]
  rcases hc0 : gNode π φ i w with _ | ⟨gj, wj⟩
  · simp
  rcases hc1 : gNode π φ (i + 1) w with _ | ⟨gj', wj'⟩
  · simp
  simp only [Option.map_some]
  obtain ⟨⟨hg1, hg2⟩, ⟨hg1', hg2'⟩, -, -⟩ := node_clocks hP hc0 hc1
  refine occSegment_shift κG fun c hc1' hc2' => ?_
  have hmono := (copyWalk π (longRoad g n) w).property.2.1
  have a1 := hmono (Int.cast_le.mpr hc1' : (gj : ℝ) ≤ c)
  have a2 := hmono (Int.cast_le.mpr hc2' : (c : ℝ) ≤ gj')
  exact (CrossingTripLocal.agree_index_eq_left hA.long ⟨by linarith, by linarith⟩).1

/-- The walk of a row between the nodes and the minimizing crossing is the same in the merged world.
-/
theorem gRowWalk_shift (hA : Agree π φ i R w v κG κ0 κ1 (-3) 2) (hP : Params π φ i (-3) 2) (upper :
  Bool)
    (hb0 : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (wall g n φ i) w).val.1 a)) 1 -
        rowHeight g (primaryRow i upper)| ≤ bandWidth g →
      (-3 : ℝ) ≤ (copyWalk π (wall g n φ i) w).val.2 a ∧ (copyWalk π (wall g n φ i) w).val.2 a ≤ 2)
    (hb1 : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (wall g n φ (i + 1)) w).val.1
      a)) 1 -
        rowHeight g (primaryRow i upper)| ≤ bandWidth g →
      (-3 : ℝ) ≤ (copyWalk π (wall g n φ (i + 1)) w).val.2 a ∧ (copyWalk π (wall g n φ (i + 1))
        w).val.2 a ≤ 2)
    (hmin : (crossingMinimizer π φ i (primaryRow i upper) w = none ∧
        crossingMinimizer π φ i (primaryRow i upper) (mergeWorld R w v) = none) ∨
      ∃ (t : CrossingTriple π φ i w) (t' : CrossingTriple π φ i (mergeWorld R w v)),
        crossingMinimizer π φ i (primaryRow i upper) w = some t ∧
        crossingMinimizer π φ i (primaryRow i upper) (mergeWorld R w v) = some t' ∧
        t'.1 = t.1 + κ0 ∧ t'.2.1 = t.2.1 + κ1 ∧ (⟨_, _, t'.2.2⟩ : AnyWalk) = ⟨_, _, t.2.2⟩) :
    gRowWalk π φ i upper (mergeWorld R w v) = gRowWalk π φ i upper w := by
  obtain ⟨hn0, hn1⟩ := gNode_shift hA hP
  unfold gRowWalk
  rw [hn0, hn1]
  rcases hc0 : gNode π φ i w with _ | ⟨gj, wj⟩
  · simp
  rcases hc1 : gNode π φ (i + 1) w with _ | ⟨gj', wj'⟩
  · simp
  rcases hmin with ⟨h1, h2⟩ | ⟨t, t', h1, h2, e1, e2, e3⟩
  · simp [h1, h2]
  · simp only [h1, h2, Option.map_some]
    obtain ⟨-, -, ⟨hw1, hw2⟩, ⟨hw1', hw2'⟩⟩ := node_clocks hP hc0 hc1
    have ht : t ∈ CrossingMinimizerSpecAux.crossingSet π φ i (primaryRow i upper) w := by
      have := crossingMinimizer_eq_firstMin π φ i (primaryRow i upper) w
      rw [h1] at this
      exact (firstMin_spec this.symm).1
    obtain ⟨hpath, hγ⟩ := ht
    obtain ⟨ht1, ht2⟩ := hb0 t.1 (hγ.1 _ t.2.2.start_mem_support).1
    obtain ⟨ht1', ht2'⟩ := hb1 t.2.1 (hγ.1 _ t.2.2.end_mem_support).1
    have hs1 : occSegment (copyWalk π (wall g n φ i) (mergeWorld R w v)) (wj + κ0) t'.1 =
        occSegment (copyWalk π (wall g n φ i) w) wj t.1 := by
      rw [e1]
      refine occSegment_shift κ0 fun c hc1' hc2' => ?_
      have hmono := (copyWalk π (wall g n φ i) w).property.2.1
      have a1 := hmono (Int.cast_le.mpr hc1' : (wj : ℝ) ≤ c)
      have a2 := hmono (Int.cast_le.mpr hc2' : (c : ℝ) ≤ t.1)
      exact (CrossingTripLocal.agree_index_eq_left hA.wall0 ⟨by linarith, by linarith⟩).1
    have hs3 : occSegment (copyWalk π (wall g n φ (i + 1)) (mergeWorld R w v)) t'.2.1 (wj' + κ1) =
        occSegment (copyWalk π (wall g n φ (i + 1)) w) t.2.1 wj' := by
      rw [e2]
      refine occSegment_shift κ1 fun c hc1' hc2' => ?_
      have hmono := (copyWalk π (wall g n φ (i + 1)) w).property.2.1
      have a1 := hmono (Int.cast_le.mpr hc1' : (t.2.1 : ℝ) ≤ c)
      have a2 := hmono (Int.cast_le.mpr hc2' : (c : ℝ) ≤ wj')
      exact (CrossingTripLocal.agree_index_eq_left hA.wall1 ⟨by linarith, by linarith⟩).1
    rw [hs1, hs3, e3]

/-- The cost of a column and its walk are the same in the merged world as in the world, when both
worlds track the
nominal lines of `G` and of the two walls and the merge is along a region containing the regions of
  the column. -/
theorem column_eq (hn : latticeConstant g ≤ n) (hr : roundErr g n ≤ 1 / 2) (hφ0 : 0 ≤ φ) (hφ1 : φ <
1)
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
    j = z)
    (hR : Region g n φ i R)
    (hG : Tracks π (longRoad g n) w) (h0 : Tracks π (wall g n φ i) w) (h1 : Tracks π (wall g n φ (i
    + 1)) w)
    (h0' : Tracks π (wall g n φ i) (mergeWorld R w v)) (h1' : Tracks π (wall g n φ (i + 1))
    (mergeWorld R w v)) :
    gCost π φ i (mergeWorld R w v) = gCost π φ i w ∧
      gColumnWalk π φ i (mergeWorld R w v) = gColumnWalk π φ i w := by
  obtain ⟨κG, hκG⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (longRoad g n)
    (A := (i : ℝ) - 1) (B := (i : ℝ) + 3) (by linarith) R hR.long w v hG
  obtain ⟨κ0, hκ0⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ i)
    (A := -3 - 1) (B := 2 + 1 + 1) (by norm_num) R hR.wall0 w v h0
  obtain ⟨κ1, hκ1⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ (i + 1))
    (A := -3 - 1) (B := 2 + 1 + 1) (by norm_num) R hR.wall1 w v h1
  have hA : Agree π φ i R w v κG κ0 κ1 (-3) 2 := ⟨hκG, hκ0, hκ1, hR.gauge0, hR.gauge1⟩
  have hP := params_of_phase' π φ i hex0 hex1 hφ0 hφ1
  have hl : ∀ upper : Bool, link π φ i (primaryRow i upper) (mergeWorld R w v) =
      link π φ i (primaryRow i upper) w := fun upper =>
    link_merge_eq π φ i R w v hr hR hφ0 hφ1 upper hκ0 hκ1 h0 h1 h0' h1'
  refine ⟨gCost_shift hA hP (hl false) (hl true), ?_⟩
  have hmin : ∀ upper : Bool,
      (crossingMinimizer π φ i (primaryRow i upper) w = none ∧
        crossingMinimizer π φ i (primaryRow i upper) (mergeWorld R w v) = none) ∨
      ∃ (t : CrossingTriple π φ i w) (t' : CrossingTriple π φ i (mergeWorld R w v)),
        crossingMinimizer π φ i (primaryRow i upper) w = some t ∧
        crossingMinimizer π φ i (primaryRow i upper) (mergeWorld R w v) = some t' ∧
        t'.1 = t.1 + κ0 ∧ t'.2.1 = t.2.1 + κ1 ∧ (⟨_, _, t'.2.2⟩ : AnyWalk) = ⟨_, _, t.2.2⟩ := by
    intro upper
    obtain ⟨hl0, hl1⟩ := wallLevel_bounds φ i hφ0 hφ1 upper
    have hlev := row_levels g φ i upper hφ0 hφ1
    exact minimizer_merge π φ i (primaryRow i upper) R w v _ rfl
      (lo0 := -3) (hi0 := 2) (lo1 := -3) (hi1 := 2)
      hκ0 hκ1 hR.gauge0 hR.gauge1 (band_window π φ hr i _ w h0 hl0)
      (band_window π φ hr (i + 1) _ w h1 hl1)
      (band_window π φ hr i _ _ h0' hl0) (band_window π φ hr (i + 1) _ _ h1' hl1)
      ⟨by linarith [hlev.1.1], by linarith [hlev.1.2]⟩ ⟨by linarith [hlev.2.1], by linarith
      [hlev.2.2]⟩
      (fun γ hγ d hd => hR.square upper (edgeMidpoint_mem_square g n φ i _ γ hγ d hd))
  unfold gColumnWalk
  rw [gLong_shift hA hP, gRow_shift hA hP false (hl false), gRow_shift hA hP true (hl true)]
  split_ifs
  · exact gLongWalk_shift π φ i R w v hA hP
  · exact gRowWalk_shift π φ i R w v hA hP false
      (band_window π φ hr i _ w h0 (wallLevel_bounds φ i hφ0 hφ1 false).1)
      (band_window π φ hr (i + 1) _ w h1 (wallLevel_bounds φ i hφ0 hφ1 false).2) (hmin false)
  · exact gRowWalk_shift π φ i R w v hA hP true
      (band_window π φ hr i _ w h0 (wallLevel_bounds φ i hφ0 hφ1 true).1)
      (band_window π φ hr (i + 1) _ w h1 (wallLevel_bounds φ i hφ0 hφ1 true).2) (hmin true)

end Column

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
