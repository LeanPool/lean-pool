/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxEnd

/-!
# Helpers for `offerBlockWalk_local`: the price of the alternative in a merged world

Source: Part V, Sections 9.3 and 9.5.

With the occurrence shifts at the two ends (`EndShift`) and the data on the walls (`WallData`),
every term of `offerPrice` is the
same in the merged world: the links of the columns (`WallData.link`), the corrected costs between
the row centers and the nodes
on the walls (the row centers of the merged world are those of the world shifted by `κw j`:
`wallCenter_merge`), the gauges at
the nodes, and the forward excess of `G` at the two ends (`EndShift.fwd_succ`, `fwd_pred`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {t u : ℤ} {R : Set Plane} {w v : World π.U (Bool × ℤ)}
  {κw : ℤ → ℤ}

/-- The clock of the row center on the wall `W_j` is its nominal level. -/
theorem clock_wc (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (w : World π.U (Bool × ℤ)) :
    (copyWalk π (wall g n φ j) w).val.2 (wallCenter π φ j k w) = wallLevel g φ j k :=
  CrossingCostLocalAux.clock_wallCenter (wall g n φ j) w _

/-- The row centers of the merged world are those of the world, shifted. -/
theorem WallData.wallCenter_merge (hD : WallData π L φ t u R w v κw) {j : ℤ} (hj1 : t + 1 ≤
  j) (hj2 : j ≤ u - 1)
    {k : ℤ} (hk : winLo L ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ 2) :
    wallCenter π φ j k (mergeWorld R w v) = wallCenter π φ j k w + κw j := by
  have := (hD.win j hj1 hj2).cutParameter_eq (t := wallLevel g φ j k)
    ⟨by linarith [hk.1], by linarith [hk.2]⟩
  exact this

/-- The gauge of a wall at a node of the window is the same in the merged world, at the shifted
occurrence.
-/
theorem WallData.gauge_merge (hD : WallData π L φ t u R w v κw) {j : ℤ} (hj1 : t + 1 ≤
  j) (hj2 : j ≤ u - 1)
    {a : ℤ} (ha : winLo L ≤ (copyWalk π (wall g n φ j) w).val.2 a ∧
        (copyWalk π (wall g n φ j) w).val.2
      a ≤ 2) :
    gaugeAt π (wall g n φ j) (mergeWorld R w v) ((a + κw j : ℤ) : ℝ) = gaugeAt π (wall g n φ j) w
      (a : ℝ) := by
  push_cast
  exact gaugeAt_eq π (wall g n φ j) (hD.gauge j hj1 hj2) w v (hD.win j hj1 hj2) ha.1 ha.2

/-- The corrected cost between two row centers of a wall is the same in the merged world. -/
theorem WallData.cc_center (hD : WallData π L φ t u R w v κw) {j : ℤ} (hj1 : t + 1 ≤ j) (hj2 : j ≤
  u - 1)
    {k₁ k₂ : ℤ} (hk₁ : winLo L ≤ wallLevel g φ j k₁ ∧ wallLevel g φ j k₁ ≤ 2)
    (hk₂ : winLo L ≤ wallLevel g φ j k₂ ∧ wallLevel g φ j k₂ ≤ 2) :
    correctedCost π (wall g n φ j) (mergeWorld R w v) (wallCenter π φ j k₁ (mergeWorld R w v))
        (wallCenter π φ j k₂ (mergeWorld R w v)) =
      correctedCost π (wall g n φ j) w (wallCenter π φ j k₁ w) (wallCenter π φ j k₂ w) := by
  rw [hD.wallCenter_merge hj1 hj2 hk₁, hD.wallCenter_merge hj1 hj2 hk₂]
  refine CrossingCostLocalAux.correctedCost_shift π (wall g n φ j) (hD.gauge j hj1 hj2) w v (hD.win
    j hj1 hj2) ?_ ?_ ?_ ?_
  · rw [clock_wc]; exact hk₁.1
  · rw [clock_wc]; exact hk₁.2
  · rw [clock_wc]; exact hk₂.1
  · rw [clock_wc]; exact hk₂.2

/-- The corrected cost from a node of the wall to a row center is the same in the merged world. -/
theorem WallData.cc_node_center (hD : WallData π L φ t u R w v κw) {j : ℤ} (hj1 : t + 1 ≤
  j) (hj2 : j ≤ u - 1)
    {a : ℤ} (ha : winLo L ≤ (copyWalk π (wall g n φ j) w).val.2 a ∧
        (copyWalk π (wall g n φ j) w).val.2
      a ≤ 2)
    {k : ℤ} (hk : winLo L ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ 2) :
    correctedCost π (wall g n φ j) (mergeWorld R w v) ((a + κw j : ℤ) : ℝ) (wallCenter π φ j k
      (mergeWorld R w v)) =
      correctedCost π (wall g n φ j) w (a : ℝ) (wallCenter π φ j k w) := by
  rw [hD.wallCenter_merge hj1 hj2 hk]
  push_cast
  refine CrossingCostLocalAux.correctedCost_shift π (wall g n φ j) (hD.gauge j hj1 hj2) w v (hD.win
    j hj1 hj2) ha.1 ha.2 ?_ ?_
  · rw [clock_wc]; exact hk.1
  · rw [clock_wc]; exact hk.2

/-- The corrected cost from a row center to a node of the wall is the same in the merged world. -/
theorem WallData.cc_center_node (hD : WallData π L φ t u R w v κw) {j : ℤ} (hj1 : t + 1 ≤
  j) (hj2 : j ≤ u - 1)
    {a : ℤ} (ha : winLo L ≤ (copyWalk π (wall g n φ j) w).val.2 a ∧
        (copyWalk π (wall g n φ j) w).val.2
      a ≤ 2)
    {k : ℤ} (hk : winLo L ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ 2) :
    correctedCost π (wall g n φ j) (mergeWorld R w v) (wallCenter π φ j k (mergeWorld R w v)) ((a +
      κw j : ℤ) : ℝ) =
      correctedCost π (wall g n φ j) w (wallCenter π φ j k w) (a : ℝ) := by
  rw [hD.wallCenter_merge hj1 hj2 hk]
  push_cast
  refine CrossingCostLocalAux.correctedCost_shift π (wall g n φ j) (hD.gauge j hj1 hj2) w v (hD.win
    j hj1 hj2) ?_ ?_ ha.1 ha.2
  · rw [clock_wc]; exact hk.1
  · rw [clock_wc]; exact hk.2

/-- The levels of the rows of the columns `i` and `i - 1` on the wall `W_i` lie in the window. -/
theorem WallData.level_row_self (hD : WallData π L φ t u R w v κw) {i : ℤ} (h1 : t + 1 ≤
  i) (h2 : i + 2 ≤ u) :
    winLo L ≤ wallLevel g φ i (offerRowIndex t i) ∧ wallLevel g φ i (offerRowIndex t i) ≤ 2 := by
  have := (hD.level i h1 h2).1
  constructor <;> linarith [this.1, this.2]

/-- The level of the row of the column `i` on the wall `W_{i+1}` lies in the window. -/
theorem WallData.level_row_succ (hD : WallData π L φ t u R w v κw) {i : ℤ} (h1 : t + 1 ≤
  i) (h2 : i + 2 ≤ u) :
    winLo L ≤ wallLevel g φ (i + 1) (offerRowIndex t i) ∧ wallLevel g φ (i + 1) (offerRowIndex t i)
      ≤ 2 := by
  have := (hD.level i h1 h2).2
  constructor <;> linarith [this.1, this.2]

/-- The clock of the wall occurrence of a node of the alternative lies in `[-2, 1]`. -/
theorem offerNode_clock (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (x : World π.U
  BlockLabel)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g))
      i = z)
    {j a b : ℤ} (h : offerNode π L φ m c j x = some (a, b)) :
    -2 ≤ (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x)).val.2 b ∧
      (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x)).val.2 b ≤ 2 := by
  have h6 := CrossingTripLocal.six_mul_le_one g
  obtain ⟨-, hk⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h
  rw [CrossingCostLocalAux.wall_param φ j (hex j)] at hk
  have a := abs_le.mp hk
  constructor <;> linarith [a.1, a.2]

/-- The price of the alternative of the merged world is that of the world. -/
theorem offerPrice_merge (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set Plane)
    (x y : World π.U BlockLabel) {κGP1 κWP1 κGO1 κGP2 κWP2 κGO2 : ℤ} {κw : ℤ → ℤ} (hL : 1 ≤ L)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g))
      i = z)
    (hE1 : EndShift π L φ m c I x y (pairEnds L m c).1 κGP1 κWP1 κGO1 κw)
    (hE2 : EndShift π L φ m c I x y (pairEnds L m c).2 κGP2 κWP2 κGO2 κw)
    (hD : WallData π L φ (pairEnds L m c).1 (pairEnds L m c).2 I (completionWorld π L (.offer m c)
      x)
      (completionWorld π L (.offer m c) y) κw)
    (htu : (pairEnds L m c).1 + 3 ≤ (pairEnds L m c).2) :
    offerPrice π L φ m c (mergeWorld I x y) = offerPrice π L φ m c x := by
  classical
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hwlo : winLo L ≤ -2 := by unfold winLo; linarith
  have hcO := CrossingCostLocalAux.completionWorld_mergeWorld π L (.offer m c) I x y
  rcases hnt : primaryNode π L φ (pairEnds L m c).1 x with _ | ⟨gt, wt⟩
  · have e1 : primaryNode π L φ (pairEnds L m c).1 (mergeWorld I x y) = none := by
      rw [hE1.node, hnt]; rfl
    simp [offerPrice, hnt, e1]
  rcases hnu : primaryNode π L φ (pairEnds L m c).2 x with _ | ⟨gu, wu⟩
  · have e1 : primaryNode π L φ (pairEnds L m c).2 (mergeWorld I x y) = none := by
      rw [hE2.node, hnu]; rfl
    simp [offerPrice, hnu, e1]
  rcases hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x with _ | ⟨gl, wl⟩
  · have e1 : offerNode π L φ m c ((pairEnds L m c).1 + 1) (mergeWorld I x y) = none := by
      rw [hE1.node_succ, hnl]; rfl
    simp [offerPrice, hnl, e1]
  rcases hnk : offerNode π L φ m c ((pairEnds L m c).2 - 1) x with _ | ⟨gk, wk⟩
  · have e1 : offerNode π L φ m c ((pairEnds L m c).2 - 1) (mergeWorld I x y) = none := by
      rw [hE2.node_pred, hnk]; rfl
    simp [offerPrice, hnk, e1]
  have e1 : primaryNode π L φ (pairEnds L m c).1 (mergeWorld I x y) = some (gt + κGP1,
    wt + κWP1) := by
    rw [hE1.node, hnt]; rfl
  have e2 : primaryNode π L φ (pairEnds L m c).2 (mergeWorld I x y) = some (gu + κGP2,
    wu + κWP2) := by
    rw [hE2.node, hnu]; rfl
  have e3 : offerNode π L φ m c ((pairEnds L m c).1 + 1) (mergeWorld I x y) =
      some (gl + κGO1, wl + κw ((pairEnds L m c).1 + 1)) := by
    rw [hE1.node_succ, hnl]; rfl
  have e4 : offerNode π L φ m c ((pairEnds L m c).2 - 1) (mergeWorld I x y) =
      some (gk + κGO2, wk + κw ((pairEnds L m c).2 - 1)) := by
    rw [hE2.node_pred, hnk]; rfl
  have f1 := hE1.fwd_succ gt wt gl wl hnt hnl
  have f2 := hE2.fwd_pred gu wu gk wk hnu hnk
  have g1 := hE1.gauge gt wt hnt
  have g2 := hE2.gauge gu wu hnu
  have hwl := offerNode_clock π L φ m c x hφ0 hφ1 hex hnl
  have hwk := offerNode_clock π L φ m c x hφ0 hφ1 hex hnk
  have hwl' : winLo L ≤ (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1)) (completionWorld π L
    (.offer m c) x)).val.2 wl ∧
      (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1)) (completionWorld π L (.offer m c) x)).val.2
        wl ≤ 2 :=
    ⟨by linarith [hwl.1], hwl.2⟩
  have hwk' : winLo L ≤ (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1)) (completionWorld π L
    (.offer m c) x)).val.2 wk ∧
      (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1)) (completionWorld π L (.offer m c) x)).val.2
        wk ≤ 2 :=
    ⟨by linarith [hwk.1], hwk.2⟩
  -- the wall terms
  have t3 := hD.gauge_merge (j := (pairEnds L m c).1 + 1) (by omega) (by omega) hwl'
  have t4 := hD.cc_node_center (j := (pairEnds L m c).1 + 1) (by omega) (by omega) hwl'
    (k := offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1))
    (hD.level_row_self (i := (pairEnds L m c).1 + 1) (by omega) (by omega))
  have t7 := hD.cc_center_node (j := (pairEnds L m c).2 - 1) (by omega) (by omega) hwk'
    (k := offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).2 - 1 - 1))
    (by
      have := hD.level_row_succ (i := (pairEnds L m c).2 - 1 - 1) (by omega) (by omega)
      have hidx : (pairEnds L m c).2 - 1 - 1 + 1 = (pairEnds L m c).2 - 1 := by omega
      rw [hidx] at this
      exact this)
  have t8 := hD.gauge_merge (j := (pairEnds L m c).2 - 1) (by omega) (by omega) hwk'
  have hlinks : ∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1),
        link π φ j (offerRowIndex (pairEnds L m c).1 j)
          (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)) =
      ∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1),
        link π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L (.offer m c) x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    exact hD.link (by omega) (by omega)
  have hccs : ∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1 + 1) ((pairEnds L m c).2 - 1),
        correctedCost π (wall g n φ j)
          (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y))
          (wallCenter π φ j (offerRowIndex (pairEnds L m c).1 (j - 1))
            (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c)
              y)))
          (wallCenter π φ j (offerRowIndex (pairEnds L m c).1 j)
            (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c)
              y))) =
      ∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1 + 1) ((pairEnds L m c).2 - 1),
        correctedCost π (wall g n φ j) (completionWorld π L (.offer m c) x)
          (wallCenter π φ j (offerRowIndex (pairEnds L m c).1 (j - 1)) (completionWorld π L (.offer
            m c) x))
          (wallCenter π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L (.offer m c)
            x)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    refine hD.cc_center (by omega) (by omega) ?_ (hD.level_row_self (i := j) (by omega) (by omega))
    have := hD.level_row_succ (i := j - 1) (by omega) (by omega)
    have hidx : j - 1 + 1 = j := by omega
    rw [hidx] at this
    exact this
  unfold offerPrice
  rw [hnt, hnu, hnl, hnk, e1, e2, e3, e4]
  dsimp only
  rw [g1, g2, f1, f2, hcO]
  rw [t3, t4, t7, t8, hlinks, hccs]

/-- The normalized cost of the alternative of the merged world is that of the world. -/
theorem offerCost_merge (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set Plane)
    (x y : World π.U BlockLabel) {κGP1 κWP1 κGO1 κGP2 κWP2 κGO2 : ℤ} {κw : ℤ → ℤ} (hL : 1 ≤ L)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g))
      i = z)
    (hE1 : EndShift π L φ m c I x y (pairEnds L m c).1 κGP1 κWP1 κGO1 κw)
    (hE2 : EndShift π L φ m c I x y (pairEnds L m c).2 κGP2 κWP2 κGO2 κw)
    (hD : WallData π L φ (pairEnds L m c).1 (pairEnds L m c).2 I (completionWorld π L (.offer m c)
      x)
      (completionWorld π L (.offer m c) y) κw)
    (htu : (pairEnds L m c).1 + 3 ≤ (pairEnds L m c).2) :
    offerCost π L φ m c (mergeWorld I x y) = offerCost π L φ m c x := by
  unfold offerCost
  rw [offerPrice_merge π L φ m c I x y hL hφ0 hφ1 hex hE1 hE2 hD htu]

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
