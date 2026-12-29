/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxGeom

/-!
# Helpers for `blockWalk_chain`: the primary chain

Source: Part V, Section 9.1 (the walk of one primary column), Part V, Section 9.4 (the concatenation
over `[t_m, t_{m+1})`),
Part V, Section 9.1 ("Every traveled bond is physical").

In a master world `x` whose primary completion is good (`PrimaryGood`: the nodes `c_j` exist, the
first minimizing
crossings exist, and the walls and `G` track their lines), every column walk exists, starts at the
vertex of `c_j` on `G`
and finishes at the vertex of `c_{j+1}` on `G`, and travels only edges retained by the primary
completion; hence so does
every concatenation of columns.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

open WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The index of the `G`-occurrence of the primary node `c_j` (`0` if the node is missing). -/
noncomputable def nodeG (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) (j : ℤ) : ℤ
  :=
  ((primaryNode π L φ j x).getD (0, 0)).1

theorem nodeG_eq {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {x : World π.U BlockLabel} {j gj wj : ℤ}
    (h : primaryNode π L φ j x = some (gj, wj)) : nodeG π L φ x j = gj := by
  simp [nodeG, h]

/-- The good events of the primary completion. -/
structure PrimaryGood (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) : Prop where
  small : (g.s : ℝ) < 1 / 10
  node : ∀ j : ℤ, ∃ gj wj : ℤ, primaryNode π L φ j x = some (gj, wj)
  minimizer : ∀ j k : ℤ, ∃ t : CrossingTriple π φ j (completionWorld π L .primary x),
    crossingMinimizer π φ j k (completionWorld π L .primary x) = some t
  long : LongOK π (completionWorld π L .primary x)
  wall : ∀ j : ℤ, WallOK π φ j (completionWorld π L .primary x)

section

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {x : World π.U BlockLabel}

theorem tol_small (hs1 : (g.s : ℝ) < 1 / 10) : 10 * tol g < 1 := by
  have := s_pos_real g
  unfold tol; linarith

/-- The node `c_j`: common vertex, clock of `G` near `j`, height of the wall near `0`. -/
theorem primaryNode_bounds (hg : PrimaryGood π L φ x) {j gj wj : ℤ}
    (h : primaryNode π L φ j x = some (gj, wj)) :
    (copyWalk π (wall g n φ j) (completionWorld π L .primary x)).val.1 wj =
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj ∧
    |(copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 (gj : ℝ) - j| ≤ 2 * tol g ∧
    |hgt π φ j (completionWorld π L .primary x) (wj : ℝ)| ≤ 2 * tol g :=
  node_bounds π φ j _ hg.long (hg.wall j) h

/-- Consecutive primary nodes are increasing on `G`. -/
theorem primaryNode_order (hg : PrimaryGood π L φ x) {j gj wj gj' wj' : ℤ}
    (h0 : primaryNode π L φ j x = some (gj, wj)) (h1 : primaryNode π L φ (j + 1) x = some (gj',
      wj')) :
    gj < gj' := by
  obtain ⟨-, a1, -⟩ := primaryNode_bounds hg h0
  obtain ⟨-, b1, -⟩ := primaryNode_bounds hg h1
  have h4 := tol_small hg.small
  push_cast at b1
  rw [abs_le] at a1 b1
  have hlt : (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 (gj : ℝ) <
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 (gj' : ℝ) := by
    linarith [a1.2, b1.1]
  refine lt_of_le_of_ne (idx_le_of_clock_lt π _ hlt) ?_
  rintro rfl
  exact lt_irrefl _ hlt

/-- The forward portion of `G` between two consecutive nodes. -/
theorem longPortionWalk_spec (hg : PrimaryGood π L φ x) {j gj wj gj' wj' : ℤ}
    (h0 : primaryNode π L φ j x = some (gj, wj)) (h1 : primaryNode π L φ (j + 1) x = some (gj',
      wj')) :
    ∃ w, longPortionWalk π L φ j x = some w ∧
      w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj ∧
      w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj' ∧
      DartsIn (retainedEdges g n L .primary) w := by
  have hlt := primaryNode_order hg h0 h1
  obtain ⟨w, hw⟩ := occSegment_eq_some (copyWalk π (longRoad g n) (completionWorld π L .primary x))
    hlt.le
  unfold longPortionWalk
  rw [h0, h1]
  dsimp only
  rw [hw]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  exact longSeg_dartsIn_primary π _ L hg.long hw

/-- The row walk of the column `j`: wall `W_j` from `c_j` to the first minimizing crossing, the
crossing, wall `W_{j+1}`
to `c_{j+1}`. -/
theorem rowWalk_spec (hg : PrimaryGood π L φ x) (upper : Bool) {j gj wj gj' wj' : ℤ}
    (h0 : primaryNode π L φ j x = some (gj, wj)) (h1 : primaryNode π L φ (j + 1) x = some (gj',
    wj')) :
    ∃ w, rowWalk π L φ j upper x = some w ∧
      w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj ∧
      w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj' ∧
      DartsIn (retainedEdges g n L .primary) w := by
  obtain ⟨t, ht⟩ := hg.minimizer j (primaryRow j upper)
  have hs0 := s_pos_real g
  have hs1 := hg.small
  obtain ⟨hpath, hadm⟩ := crossingMinimizer_mem π φ j _ _ ht
  obtain ⟨hv0, -, hh0⟩ := primaryNode_bounds hg h0
  obtain ⟨hv1, -, hh1⟩ := primaryNode_bounds hg h1
  obtain ⟨c0, c1⟩ := crossing_endpoint_heights π φ j (primaryRow j upper) _ hs1 (hg.wall j) (hg.wall
  (j + 1))
    t hadm
  have hrow : rowHeight g (primaryRow j upper) - (g.s : ℝ) * j =
      (if upper then 9 / 16 else 7 / 16) * (g.s : ℝ) := by
    rw [rowHeight_primaryRow]; ring
  have hα : 7 / 16 * (g.s : ℝ) ≤ (if upper then 9 / 16 else 7 / 16) * (g.s : ℝ) ∧
      (if upper then 9 / 16 else 7 / 16) * (g.s : ℝ) ≤ 9 / 16 * (g.s : ℝ) := by
    cases upper <;> constructor <;> simp <;> nlinarith
  have htol : tol g = 3 * ((g.s : ℝ) / 1000) := rfl
  rw [abs_le] at hh0 hh1 c0 c1
  set α : ℝ := (if upper then 9 / 16 else 7 / 16) with hαdef
  -- the order of the occurrences on the two walls
  have ord1 : wj ≤ t.1 := by
    refine idx_le_of_hgt_lt π φ j (completionWorld π L .primary x) ?_
    rw [htol] at hh0
    nlinarith [hα.1, c0.1, c0.2, hh0.1, hh0.2]
  have ord2 : t.2.1 ≤ wj' := by
    refine idx_le_of_hgt_lt π φ (j + 1) (completionWorld π L .primary x) ?_
    rw [htol] at hh1
    nlinarith [hα.2, c1.1, c1.2, hh1.1, hh1.2]
  obtain ⟨w1, hw1⟩ := occSegment_eq_some (copyWalk π (wall g n φ j) (completionWorld π L .primary
  x)) ord1
  obtain ⟨w3, hw3⟩ := occSegment_eq_some (copyWalk π (wall g n φ (j + 1)) (completionWorld π L
  .primary x)) ord2
  have hD1 : DartsIn (retainedEdges g n L .primary) ⟨_, _, w1⟩ := by
    refine wallSeg_dartsIn_primary π φ j _ L (hg.wall j) hw1 ?_ ?_
    · rw [htol] at hh0 ⊢
      nlinarith [hh0.1, hh0.2]
    · rw [htol] at hh0 ⊢
      nlinarith [hα.2, c0.1, c0.2]
  have hD3 : DartsIn (retainedEdges g n L .primary) ⟨_, _, w3⟩ := by
    refine wallSeg_dartsIn_primary π φ (j + 1) _ L (hg.wall (j + 1)) hw3 ?_ ?_
    · rw [htol]
      nlinarith [hα.1, c1.1, c1.2]
    · rw [htol] at hh1 ⊢
      nlinarith [hh1.1, hh1.2]
  have hD2 : DartsIn (retainedEdges g n L .primary) (⟨_, _, t.2.2⟩ : AnyWalk) :=
    crossing_dartsIn_primary n φ j _ t.2.2 L hadm hs1
      (by rw [hrow]; linarith [hα.1]) (by rw [hrow]; linarith [hα.2])
  obtain ⟨s, hs⟩ := append?_eq_some (u := ⟨_, _, w1⟩) (v := (⟨_, _, t.2.2⟩ : AnyWalk)) rfl
  obtain ⟨w, hw⟩ := append?_eq_some (u := s) (v := (⟨_, _, w3⟩ : AnyWalk))
    (by rw [(AnyWalk.append?_start_finish hs).2]; rfl)
  unfold rowWalk
  rw [h0, h1, ht]
  dsimp only
  rw [hw1, hw3]
  simp only [Option.bind_some]
  rw [hs]
  simp only [Option.bind_some]
  rw [hw]
  refine ⟨w, rfl, ?_, ?_, ?_⟩
  · rw [(AnyWalk.append?_start_finish hw).1, (AnyWalk.append?_start_finish hs).1]
    exact hv0
  · rw [(AnyWalk.append?_start_finish hw).2]
    exact hv1
  · exact DartsIn.of_append hw (DartsIn.of_append hs hD1 hD2) hD3

/-- The column walk: the forward portion of `G`, or the lower or the upper row walk. -/
theorem columnWalk_spec (hg : PrimaryGood π L φ x) {j gj wj gj' wj' : ℤ}
    (h0 : primaryNode π L φ j x = some (gj, wj)) (h1 : primaryNode π L φ (j + 1) x = some (gj',
    wj')) :
    ∃ w, columnWalk π L φ j x = some w ∧
      w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj ∧
      w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj' ∧
      DartsIn (retainedEdges g n L .primary) w := by
  obtain ⟨w₁, e₁, s₁, f₁, d₁⟩ := longPortionWalk_spec hg h0 h1
  obtain ⟨w₂, e₂, s₂, f₂, d₂⟩ := rowWalk_spec hg false h0 h1
  obtain ⟨w₃, e₃, s₃, f₃, d₃⟩ := rowWalk_spec hg true h0 h1
  unfold columnWalk
  split_ifs
  · exact ⟨w₁, e₁, s₁, f₁, d₁⟩
  · exact ⟨w₂, e₂, s₂, f₂, d₂⟩
  · exact ⟨w₃, e₃, s₃, f₃, d₃⟩

/-- The abscissa of the vertex of `G` at the node `c_j` is within `3 tol` of `j`. -/
theorem nodeVertex_xi1 (hg : PrimaryGood π L φ x) (j : ℤ) :
    |abCoord g ((1 / (n : ℝ)) • toPlane
      ((copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 (nodeG π L φ x j))) 0 - j|
          ≤
      3 * tol g := by
  obtain ⟨gj, wj, h⟩ := hg.node j
  rw [nodeG_eq h]
  obtain ⟨-, b1, -⟩ := primaryNode_bounds hg h
  have a := (hg.long (gj : ℝ)).1
  rw [walkPoint_intCast] at a
  rw [abs_le] at a b1 ⊢
  constructor <;> linarith [a.1, a.2, b1.1, b1.2]

/-- The concatenation of the columns over `[t₀, t₁)`. -/
theorem chain_spec (hg : PrimaryGood π L φ x) (t₀ t₁ : ℤ) (h : t₀ < t₁) :
    ∃ w, chainWalk (fun i => columnWalk π L φ i x) t₀ (t₁ - t₀).toNat = some w ∧
      w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
          (nodeG π L φ x t₀)
      ∧
      w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
          (nodeG π L φ x t₁)
      ∧
      DartsIn (retainedEdges g n L .primary) w ∧ 1 ≤ w.length := by
  have hk : (((t₁ - t₀).toNat : ℕ) : ℤ) = t₁ - t₀ := Int.toNat_of_nonneg (by omega)
  obtain ⟨w, hw, hs, hf, hd⟩ := chainWalk_spec (fun i => columnWalk π L φ i x) t₀
    (fun j => (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 (nodeG π L φ x j))
    (fun d => (⟨d.edge, d.edge_mem⟩ : Edge) ∈ retainedEdges g n L .primary) (t₁ - t₀).toNat
    (by omega) (by
      intro i _
      obtain ⟨gj, wj, h0⟩ := hg.node (t₀ + i)
      obtain ⟨gj', wj', h1⟩ := hg.node (t₀ + i + 1)
      obtain ⟨w, hw, hs, hf, hd⟩ := columnWalk_spec hg h0 h1
      exact ⟨w, hw, by rw [hs, nodeG_eq h0], by rw [hf, nodeG_eq h1], hd⟩)
  rw [show t₀ + (((t₁ - t₀).toNat : ℕ) : ℤ) = t₁ by omega] at hf
  refine ⟨w, hw, hs, hf, hd, ?_⟩
  by_contra hlen
  have h0 : w.length = 0 := by omega
  have heq := AnyWalk.start_eq_finish_of_length_eq_zero h0
  rw [hs, hf] at heq
  have a := nodeVertex_xi1 hg t₀
  have b := nodeVertex_xi1 hg t₁
  rw [heq] at a
  have h10 := tol_small hg.small
  have h1 : (t₀ : ℝ) + 1 ≤ t₁ := by exact_mod_cast h
  rw [abs_le] at a b
  linarith [a.1, a.2, b.1, b.2, tol_pos g]

/-- The selected ends are increasing. -/
theorem selectedEnd_lt (hL : 0 < L) (m : ℤ) : selectedEnd π L φ m x < selectedEnd π L φ (m + 1) x :=
by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  rcases selectedEnd_mem π L φ m x with h | h <;> rcases selectedEnd_mem π L φ (m + 1) x with h' |
  h' <;>
    rw [h, h'] <;> simp only [blockLength, blockShift] <;> nlinarith

/-- The primary block walk exists, joins the selected primary nodes and travels retained edges. -/
theorem primaryBlockWalk_spec (hg : PrimaryGood π L φ x) (hL : 0 < L) (m : ℤ) :
    ∃ w, primaryBlockWalk π L φ m x = some w ∧
      w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
        (nodeG π L φ x (selectedEnd π L φ m x)) ∧
      w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
        (nodeG π L φ x (selectedEnd π L φ (m + 1) x)) ∧
      DartsIn (retainedEdges g n L .primary) w ∧ 1 ≤ w.length := by
  unfold primaryBlockWalk
  exact chain_spec hg _ _ (selectedEnd_lt hL m)

end

end AhlbergHoffman.Strict.Improvement.BlockWalkChainAux
