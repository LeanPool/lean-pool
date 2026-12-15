/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkGeometryAux

/-!
# Helpers for `primaryBlockWalk_geometry`: the walk of one primary column

Source: Part V, Section 9.1 (the three paths of a column), Part V, Section 9.5.

In a master world whose primary completion has `G` and the walls tracking their lines (`LongOK`,
`WallOK`), every walk
chosen in the column `j` (the forward portion of `G`, or the lower or upper row walk: wall portion,
minimizing crossing, wall
portion) has vertex-level geometry `ColGood`: abscissa in `[j - s/19, j + 1 + s/19]`, height at most
`3s/5`, backward drawdown
at most `2s/19`, and the end vertices within `3 tol` of the abscissae `j`, `j + 1`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux

open BlockWalkChainAux WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The geometry of the walk of the column `j`. -/
structure ColGood (g : RoadGeometry f) (n : ℕ+) (j : ℤ) (w : AnyWalk) : Prop where
  good : VGood g n ((j : ℝ) - (g.s : ℝ) / 19) ((j : ℝ) + 1 + (g.s : ℝ) / 19) (2 * (g.s : ℝ) / 19)
    (3 * (g.s : ℝ) / 5) w
  start : |abCoord g ((1 / (n : ℝ)) • toPlane w.start) 0 - (j : ℝ)| ≤ 3 * tol g
  finish : |abCoord g ((1 / (n : ℝ)) • toPlane w.finish) 0 - ((j : ℝ) + 1)| ≤ 3 * tol g

/-! ### The forward portion of `G` -/

theorem longPortion_colGood (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) (j : ℤ)
    (hG : LongOK π (completionWorld π L .primary x)) (hW : ∀ i : ℤ, WallOK π φ i (completionWorld π
      L .primary x))
    {w : AnyWalk} (h : longPortionWalk π L φ j x = some w) : ColGood g n j w := by
  have hs0 := s_pos_real g
  have htl := tol_le g
  have htl3 := tol3_le g
  have htlb := tol_le_band g
  unfold longPortionWalk at h
  split at h
  · rename_i gj wj gj' wj' h0 h1
    obtain ⟨-, a1, -⟩ := node_bounds π φ j _ hG (hW j) h0
    obtain ⟨-, b1, -⟩ := node_bounds π φ (j + 1) _ hG (hW (j + 1)) h1
    push_cast at b1
    rw [abs_le] at a1 b1
    have hv := longSeg_vgood π _ hG h (j := j) (by linarith [a1.1]) (by linarith [b1.2])
    obtain ⟨hst, hfi⟩ := occSegment_start_finish _ h
    refine ⟨hv.mono (by linarith) (by linarith) (by linarith) (by linarith), ?_, ?_⟩
    · have := (hG (gj : ℝ)).1
      rw [walkPoint_intCast] at this
      rw [hst]
      rw [abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2, a1.1, a1.2]
    · have := (hG (gj' : ℝ)).1
      rw [walkPoint_intCast] at this
      rw [hfi]
      rw [abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2, b1.1, b1.2]
  · simp at h

/-! ### The row walks -/

/-- Unfolding `rowWalk = some w`: the nodes and the first minimizing crossing exist and `w` is the
concatenation of the
two wall portions and the crossing. -/
theorem rowWalk_some (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool) (x : World π.U
BlockLabel)
    {w : AnyWalk} (h : rowWalk π L φ j upper x = some w) :
    ∃ (gj wj gj' wj' : ℤ) (t : CrossingTriple π φ j (completionWorld π L .primary x)) (s₁ s₃ s :
    AnyWalk),
      primaryNode π L φ j x = some (gj, wj) ∧ primaryNode π L φ (j + 1) x = some (gj', wj') ∧
      crossingMinimizer π φ j (primaryRow j upper) (completionWorld π L .primary x) = some t ∧
      occSegment (copyWalk π (wall g n φ j) (completionWorld π L .primary x)) wj t.1 = some s₁ ∧
      occSegment (copyWalk π (wall g n φ (j + 1)) (completionWorld π L .primary x)) t.2.1 wj' = some
      s₃ ∧
      s₁.append? (⟨_, _, t.2.2⟩ : AnyWalk) = some s ∧ s.append? s₃ = some w := by
  unfold rowWalk at h
  split at h
  · rename_i gj wj gj' wj' t h0 h1 ht
    obtain ⟨s₁, hs₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s₃, hs₃, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨gj, wj, gj', wj', t, s₁, s₃, s, h0, h1, ht, hs₁, hs₃, hs, h⟩
  · simp at h

/-- The height of the row of the column `j` above the nominal height of the column. -/
theorem rowHeight_sub (j : ℤ) (upper : Bool) :
    rowHeight g (primaryRow j upper) - (g.s : ℝ) * j = (if upper then 9 / 16 else 7 / 16) * (g.s :
    ℝ) := by
  rw [rowHeight_primaryRow]; ring

theorem rowWalk_colGood (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) (j : ℤ)
(upper : Bool)
    (hs1 : (g.s : ℝ) < 1 / 10)
    (hG : LongOK π (completionWorld π L .primary x)) (hW : ∀ i : ℤ, WallOK π φ i (completionWorld π
    L .primary x))
    {w : AnyWalk} (h : rowWalk π L φ j upper x = some w) : ColGood g n j w := by
  have hs0 := s_pos_real g
  have htl := tol_le g
  have htl3 := tol3_le g
  have htlb := tol_le_band g
  have htol := tol_eq g
  obtain ⟨gj, wj, gj', wj', t, s₁, s₃, s, h0, h1, ht, hs₁, hs₃, hs, hw⟩ :=
    rowWalk_some π L φ j upper x h
  obtain ⟨hpath, hadm⟩ := crossingMinimizer_mem π φ j _ _ ht
  obtain ⟨-, -, hh0⟩ := node_bounds π φ j _ hG (hW j) h0
  obtain ⟨-, -, hh1⟩ := node_bounds π φ (j + 1) _ hG (hW (j + 1)) h1
  obtain ⟨c0, c1⟩ :=
    crossing_endpoint_heights π φ j (primaryRow j upper) _ hs1 (hW j) (hW (j + 1)) t hadm
  have hrow := rowHeight_sub (g := g) j upper
  have hα : 7 / 16 * (g.s : ℝ) ≤ (if upper then 9 / 16 else 7 / 16) * (g.s : ℝ) ∧
      (if upper then 9 / 16 else 7 / 16) * (g.s : ℝ) ≤ 9 / 16 * (g.s : ℝ) := by
    cases upper <;> constructor <;> simp <;> nlinarith
  set α : ℝ := (if upper then 9 / 16 else 7 / 16) with hαdef
  rw [abs_le] at hh0 hh1 c0 c1
  -- the three pieces
  have v₁ := wallSeg_vgood π φ j _ (hW j) hs₁ (by linarith [hh0.1]) (by linarith [c0.1, c0.2, hα.2])
  have v₂ := crossing_vgood (n := n) φ j (primaryRow j upper) t.2.2 hadm hs1 (by rw [hrow]; linarith
  [hα.1])
    (by rw [hrow]; linarith [hα.2])
  have v₃ := wallSeg_vgood π φ (j + 1) _ (hW (j + 1)) hs₃ (by linarith [c1.1, c1.2, hα.1, hrow])
    (by linarith [hh1.2])
  push_cast at v₃
  have vs := VGood.append hs v₁ v₂ (lo := (j : ℝ) - (g.s : ℝ) / 19) (hi := (j : ℝ) + 1 + (g.s : ℝ) /
  19)
    (δ := 2 * (g.s : ℝ) / 19) (B := 3 * (g.s : ℝ) / 5) (by linarith) (by linarith) (by linarith) (by
    linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have vw := VGood.append hw vs v₃ (lo := (j : ℝ) - (g.s : ℝ) / 19) (hi := (j : ℝ) + 1 + (g.s : ℝ) /
  19)
    (δ := 2 * (g.s : ℝ) / 19) (B := 3 * (g.s : ℝ) / 5) (by linarith) (by linarith) (by linarith) (by
    linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨vw, ?_, ?_⟩
  · rw [(AnyWalk.append?_start_finish hw).1, (AnyWalk.append?_start_finish hs).1,
      (occSegment_start_finish _ hs₁).1]
    have := (hW j (wj : ℝ)).1
    rw [walkPoint_intCast] at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · rw [(AnyWalk.append?_start_finish hw).2, (occSegment_start_finish _ hs₃).2]
    have := (hW (j + 1) (wj' : ℝ)).1
    rw [walkPoint_intCast] at this
    push_cast at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]

/-! ### The walk of the column and the chain of columns -/

theorem columnWalk_colGood (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) (j : ℤ)
    (hs1 : (g.s : ℝ) < 1 / 10)
    (hG : LongOK π (completionWorld π L .primary x)) (hW : ∀ i : ℤ, WallOK π φ i (completionWorld π
    L .primary x))
    {w : AnyWalk} (h : columnWalk π L φ j x = some w) : ColGood g n j w := by
  unfold columnWalk at h
  split_ifs at h
  · exact longPortion_colGood π L φ x j hG hW h
  · exact rowWalk_colGood π L φ x j false hs1 hG hW h
  · exact rowWalk_colGood π L φ x j true hs1 hG hW h

/-- The geometry of the concatenation of the columns `t, …, t + k - 1`. -/
structure ChainGood (g : RoadGeometry f) (n : ℕ+) (t : ℤ) (k : ℕ) (w : AnyWalk) : Prop where
  good : VGood g n ((t : ℝ) - (g.s : ℝ) / 19) ((t : ℝ) + k + (g.s : ℝ) / 19) (2 * (g.s : ℝ) / 19)
    (3 * (g.s : ℝ) / 5) w
  start : |abCoord g ((1 / (n : ℝ)) • toPlane w.start) 0 - (t : ℝ)| ≤ 3 * tol g
  finish : |abCoord g ((1 / (n : ℝ)) • toPlane w.finish) 0 - ((t : ℝ) + k)| ≤ 3 * tol g

theorem chain_good (F : ℤ → Option AnyWalk) (t : ℤ) (hF : ∀ j w, F j = some w → ColGood g n j w) :
    ∀ k : ℕ, 1 ≤ k → ∀ w : AnyWalk, chainWalk F t k = some w → ChainGood g n t k w := by
  have hs0 := s_pos_real g
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ w hw
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hc := hF t w (by simpa [chainWalk] using hw)
      refine ⟨?_, ?_, ?_⟩
      · simpa using hc.good
      · exact hc.start
      · simpa using hc.finish
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      change (chainWalk F t (k' + 1)).bind (fun u => (F (t + ((k' + 1 : ℕ) : ℤ))).bind fun v =>
      u.append? v) =
        some w at hw
      obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.1 hw
      have cu := ih hk u hu
      have cv := hF _ v hv
      have hg := VGood.append hw cu.good cv.good (lo := (t : ℝ) - (g.s : ℝ) / 19)
        (hi := (t : ℝ) + ((k' + 1 + 1 : ℕ) : ℝ) + (g.s : ℝ) / 19) (δ := 2 * (g.s : ℝ) / 19)
        (B := 3 * (g.s : ℝ) / 5) (by linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) le_rfl le_rfl (by push_cast; linarith)
        le_rfl le_rfl
      refine ⟨hg, ?_, ?_⟩
      · rw [(AnyWalk.append?_start_finish hw).1]
        exact cu.start
      · rw [(AnyWalk.append?_start_finish hw).2]
        have := cv.finish
        push_cast at this ⊢
        rw [abs_le] at this ⊢
        constructor <;> linarith [this.1, this.2]

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux
