/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkExcessAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic

/-!
# The nodes at the ends of a block walk (helpers for `blockWalk_integrable`)

Source: Part V, Section 9.5. A block walk that exists starts and finishes at primary nodes of the
selected ends
(`blockWalk_nodes`); the clocks of the two occurrences of a primary node are within `6r` of its
crossing parameters
(`node_clocks`); the position of a lattice vertex is the walk point at the integer occurrence
(`walkPoint_intCast`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkIntegrableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- If a chain exists, its first and last pieces exist. -/
theorem chainWalk_ends (fw : ℤ → Option AnyWalk) (t : ℤ) :
    ∀ (k : ℕ) (w : AnyWalk), chainWalk fw t (k + 1) = some w →
      (∃ v, fw t = some v) ∧ ∃ v, fw (t + (k : ℤ)) = some v := by
  intro k
  induction k with
  | zero =>
    intro w hw
    simp only [chainWalk] at hw
    exact ⟨⟨w, hw⟩, ⟨w, by simpa using hw⟩⟩
  | succ k ih =>
    intro w hw
    change ((chainWalk fw t (k + 1)).bind fun u =>
      (fw (t + ((k + 1 : ℕ) : ℤ))).bind fun v => u.append? v) = some w at hw
    obtain ⟨u, hu, hw'⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hw'
    exact ⟨(ih u hu).1, ⟨v, hv⟩⟩

/-- If the alternative walk exists, the primary nodes at the two ends of its cut pair exist. -/
theorem offerBlockWalk_nodes (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) {w : AnyWalk} (hw : offerBlockWalk π L φ m c x = some w) :
    (∃ a b, primaryNode π L φ (pairEnds L m c).1 x = some (a, b)) ∧
      ∃ a b, primaryNode π L φ (pairEnds L m c).2 x = some (a, b) := by
  constructor
  · cases h0 : primaryNode π L φ (pairEnds L m c).1 x with
    | none => simp [offerBlockWalk, h0] at hw
    | some v => exact ⟨v.1, v.2, rfl⟩
  · cases h0 : primaryNode π L φ (pairEnds L m c).2 x with
    | none =>
      cases h1 : primaryNode π L φ (pairEnds L m c).1 x <;> simp [offerBlockWalk, h0, h1] at hw
    | some v => exact ⟨v.1, v.2, rfl⟩

/-- If the block walk exists, the primary nodes at the selected ends exist. -/
theorem blockWalk_nodes (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel)
    {w : AnyWalk} (hw : blockWalk π L φ m x = some w) :
    (∃ a b, primaryNode π L φ (selectedEnd π L φ m x) x = some (a, b)) ∧
      ∃ a b, primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (a, b) := by
  rcases blockWalk_eq_primary_or_offer π L φ m x with h | h
  · rw [h] at hw
    unfold primaryBlockWalk at hw
    obtain ⟨k, hk⟩ : ∃ k, (selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat = k + 1 := by
      cases hk0 : (selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat with
      | zero => rw [hk0] at hw; simp [chainWalk] at hw
      | succ k => exact ⟨k, rfl⟩
    rw [hk] at hw
    obtain ⟨⟨v₁, h₁⟩, ⟨v₂, h₂⟩⟩ := chainWalk_ends _ _ k w hw
    have e : selectedEnd π L φ m x + (k : ℤ) + 1 = selectedEnd π L φ (m + 1) x := by omega
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨a, b, ha⟩, -⟩ := BlockWalkExcessAux.column_nodes π L φ x h₁
      exact ⟨a, b, ha⟩
    · obtain ⟨-, ⟨a, b, ha⟩⟩ := BlockWalkExcessAux.column_nodes π L φ x h₂
      rw [e] at ha
      exact ⟨a, b, ha⟩
  · rw [h] at hw
    have hp := pairEnds_selectedPair π L φ m x
    obtain ⟨h1, h2⟩ := offerBlockWalk_nodes π L φ m _ x hw
    rw [hp] at h1 h2
    exact ⟨h1, h2⟩

/-- The clocks of the two occurrences of a primary node are within `6r` of the crossing parameters.
-/
theorem node_clocks (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel) {gj wj
  : ℤ}
    (h : primaryNode π L φ j x = some (gj, wj)) :
    |(copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 gj - j| ≤ 6 * ((g.s : ℝ) /
      1000) ∧
      |(copyWalk π (wall g n φ j) (completionWorld π L .primary x)).val.2 wj -
        copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g)| ≤ 6 * ((g.s : ℝ) / 1000) := by
  have h' : crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g)
      (completionWorld π L .primary x) = some (gj, wj) := h
  obtain ⟨h1, h2⟩ := CrossingTripLocal.crossingIdx_spec (r := (g.s : ℝ) / 1000) h'
  rw [PrimaryNodeSpecAux.longRoad_param] at h1
  exact ⟨h1, h2⟩

/-- The position of the vertex at an integer occurrence. -/
theorem walkPoint_intCast (p : ParametrizedWalk) (k : ℤ) : walkPoint p (k : ℝ) = toPlane (p.val.1 k)
  := by
  simp [walkPoint]

end AhlbergHoffman.Strict.Improvement.BlockWalkIntegrableAux
