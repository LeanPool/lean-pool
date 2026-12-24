/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotCounts

/-!
# Indexing the turns that cross a pivot cut

Index a turn by the position traversed immediately after it. The
direction inside the cut is either the start of this position or
the terminal direction of the preceding position. These alternatives
recover exactly the two orientations in the weighted crossing count.
-/

@[expose] public section

open Finset
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (H : Finset (Fin m.dirs))

/-- The two directions of the occurrence lie on opposite sides of the cut. -/
def crosses (p : Fin m.positions) : Prop :=
  (m.W.start p ∈ H ∧ m.X.other (m.W.start p) p ∉ H) ∨
    (m.X.other (m.W.start p) p ∈ H ∧ m.W.start p ∉ H)

instance (p : Fin m.positions) : Decidable (m.crosses H p) := by
  unfold crosses
  infer_instance

theorem cross_next (p : Fin m.positions) :
    m.crosses H (m.W.next p) ↔
      (m.W.start (m.W.next p) ∈ H ∧ m.X.opp (m.W.start p) ∉ H) ∨
      (m.X.opp (m.W.start p) ∈ H ∧ m.W.start (m.W.next p) ∉ H) := by
  rw [crosses, m.back]

/-- View the cyclic successor as a permutation of the finite position type. -/
def successor : Equiv.Perm (Fin m.positions) := by
  have h : Function.Surjective m.W.next := m.X.predecessor m.W
  exact Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr h, h⟩

/-- Associate a crossing occurrence with the direction in the cut and its position index. -/
def crossPair (p : Fin m.positions) : Σ _ : Fin m.dirs, Fin m.positions :=
  if m.W.start p ∈ H then ⟨m.W.start p, p⟩ else
    let q := m.successor.symm p
    ⟨m.X.opp (m.W.start q), q⟩

/-- Recover the associated crossing occurrence from a direction and position pair. -/
def crossPos (a : Σ _ : Fin m.dirs, Fin m.positions) :=
  if a.1 = m.W.start a.2 then a.2 else m.W.next a.2

theorem pair_mem (p : Fin m.positions) (hp : m.crosses H p) :
    m.crossPair H p ∈ m.pivotCrossings H := by
  rcases hp with ⟨h, k⟩|⟨h, k⟩
  · rw [crossPair, ite_eq_left h, pivotCrossings, mem_sigma, mem_filter]
    exact ⟨h, (m.W.occurs _ _).mpr rfl, k⟩
  · let q := m.successor.symm p
    have eq : m.W.next q = p := m.successor.apply_symm_apply p
    have he := m.back q
    rw [eq] at he
    rw [crossPair, ite_eq_right k, pivotCrossings, mem_sigma, mem_filter]
    rw [he] at h
    exact ⟨h, (m.W.occurs _ _).mpr (m.X.letter_opp _).symm, by
      change m.X.other (m.X.opp (m.W.start q)) q ∉ H
      rw [m.W.turn, eq]
      exact k⟩

theorem pos_mem (a : Σ _ : Fin m.dirs, Fin m.positions)
    (ha : a ∈ m.pivotCrossings H) : m.crosses H (m.crossPos a) ∧ m.crossPair H (m.crossPos a) =
      a := by
  obtain ⟨i, p⟩ := a
  simp only [pivotCrossings, mem_sigma, mem_filter] at ha
  obtain ⟨hi, hp, ho⟩ := ha
  rcases m.X.same_or_opposite ((m.W.occurs _ _).mp hp).symm with h|h
  · subst i
    simp only [crossPos, ite_true, crossPair, hi]
    exact ⟨.inl ⟨hi, ho⟩, trivial⟩
  · subst i
    rw [m.W.turn] at ho
    have prev : m.successor.symm (m.W.next p) = p := m.successor.symm_apply_apply p
    simp only [crossPos, ite_eq_right (opposite_ne m.X _), cross_next, crossPair, ite_eq_right
      ho, prev]
    exact ⟨.inr ⟨hi, ho⟩, trivial⟩

/-- Identify crossing positions with the pairs counted by the cut. -/
def crossIndex : {p : Fin m.positions // m.crosses H p} ≃ ↥(m.pivotCrossings H) where
  toFun p := ⟨m.crossPair H p.val, m.pair_mem H _ p.property⟩
  invFun a := ⟨m.crossPos a.val, (m.pos_mem H _ a.property).1⟩
  left_inv p := by
    apply Subtype.ext
    change m.crossPos (m.crossPair H p.val) = p.val
    unfold crossPair
    split
    · simp [crossPos]
    · simp only [crossPos, ite_eq_right (opposite_ne m.X _)]
      exact m.successor.apply_symm_apply p.val
  right_inv a := Subtype.ext (m.pos_mem H _ a.property).2

theorem cross_owner (p : {p : Fin m.positions // m.crosses H p}) :
    m.X.owner (m.crossIndex H p).val.2 = m.X.owner p.val := by
  change m.X.owner (m.crossPair H p.val).2 = _
  unfold crossPair
  split
  · rfl
  · exact (m.W.same _).symm.trans (congrArg m.X.owner (m.successor.apply_symm_apply _))

end WhiteheadDirect.Model
