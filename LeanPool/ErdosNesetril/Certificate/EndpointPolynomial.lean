/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.LossExpansion
public import LeanPool.ErdosNesetril.Stability.PathMoments

/-! The exact polynomial on the four labelled endpoints in Lemma 3.4(iv).
The next expansion partitions these assignments by their active masks. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)

/-- Fix orientations of the two marked edges. -/
def endpointAssignment (e f : H.Dart) : Fin 4 → V :=
  Fin.append ![e.fst, e.snd] ![f.fst, f.snd]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem endpoint_values (e f : H.Dart) :
    endpointAssignment H e f 0 = e.fst ∧ endpointAssignment H e f 1 = e.snd ∧
      endpointAssignment H e f 2 = f.fst ∧ endpointAssignment H e f 3 = f.snd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Fin.append_left _ _ (0 : Fin 2)
  · exact Fin.append_left _ _ (1 : Fin 2)
  · exact Fin.append_right _ _ (0 : Fin 2)
  · exact Fin.append_right _ _ (1 : Fin 2)

/-- Between the two marked endpoint pairs, at least one adjacency triggers
deletion of the second edge. -/
def pairDeleted (π : Fin 4 → V) : Prop :=
  H.Adj (π 0) (π 2) ∨ H.Adj (π 0) (π 3) ∨ H.Adj (π 1) (π 2) ∨ H.Adj (π 1) (π 3)

instance (π : Fin 4 → V) : Decidable (pairDeleted H π) := by
  unfold pairDeleted
  infer_instance

/-- The vertices counted by the boundary factor for a chosen endpoint. -/
def boundary (π : Fin 4 → V) (i : Fin 4) (z : V) : Prop :=
  H.Adj (π i) z ∧ (H.Adj (π 0) z ∨ H.Adj (π 1) z)

instance (π : Fin 4 → V) (i : Fin 4) (z : V) : Decidable (boundary H π i z) := by
  unfold boundary
  infer_instance

/-- The extra slack at the second marked edge when it survives. -/
noncomputable def boundarySum (π : Fin 4 → V) : ℝ :=
  ((Finset.univ.filter (boundary H π 2)).card + (Finset.univ.filter (boundary H π 3)).card : ℝ) / D

/-- The loss polynomial evaluated on the four endpoint images. -/
noncomputable def endpointPolynomial (π : Fin 4 → V) : ℝ :=
  let s := deficit H D (π 2) + deficit H D (π 3)
  let b := boundarySum H D π
  if pairDeleted H π then Φ s else -(1 + 4 * s) * b - 2 * b ^ 2

private theorem endpoints_deleted (e f : H.Dart) :
    pairDeleted H (endpointAssignment H e f) ↔
      Stability.dartEdge H f ∈ closedConflictSet H (Stability.dartEdge H e) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := endpoint_values H e f
  rw [mem_closedConflictSet]
  simp only [pairDeleted, h₀, h₁, h₂, h₃, Stability.dartEdge, SimpleGraph.Dart.edge, Sym2.mem_iff]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, .inl rfl, _, .inl rfl, h⟩
    · exact ⟨_, .inl rfl, _, .inr rfl, h⟩
    · exact ⟨_, .inr rfl, _, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, _, .inr rfl, h⟩
  · rintro ⟨_, h₁' | h₁', _, h₂' | h₂', h⟩ <;> subst_vars <;> tauto

private theorem endpoint_boundary (e f : H.Dart) (i : Fin 4) :
    (Finset.univ.filter (boundary H (endpointAssignment H e f) i)).card =
      lostNeighbours H (Stability.dartEdge H e) (endpointAssignment H e f i) := by
  obtain ⟨h₀, h₁, _, _⟩ := endpoint_values H e f
  unfold lostNeighbours
  congr 1
  ext z
  have he : deletionSet H (Stability.dartEdge H e) =
      H.neighborFinset e.fst ∪ H.neighborFinset e.snd := by
    ext z
    simp only [deletionSet, Stability.dartEdge, SimpleGraph.Dart.edge, Sym2.toFinset_mk_eq,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨x, hx | hx, hz⟩ <;> subst x
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact ⟨e.fst, Or.inl rfl, hz⟩
      · exact ⟨e.snd, Or.inr rfl, hz⟩
  simp [boundary, h₀, h₁, he]

private theorem polynomial_eq_pairLoss (e f : H.Dart) :
    endpointPolynomial H D (endpointAssignment H e f) =
      pairLoss H D (Stability.dartEdge H e) (Stability.dartEdge H f) := by
  let π := endpointAssignment H e f
  obtain ⟨_, _, h₂, h₃⟩ := endpoint_values H e f
  have hs : edgeSlack H D (Stability.dartEdge H f) = deficit H D (π 2) + deficit H D (π 3) := by
    unfold Stability.dartEdge SimpleGraph.Dart.edge
    rw [edgeSlack_mk D f.adj]
    unfold deficit
    rw [show π 2 = f.fst from h₂, show π 3 = f.snd from h₃]
    ring
  have hb : extraSlack H D (Stability.dartEdge H e) (Stability.dartEdge H f) = boundarySum H D π
    := by
    have hends : (Stability.dartEdge H f).val.toFinset = {f.fst, f.snd} := by
      simp only [Stability.dartEdge, SimpleGraph.Dart.edge, Sym2.toFinset_mk_eq]
    unfold extraSlack boundarySum
    rw [hends, Finset.sum_insert (Finset.notMem_singleton.mpr f.adj.ne), Finset.sum_singleton]
    simp only [π, endpoint_boundary, h₂, h₃]
  unfold endpointPolynomial pairLoss
  rw [hs, hb]
  by_cases h : pairDeleted H π
  · rw [ite_eq_left h, ite_eq_left ((endpoints_deleted H e f).mp h), sub_zero]
  · rw [ite_eq_right h, ite_eq_right ((endpoints_deleted H e f).not.mp h)]
    unfold Φ
    ring

/-- The two choices of orientation of each mark give exactly four ordered
dart pairs over every ordered pair of unordered edges. -/
theorem sum_weighted_endpointPolynomial (w : Edge H → ℝ) :
    (∑ e : H.Dart, ∑ f : H.Dart,
      w (Stability.dartEdge H e) * w (Stability.dartEdge H f) *
        endpointPolynomial H D (endpointAssignment H e f)) =
      4 * ∑ e : Edge H, w e * loss H D w e := by
  simp_rw [polynomial_eq_pairLoss, mul_assoc]
  have he (e : H.Dart) :
      (∑ f : H.Dart, w (Stability.dartEdge H e) *
        (w (Stability.dartEdge H f) * pairLoss H D (Stability.dartEdge H e) (Stability.dartEdge
          H f))) =
        w (Stability.dartEdge H e) * (2 * loss H D w (Stability.dartEdge H e)) := by
    rw [← Finset.mul_sum, loss_eq_sum_pairLoss H D w]
    exact congrArg (w (Stability.dartEdge H e) * ·)
      (Stability.sum_dartWeight H (fun f => w f * pairLoss H D (Stability.dartEdge H e) f))
  simp_rw [he]
  rw [Stability.sum_dartWeight H (fun e => w e * (2 * loss H D w e))]
  simp_rw [show ∀ e : Edge H, w e * (2 * loss H D w e) = 2 * (w e * loss H D w e) by
    intro e; ring]
  rw [← Finset.mul_sum]
  ring

end EN.Certificate
