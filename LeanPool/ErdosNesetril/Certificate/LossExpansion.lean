/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.LossCount
public import LeanPool.ErdosNesetril.Certificate.LabelledDensity

/-! Rewrite the weighted potential loss exactly as a sum over ordered pairs
of edges. Adjacent images are allowed to coincide across the two marks,
as stipulated by faithfulness in equation (1). -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)

/-- The number of neighbours of a vertex deleted by the marked edge. -/
def lostNeighbours (e : Edge H) (v : V) : ℕ :=
  (H.neighborFinset v ∩ deletionSet H e).card

/-- The extra slack at a surviving edge contributed by deleted neighbours. -/
noncomputable def extraSlack (e f : Edge H) : ℝ :=
  (∑ x ∈ f.val.toFinset, (lostNeighbours H e x : ℝ)) / D

private theorem induced_degree_add_lost (e : Edge H)
    (S : Set V) [DecidablePred (· ∈ S)] (hS : S = {v | v ∉ deletionSet H e})
    (v : S) :
    (H.induce S).degree v + lostNeighbours H e v = H.degree v := by
  have h := congrArg Finset.card (H.map_neighborFinset_induce v)
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at h
  have hkeep : H.neighborFinset v ∩ S.toFinset =
      (H.neighborFinset v).filter (fun x => x ∉ deletionSet H e) := by
    ext x
    simp [hS]
  have hlose : H.neighborFinset v ∩ deletionSet H e =
      (H.neighborFinset v).filter (fun x => x ∈ deletionSet H e) := by
    ext x
    simp
  rw [h, hkeep, lostNeighbours, hlose, add_comm, Finset.card_filter_add_card_filter_not]
  exact H.card_neighborFinset_eq_degree v

private theorem induced_slack (e : Edge H) (S : Set V) [DecidablePred (· ∈ S)]
    (hS : S = {v | v ∉ deletionSet H e})
    (f : Edge (H.induce S)) :
    edgeSlack (H.induce S) D f =
      edgeSlack H D ((SimpleGraph.Embedding.induce (G := H) S).mapEdgeSet f) +
        extraSlack H D e ((SimpleGraph.Embedding.induce (G := H) S).mapEdgeSet f) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := f
  have hxy' := (H.induce S).mem_edgeSet.mp hxy
  have hxyH : H.Adj (x : V) (y : V) := hxy'
  change edgeSlack (H.induce S) D ⟨s(x, y), hxy⟩ =
    edgeSlack H D ⟨s((x : V), y), H.mem_edgeSet.mpr hxyH⟩ +
      extraSlack H D e ⟨s((x : V), y), H.mem_edgeSet.mpr hxyH⟩
  have hx : ((H.induce S).degree x : ℝ) + lostNeighbours H e x = H.degree x := by
    exact_mod_cast induced_degree_add_lost H e S hS x
  have hy : ((H.induce S).degree y : ℝ) + lostNeighbours H e y = H.degree y := by
    exact_mod_cast induced_degree_add_lost H e S hS y
  rw [edgeSlack_mk D hxy', edgeSlack_mk D hxyH]
  simp only [extraSlack, Sym2.toFinset_mk_eq, Finset.sum_insert, Finset.mem_singleton,
    hxyH.ne, not_false_eq_true, Finset.sum_singleton]
  rw [← hx, ← hy]
  ring

/-- An edge pair contributes the full potential when the second edge is
deleted and the change in slack when it survives. -/
noncomputable def pairLoss (e f : Edge H) : ℝ :=
  Φ (edgeSlack H D f) -
    if f ∈ closedConflictSet H e then 0 else Φ (edgeSlack H D f + extraSlack H D e f)

theorem loss_eq_sum_pairLoss (w : Edge H → ℝ) (e : Edge H) :
    loss H D w e = ∑ f : Edge H, w f * pairLoss H D e f := by
  classical
  let S : Set V := {v | v ∉ deletionSet H e}
  let inclusion := SimpleGraph.Embedding.induce (G := H) S
  have hspace : Finset.univ.map inclusion.mapEdgeSet =
      Finset.univ.filter (fun f => f ∉ closedConflictSet H e) := by
    ext f
    rw [mem_inducedEdgeImage, Finset.mem_filter]
    simp [S, closedConflictSet, Finset.Nonempty, Sym2.mem_toFinset]
  change potential H D w - potential (H.induce S) D (fun f => w (inclusion.mapEdgeSet f)) = _
  have hsurv :
      potential (H.induce S) D (fun f => w (inclusion.mapEdgeSet f)) =
        ∑ f : Edge H with f ∉ closedConflictSet H e,
          w f * Φ (edgeSlack H D f + extraSlack H D e f) := by
    rw [← hspace, Finset.sum_map]
    unfold potential
    exact Finset.sum_congr rfl fun f _ => by rw [induced_slack H D e S rfl f]
  rw [hsurv]
  unfold potential pairLoss
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun f _ => by
    by_cases hf : f ∈ closedConflictSet H e <;> simp [hf]

end EN.Certificate
