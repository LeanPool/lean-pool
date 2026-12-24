/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Relabel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedNames

/-!
# Polygon data for splitting a letter with mixed lifts

Keep all old disks and add a single target bigon with one lift for
each mixed edge. The two sides of each lifted bigon are the original
edge and its copy with opposite orientations.
-/

@[expose] public section

open CyclicTowers.Counting
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.positions))

/-- Enumerate the copied mixed edges by their finite cardinality. -/
def mixedCopy : Fin (mixedEdges m.X i H).card ≃ ↥(mixedEdges m.X i H) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

theorem plus_label (e : Fin m.edges) :
    (m.X.direction (m.X.label (e, m.plus e))).2 = true := by
  cases h : m.plus e
  · have hh := m.disks.consistent e true
    change m.X.label (e, false) = _ at hh
    rw [hh]
    simp only [Diagram.opp, Equiv.apply_symm_apply]
    change (!m.plus e) = true
    rw [h]; rfl
  · exact h

theorem minus_label (e : Fin m.edges) :
    (m.X.direction (m.X.label (e, !m.plus e))).2 = false := by
  simp only [m.disks.consistent, Diagram.opp, Equiv.apply_symm_apply, m.plus_label, Bool.not_true]

/-- The multiplicities of the original words together with the multiplicity of the added word. -/
def mixedK : Fin m.faces ⊕ Unit → ℕ :=
  Sum.elim m.X.k (fun _ => (mixedEdges m.X i H).card)

/-- Reindex the faces of the split model by original faces and new mixed faces. -/
def mixedFace : (Σ j, Fin (m.mixedK i H j)) ≃
    ((Σ j : Fin m.faces, Fin (m.X.k j)) ⊕ ↥(mixedEdges m.X i H)) where
  toFun
    | ⟨.inl j, k⟩ => .inl ⟨j, k⟩
    | ⟨.inr _, k⟩ => .inr (m.mixedCopy i H k)
  invFun
    | .inl ⟨j, k⟩ => ⟨.inl j, k⟩
    | .inr e => ⟨.inr (), (m.mixedCopy i H).symm e⟩
  left_inv := by
    rintro ⟨j|⟨⟩, k⟩
    · rfl
    · exact congrArg (fun k => (⟨.inr (), k⟩ : Σ j, Fin (m.mixedK i H j)))
         ((m.mixedCopy i H).symm_apply_apply k)
  right_inv := by
    rintro (⟨j, k⟩|e)
    · rfl
    · exact congrArg Sum.inr ((m.mixedCopy i H).apply_symm_apply e)

/-- The initial generator and sign of each old or adjoined occurrence. -/
def mixedStart : Fin m.positions ⊕ Bool → Option (Fin m.letters) × Bool
  | .inl p => (m.rename i H p, (m.X.direction (m.W.start p)).2)
  | .inr true => (some (m.X.letter i), true)
  | .inr false => (none, false)

/-- The word containing each old position or adjoined position. -/
def mixedOwner : Fin m.positions ⊕ Bool → Fin m.faces ⊕ Unit
  | .inl p => .inl (m.X.owner p)
  | .inr _ => .inr ()

variable (positive : 0 < (mixedEdges m.X i H).card)

/-- Choose edge flags for both the original and added disk occurrences in the split model. -/
def mixedEnds (positive : 0 < (mixedEdges m.X i H).card) :
    Fin m.positions ⊕ Bool → ℕ → m.mixedE i H × Bool
  | .inl p, t => m.pickEnd i H p t
  | .inr b, t =>
    let e := m.mixedCopy i H (if h : t < (mixedEdges m.X i H).card then ⟨t, h⟩ else ⟨0, positive⟩)
    if b then (.inl e.val, m.plus e.val) else (.inr e, !m.plus e.val)

theorem mixedEnds_true (k : Fin (mixedEdges m.X i H).card) :
    m.mixedEnds i H positive (.inr true) k.val =
      (.inl (m.mixedCopy i H k).val, m.plus (m.mixedCopy i H k).val) := by
  simp only [mixedEnds, dite_eq_left k.isLt, Fin.eta, ite_true]

theorem mixedEnds_false (k : Fin (mixedEdges m.X i H).card) :
    m.mixedEnds i H positive (.inr false) k.val =
      (.inr (m.mixedCopy i H k), !m.plus (m.mixedCopy i H k).val) := by
  simp only [mixedEnds, dite_eq_left k.isLt, Fin.eta, Bool.false_eq_true, ite_false]

namespace Polygon
variable {m : Model.{u}} (P : Polygon m)

/-- Adjoin the short mixed-edge word to the renamed original occurrence lists. -/
def mixedWords : Fin m.faces ⊕ Unit → List (Fin m.positions ⊕ Bool)
  | .inl j => (P.tgt.positions j).map Sum.inl
  | .inr _ => [.inr true, .inr false]

theorem mixedWords_nodup (j : Fin m.faces ⊕ Unit) : (P.mixedWords j).Nodup := by
  rcases j with j|_
  · exact (P.tgt.unique j).map Sum.inl_injective
  · simp [mixedWords]

/-- The cyclic successor on the occurrence lists of the split model. -/
def mixedCycle : WordCycle P.mixedWords m.mixedOwner := by
  refine WordCycle.build _ _ ?_ P.mixedWords_nodup ?_
  · rintro (j|⟨⟩) (p|b)
    · rw [mixedWords, List.mem_map_of_injective Sum.inl_injective, P.tgt.owner,
        mixedOwner, Sum.inl.injEq]
    · simp [mixedWords, mixedOwner]
    · simp [mixedWords, mixedOwner]
    · cases b <;> simp [mixedWords, mixedOwner]
  · rintro (j|⟨⟩)
    · simp [mixedWords, P.nonempty_word j]
    · simp [mixedWords]

theorem mixedCycle_inl (p : Fin m.positions) :
    P.mixedCycle.next (.inl p) = .inl (m.W.next p) := by
  let j := m.X.owner p
  obtain ⟨u, v, h⟩ := List.append_of_mem ((P.tgt.owner j p).mpr rfl)
  have w : P.mixedWords (.inl j) = u.map Sum.inl ++ .inl p :: v.map Sum.inl := by
    rw [mixedWords, h, List.map_append, List.map_cons]
  rw [P.mixedCycle.order _ _ _ _ w, ← List.map_append, List.getLast?_map,
    Option.getD_map, P.order _ _ _ _ h]

theorem mixedCycle_inr (b : Bool) : P.mixedCycle.next (.inr b) = .inr (!b) := by
  cases b
  · exact P.mixedCycle.order (.inr ()) (.inr false) [.inr true] [] rfl
  · exact P.mixedCycle.order (.inr ()) (.inr true) [] [.inr false] rfl

private theorem graph_join (p : Fin m.positions) (t : ℕ) (ht : t < m.X.k (m.X.owner p)) :
    (Relabel.graph P).vertex (reverseEnd (m.disks.endAt p t)) =
      (Relabel.graph P).vertex (m.disks.endAt (m.W.next p) t) := by
  apply (Relabel.graph P).point_injective
  rw [← GraphIndex.starts, ← GraphIndex.starts]
  change m.walk P.src.edge _ 0 = m.walk P.src.edge _ 0
  rw [P.src.starts, P.src.starts, m.disks.joins p t ht]

variable (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (positive : 0 < (mixedEdges m.X i H).card)

/-- The graph, boundary-word and disk data for the mixed-edge split. -/
def mixedPlan (positive : 0 < (mixedEdges m.X i H).card) :
    Plan (Fin m.vertices) (m.mixedE i H) (Option (Fin m.letters))
      (Fin m.faces ⊕ Unit) (Fin m.positions ⊕ Bool)
      ((Σ j : Fin m.faces, Fin (m.X.k j)) ⊕ ↥(mixedEdges m.X i H)) where
  vertex a := (Relabel.graph P).vertex (m.forgetE i H a.1, a.2)
  label a := (m.mixedName i H a.1, (m.X.direction (m.X.label (m.forgetE i H a.1, a.2))).2)
  start := m.mixedStart i H
  ends := m.mixedEnds i H positive
  owner := m.mixedOwner
  k := m.mixedK i H
  face := m.mixedFace i H
  w := P.mixedWords
  cycle := P.mixedCycle
  nodup := P.mixedWords_nodup
  pos := by
    rintro (j|_)
    · exact m.pos j
    · exact positive
  consistent e b := by
    simp only [m.disks.consistent, Diagram.opp, Equiv.apply_symm_apply]
  reads := by
    rintro (p|b) t ht
    · rw [mixedEnds, mixedStart, m.pick_name i H p t ht, m.pick_old, m.disks.labels p t ht]
    · let k : Fin (mixedEdges m.X i H).card := ⟨t, ht⟩
      change (_, _) = m.mixedStart i H (.inr b)
      have he := m.mixedEnds_true i H positive k
      have hf := m.mixedEnds_false i H positive k
      dsimp only [k] at he hf
      cases b
      · rw [hf, mixedStart]
        exact Prod.ext rfl (m.minus_label _)
      · rw [he, mixedStart]
        exact Prod.ext (m.mixedName_left i H _) (m.plus_label _)
  joins := by
    rintro (p|b) t ht
    · rw [P.mixedCycle_inl, mixedEnds, mixedEnds, m.pick_old]
      have h := congrArg reverseEnd (m.pick_old i H p t)
      exact (congrArg (Relabel.graph P).vertex h).trans (P.graph_join p t ht)
    · let k : Fin (mixedEdges m.X i H).card := ⟨t, ht⟩
      have he := m.mixedEnds_true i H positive k
      have hf := m.mixedEnds_false i H positive k
      dsimp only [k] at he hf
      rw [P.mixedCycle_inr]
      cases b
      · rw [hf, Bool.not_false, he]
        simp only [reverseEnd, Bool.not_not]
        rfl
      · rw [he, Bool.not_true, hf]
        rfl
  onto := m.mixedName_onto i H P positive

@[simp] theorem mixedPlan_face_inl (j : Fin m.faces) (k : Fin (m.X.k j)) :
    (P.mixedPlan i H positive).face ⟨.inl j, k⟩ = .inl ⟨j, k⟩ := rfl

@[simp] theorem mixedPlan_face_inr (k : Fin (mixedEdges m.X i H).card) :
    (P.mixedPlan i H positive).face ⟨.inr (), k⟩ = .inr (m.mixedCopy i H k) := rfl

@[simp] theorem mixedPlan_ends_true (k : Fin (mixedEdges m.X i H).card) :
    (P.mixedPlan i H positive).ends (.inr true) k.val =
      (.inl (m.mixedCopy i H k).val, m.plus (m.mixedCopy i H k).val) :=
  m.mixedEnds_true i H positive k

@[simp] theorem mixedPlan_ends_false (k : Fin (mixedEdges m.X i H).card) :
    (P.mixedPlan i H positive).ends (.inr false) k.val =
      (.inr (m.mixedCopy i H k), !m.plus (m.mixedCopy i H k).val) :=
  m.mixedEnds_false i H positive k

end Polygon
end WhiteheadDirect.Model
