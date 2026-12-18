/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PureNames

/-!
# Lifting the words after copying the mixed edges

Each mixed edge receives one parallel copy. Its original retains the
old name, and its copy takes the new name. An unmixed edge changes
name only when a lift of a complementary occurrence requires it.
All lifts preserve their original orientation.
-/

@[expose] public section

open Finset
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.positions))

/-- The original edges together with a second copy of the mixed edges. -/
abbrev mixedE := Fin m.edges ⊕ ↥(mixedEdges m.X i H)

/-- Send an edge of the split graph to its original edge. -/
def forgetE : m.mixedE i H → Fin m.edges := Sum.elim id Subtype.val

/-- The sign recorded on the chosen flag of the edge. -/
def plus (e : Fin m.edges) := (m.X.direction (m.X.label (e, true))).2

open scoped Classical in
/-- Name original edges by their retained generators and leave the added copies unnamed. -/
def mixedName : m.mixedE i H → Option (Fin m.letters)
  | .inr _ => none
  | .inl e =>
    if NeedsName m.X i (m.X.occ (m.X.letter i) \ H) e ∧ e ∉ mixedEdges m.X i H then
      none
    else some (m.X.letter (m.X.label (e, true)))

/-- Choose the flag above an original disk occurrence, switching copies when required by the cut. -/
def pickEnd (p : Fin m.positions) (t : ℕ) : m.mixedE i H × Bool :=
  let a := m.disks.endAt p t
  (if h : p ∈ m.X.occ (m.X.letter i) \ H ∧ a.1 ∈ mixedEdges m.X i H then
    .inr ⟨a.1, h.2⟩ else .inl a.1, a.2)

theorem pick_old (p : Fin m.positions) (t : ℕ) :
    (m.forgetE i H (m.pickEnd i H p t).1, (m.pickEnd i H p t).2) = m.disks.endAt p t := by
  dsimp only [pickEnd]
  split <;> rfl

private theorem required_letter {e : Fin m.edges} (he : NeedsName m.X i H e) :
    m.X.letter (m.X.label (e, true)) = m.X.letter i := by
  obtain ⟨d, hd, _⟩ := he
  exact (m.edge_letter (e, d)).trans (congrArg m.X.letter hd)

theorem mixedName_old (e : m.mixedE i H) :
    (m.mixedName i H e).getD (m.X.letter i) =
      m.X.letter (m.X.label (m.forgetE i H e, true)) := by
  rcases e with e|e
  · rw [mixedName]
    split
    · rename_i h
      exact (m.required_letter i _ h.1).symm
    · rfl
  · exact (m.required_letter i H
      ((mem_mixedEdges m.X m.disks.consistent i H _).mp e.property).1).symm

theorem mixedName_left (e : ↥(mixedEdges m.X i H)) :
    m.mixedName i H (.inl e.val) = some (m.X.letter i) := by
  have he := ((mem_mixedEdges m.X m.disks.consistent i H _).mp e.property).1
  rw [mixedName, ite_eq_right (fun h => h.2 e.property), m.required_letter i H he]

theorem mixedName_right (e : ↥(mixedEdges m.X i H)) :
    m.mixedName i H (.inr e) = none := rfl

theorem pick_name (p : Fin m.positions) (t : ℕ) (ht : t < m.X.k (m.X.owner p)) :
    m.mixedName i H (m.pickEnd i H p t).1 = m.rename i H p := by
  let L := m.X.occ (m.X.letter i) \ H
  let e := (m.disks.endAt p t).1
  have eq : m.X.letter (m.X.label (e, true)) = m.X.letter (m.W.start p) :=
    (m.edge_letter _).trans (congrArg m.X.letter (m.disks.labels p t ht))
  dsimp only [pickEnd]
  by_cases hp : p ∈ L
  · rw [rename, ite_eq_left hp]
    by_cases he : e ∈ mixedEdges m.X i H
    · rw [dite_eq_left ⟨hp, he⟩]
      rfl
    · have h := m.needsName_of_lift i L p hp (mem_sdiff.mp hp).1 t ht
      rw [dite_eq_right (fun hh => he hh.2), mixedName, ite_eq_left ⟨h, he⟩]
  · have hn : ¬ (NeedsName m.X i L e ∧ e ∉ mixedEdges m.X i H) := by
      rintro ⟨h, he⟩
      have ho := (m.W.occurs _ p).mpr (eq.symm.trans (m.required_letter i L h))
      have hh : p ∈ H := by_contra fun h' => hp (mem_sdiff.mpr ⟨ho, h'⟩)
      exact he ((mem_mixedEdges m.X m.disks.consistent i H e).mpr
        ⟨m.needsName_of_lift i H p hh ho t ht, h⟩)
    rw [dite_eq_right (fun hh => hp hh.1), mixedName, ite_eq_right hn, rename, ite_eq_right hp, eq]

theorem mixedName_onto (P : m.Polygon) (pos : 0 < (mixedEdges m.X i H).card) :
    Function.Surjective (m.mixedName i H) := by
  obtain ⟨e, he⟩ := card_pos.mp pos
  rintro (_|a)
  · exact ⟨.inr ⟨e, he⟩, rfl⟩
  · by_cases ha : a = m.X.letter i
    · exact ⟨.inl e, (m.mixedName_left i H ⟨e, he⟩).trans (congrArg some ha.symm)⟩
    obtain ⟨f, hf⟩ := P.letters_onto e a
    refine ⟨.inl f, ?_⟩
    rw [mixedName, ite_eq_right]
    · exact congrArg some hf
    · exact fun h => ha (hf.symm.trans (m.required_letter i _ h.1))

end WhiteheadDirect.Model
