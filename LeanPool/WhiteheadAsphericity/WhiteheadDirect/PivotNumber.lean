/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotFinal
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanIndex

/-!
# Multiplicities of the numbered pivot words

Read the retained letters on their original positions. Read the
pivot letter on the connecting edges, one per crossing. In both
cases the position determines the same owning disk as before.
-/

@[expose] public section

noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

/-- The positions bearing the chosen generator after the pivot. -/
abbrev pivotAt (a : Fin m.letters) :=
  {p : m.pivotPos i H // (m.pivotStart i H p).1 = a}

theorem connector_letter (p : m.turnPos H) :
    (m.pivotStart i H (.inr p)).1 = m.X.letter i := by
  rw [pivotStart]
  split
  · rfl
  · exact m.X.letter_opp i

/-- Identify occurrences of a nonpivot generator with its retained positions. -/
def retainedIndex (a : Fin m.letters) (ha : a ≠ m.X.letter i) :
    ↥(m.X.occ a) ≃ m.pivotAt i H a := by
  have lab (p : m.X.occ a) := (m.W.occurs a p.val).mp p.property
  let f (p : m.X.occ a) : m.pivotAt i H a :=
    ⟨.inl ⟨p.val, (lab p).trans_ne ha⟩, lab p⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    exact Subtype.ext (congrArg (fun x : m.pivotAt i H a =>
      m.expandOrigin H (m.includePos i H x.val)) eq)
  · rintro ⟨p|p, hp⟩
    · exact ⟨⟨p.val, (m.W.occurs _ _).mpr hp⟩, rfl⟩
    · exact (ha (hp.symm.trans (m.connector_letter i H p))).elim

/-- Index occurrences of the new pivot generator by crossings of the cut. -/
def connectingIndex : m.turnPos H ≃ m.pivotAt i H (m.X.letter i) := by
  let f (p : m.turnPos H) : m.pivotAt i H (m.X.letter i) :=
    ⟨.inr p, m.connector_letter i H p⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ he => Sum.inr.inj (congrArg Subtype.val he)
  · rintro ⟨p|p, hp⟩
    · exact (p.property hp).elim
    · exact ⟨p, rfl⟩

/-- Transport the pivot occurrence counts along the generator and position equivalences. -/
def pivotReindex (n : Model.{u}) (r : Fin m.letters ≃ Fin n.letters)
    (u : Fin n.positions ≃ m.pivotPos i H)
    (reads : ∀ p, n.X.letter (n.W.start p) = r (m.pivotStart i H (u p)).1)
    (copies : ∀ p, n.X.k (n.X.owner p) =
      m.X.k (m.expandOwner H (m.includePos i H (u p)))) : PivotCounts m n i H := by
  let f (a : Fin m.letters) : ↥(n.X.occ (r a)) ≃ m.pivotAt i H a :=
    Equiv.subtypeEquiv u (fun p => by rw [n.W.occurs, reads, r.apply_eq_iff_eq])
  refine ⟨r, fun a ha => (f a).trans (m.retainedIndex i H a ha).symm,
    ((f _).trans (m.connectingIndex i H).symm).trans (m.crossIndex H), ?_, ?_⟩
  · intro a ha p
    rw [copies]
    change m.X.k (m.expandOwner H (m.includePos i H (f a p).val)) =
      m.X.k (m.X.owner ((m.retainedIndex i H a ha).symm (f a p)).val)
    obtain ⟨q, hq⟩ := (m.retainedIndex i H a ha).surjective (f a p)
    rw [← hq, Equiv.symm_apply_apply]
    rfl
  · intro p
    rw [copies]
    let a := m.X.letter i
    change m.X.k (m.expandOwner H (m.includePos i H (f a p).val)) =
      m.X.k (m.X.owner (m.crossIndex H ((m.connectingIndex i H).symm (f a p))).val.2)
    obtain ⟨q, hq⟩ := (m.connectingIndex i H).surjective (f a p)
    rw [← hq, Equiv.symm_apply_apply, m.cross_owner]
    rfl

namespace Polygon

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (ess : m.Essential) (hi : i ∈ H) (ho : m.X.opp i ∉ H)

/-- The correspondence of letter and disk counts between the original and pivoted plans. -/
def pivotCounts (C : (P.finalPlan i H ess hi ho).Index)
    (S : (P.finalPlan i H ess hi ho).Space.{u})
    (sc : ConnectedSpace S.A.stage.carrier) (e : m.pivotE i) :
    PivotCounts m (C.model S sc e) i H := by
  refine m.pivotReindex i H (C.model S sc e) C.letter.symm C.pos ?_ ?_
  · intro p
    change (C.dir (C.dir.symm (C.letter.symm (m.pivotStart i H (C.pos p)).1,
      (m.pivotStart i H (C.pos p)).2))).1 = _
    rw [C.dir.apply_symm_apply]
    rfl
  · intro p
    change m.X.k (C.face (C.face.symm (m.expandOwner H (m.includePos i H (C.pos p))))) = _
    rw [C.face.apply_symm_apply]
    rfl

end Polygon
end WhiteheadDirect.Model
