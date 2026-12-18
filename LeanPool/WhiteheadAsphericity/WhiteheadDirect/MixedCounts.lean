/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanIndex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SplitCounts

/-!
# Counting the split words after finite numbering

A position on the new face contributes once to each split letter
and has multiplicity the number of mixed edges. All other positions
keep their original multiplicity. The comparison is made on positions
before restricting their multiplicities to any given level.
-/

@[expose] public section

open Finset
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs)
    (H : Finset (Fin m.positions)) (positive : 0 < (mixedEdges m.X i H).card)
    (C : (P.mixedPlan i H positive).Index) (S : (P.mixedPlan i H positive).Space.{u})
    (sc : ConnectedSpace S.A.stage.carrier) (e : m.mixedE i H)

/-- Decompose the subtype of a sum into its left and right subtypes. -/
def partition {A B : Type} (p : A ⊕ B → Prop) :
    {x // p x} ≃ ({x // p (.inl x)} ⊕ {y // p (.inr y)}) where
  toFun
    | ⟨.inl x, h⟩ => .inl ⟨x, h⟩
    | ⟨.inr y, h⟩ => .inr ⟨y, h⟩
  invFun
    | .inl ⟨x, h⟩ => ⟨.inl x, h⟩
    | .inr ⟨y, h⟩ => ⟨.inr y, h⟩
  left_inv := by rintro ⟨x|y, h⟩ <;> rfl
  right_inv := by rintro (x|y) <;> rfl

/-- Reindex the occurrences so that the additional mixed edge contributes the stated count. -/
def mixedOccurrences (a : Option (Fin m.letters)) (T : Finset (Fin m.positions)) (q : ℕ)
    (old : ∀ p, m.rename i H p = a ↔ p ∈ T)
    (extra : Fintype.card {b : Bool // (m.mixedStart i H (.inr b)).1 = a} =
      if 0 < q then 1 else 0)
    (copies : ∀ b : Bool, (m.mixedStart i H (.inr b)).1 = a →
      (mixedEdges m.X i H).card = q) :
    OccurrenceReindex m (C.model S sc e) (C.letter.symm a) T q := by
  let n := C.model S sc e
  let hit := fun p => (m.mixedStart i H p).1 = a
  have mem (p : Fin C.r) : p ∈ n.X.occ (C.letter.symm a) ↔ hit (C.pos p) := by
    refine (n.W.occurs _ p).trans ?_
    change (C.dir (C.dir.symm (C.letter.symm (m.mixedStart i H (C.pos p)).1,
      (m.mixedStart i H (C.pos p)).2))).1 = C.letter.symm a ↔ _
    rw [C.dir.apply_symm_apply, C.letter.symm.apply_eq_iff_eq]
  let f : ↥(n.X.occ (C.letter.symm a)) ≃ {x // hit x} :=
    Equiv.subtypeEquiv C.pos mem
  let g : {p // hit (.inl p)} ≃ ↥T := Equiv.subtypeEquivRight old
  let h : {b // hit (.inr b)} ≃ Fin (if 0 < q then 1 else 0) :=
    Fintype.equivFinOfCardEq extra
  let k := (partition hit).trans (Equiv.sumCongr g h)
  refine ⟨f.trans k, ?_⟩
  intro p
  change m.mixedK i H (C.face (C.face.symm (m.mixedOwner (C.pos p.val)))) =
    Sum.elim (fun x : T => m.X.k (m.X.owner x.val)) (fun _ => q) (k (f p))
  rw [C.face.apply_symm_apply]
  change m.mixedK i H (m.mixedOwner (f p).val) = _
  rcases f p with ⟨x|b, hb⟩
  · rfl
  · exact copies b hb

/-- The correspondence between the counts of the original diagram and those of the split diagram. -/
def mixedCounts : SplitReindex m (C.model S sc e) i H := by
  refine ⟨C.letter.symm, ?_, ?_, ?_⟩
  · intro a ha
    apply P.mixedOccurrences i H positive C S sc e
    · intro p
      simp only [rename, mem_sdiff, m.W.occurs]
      split
      · rename_i h
        simp [h.1, Ne.symm ha]
      · simp
    · rw [Fintype.card_subtype, card_filter, Fintype.sum_bool]
      simp [mixedStart, Ne.symm ha]
    · intro b
      cases b <;> simp [mixedStart, Ne.symm ha]
  · apply P.mixedOccurrences i H positive C S sc e
    · intro p
      simp only [rename, mem_inter, mem_sdiff, m.W.occurs]
      split <;> simp only [Option.some.injEq, reduceCtorEq] <;> tauto
    · rw [Fintype.card_subtype, card_filter, Fintype.sum_bool]
      simp [mixedStart, positive]
    · exact fun _ _ => rfl
  · apply P.mixedOccurrences i H positive C S sc e
    · intro p
      unfold rename
      split <;> simp_all
    · rw [Fintype.card_subtype, card_filter, Fintype.sum_bool]
      simp [mixedStart, positive]
    · exact fun _ _ => rfl

end WhiteheadDirect.Model.Polygon
