/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Relabel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PureNames
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortReading
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Parallel

/-!
# Ambient presentation after a split without mixed edges

Forgetting the distinction between the two names recovers the old
signed word occurrence by occurrence. The parallel bigon may therefore
be retained in the ambient presentation outside the marked target.
-/

@[expose] public section

open CyclicTowers.Counting
namespace WhiteheadDirect
universe u

/-- Transport the parallel-letter extension to an arbitrary numbering
of the enlarged alphabet. The extra name corresponds to none. -/
theorem Ambient.splitNames {J A B : Type} {r : J → FreeGroup A} {s : J → FreeGroup B}
    (h : Ambient.{u} r) (a : A) (e : Option A ≃ B)
    (compat : ∀ j, FreeGroup.map (fun b => (e.symm b).getD a) (s j) = r j) :
    Ambient.{u} s := by
  let c : B ≃ A ⊕ Unit := e.symm.trans (Equiv.optionEquivSumPUnit A)
  let t (j : J) := FreeGroup.map c (s j)
  have old : Sum.elim id (fun _ : Unit => a) ∘ c = fun b => (e.symm b).getD a := by
    funext b
    change Sum.elim id (fun _ : Unit => a) (Equiv.optionEquivSumPUnit A (e.symm b)) = _
    cases e.symm b <;> rfl
  have ht := h.parallel_without_bigon a t (fun j => by
    unfold t
    rw [FreeGroup.map.comp, old]
    exact compat j)
  exact ht.renumber (Equiv.refl J) c (fun _ => rfl)

namespace Model.Polygon
variable {m : Model.{u}} (P : Polygon m)

theorem Relabel.map_word (N : Relabel m) (l : List (Fin m.positions)) :
    FreeGroup.map N.forget
      (readWord (N.table P).diagram (l.map (N.table P).words.start)) =
      readWord m.X (l.map m.W.start) := by
  have letter (p : Fin m.positions) :
      FreeGroup.map N.forget (WhiteheadDirect.signed (N.table P).diagram
        ((N.table P).words.start p)) = WhiteheadDirect.signed m.X (m.W.start p) := by
    simp only [WhiteheadDirect.signed, Diagram.letter, WordMap.diagram, WordMap.words,
      Relabel.table, Relabel.pair, Equiv.apply_symm_apply]
    split <;> simp only [map_inv, FreeGroup.map.of, N.oldOcc, Diagram.letter]
  induction l with
  | nil => simp [readWord]
  | cons p l ih =>
    simp only [List.map_cons, readWord, List.prod_cons, map_mul] at ih ⊢
    rw [letter, ih]

theorem pureRelabel (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (sub : H ⊆ m.X.occ (m.X.letter i)) (early : H.Nonempty)
    (late : (m.X.occ (m.X.letter i) \ H).Nonempty) (pure : (mixedEdges m.X i H).card = 0) :
    ∃ (N : Relabel m) (e : Option (Fin m.letters) ≃ Fin N.l),
      (∀ p, N.occ p = e (m.rename i H p)) ∧
      Ambient.{u} (fun j => readWord (N.table P).diagram
        ((P.tgt.positions j).map (N.table P).words.start)) := by
  obtain ⟨name, onto, old, lift⟩ := m.pureNames i H P sub early late pure
  let l := Fintype.card (Option (Fin m.letters))
  let e : Option (Fin m.letters) ≃ Fin l := Fintype.equivFin _
  let N : Relabel m := {
    l := l
    d := Fintype.card (Fin l × Bool)
    dir := (Fintype.equivFin _).symm
    name := e ∘ name
    occ := e ∘ m.rename i H
    forget := fun b => (e.symm b).getD (m.X.letter i)
    onto := e.surjective.comp onto
    old := fun a => by rw [Function.comp_apply, e.symm_apply_apply]; exact old a
    lift := fun p t ht => congrArg e (lift p t ht) }
  exact ⟨N, e, fun _ => rfl, P.tgt.ambient.splitNames (m.X.letter i) e
    (fun j => N.map_word P (P.tgt.positions j))⟩

end Model.Polygon
end WhiteheadDirect
