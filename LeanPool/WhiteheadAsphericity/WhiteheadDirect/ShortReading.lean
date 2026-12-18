/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortPolygon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pivot

/-!
# Simultaneous renumbering of generators and relators

Reordering the relators does not change their range. The corresponding
permutation of the ambient columns preserves linear independence. A
renaming of generators is then a change of free basis.
-/

@[expose] public section

open CyclicTowers.Presentation
namespace WhiteheadDirect.Ambient
universe u

theorem renumber {J A J' A' : Type} {r : J → FreeGroup A} {s : J' → FreeGroup A'}
    (h : Ambient.{u} r) (e : J' ≃ J) (a : A' ≃ A)
    (compat : ∀ i, FreeGroup.map a (s i) = r (e i)) : Ambient.{u} s := by
  have he : Ambient.{u} (r ∘ e) := by
    obtain ⟨I, U, w, hi, hg⟩ := h
    let E := Equiv.sumCongr e (Equiv.refl I)
    have re : combined (r ∘ e) w = combined r w ∘ E := by
      funext i
      cases i <;> rfl
    refine ⟨I, U, w, ?_, ?_⟩
    · rw [re]
      change LinearIndependent ℤ (fun i => (chain ℤ (combined r w i)).toAdd) at hi
      exact hi.comp E E.injective
    · unfold Old
      rw [re, E.surjective.range_comp]
      exact hg
  let g : FreeGroup A' ≃* FreeGroup A :=
    MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
      (by ext x; simp) (by ext x; simp)
  apply he.change_basis_conj g.symm
  intro i
  have eq : g.symm ((r ∘ e) i) = s i := g.symm_apply_eq.mpr (compat i).symm
  rw [eq]

end WhiteheadDirect.Ambient

namespace WhiteheadDirect

/-- A subpresentation may use arbitrary numberings of its chosen
letters and relators. Unused letters among the chosen ones are allowed. -/
theorem Ambient.on_indices {J A J' A' : Type} {r : J → FreeGroup A} {s : J' → FreeGroup A'}
    (h : Ambient.{u} r) (F : Finset J) (L : Finset A) (face : J' ≃ ↥F) (letter : A' ≃ ↥L)
    (compat : ∀ j, FreeGroup.map (fun a => (letter a).val) (s j) = r (face j).val) :
    Ambient.{u} s := by
  let t (j : F) := FreeGroup.map letter (s (face.symm j))
  have hr (j : J') : FreeGroup.map letter (s j) = t (face j) := by
    simp only [t, Equiv.symm_apply_apply]
  have hm : (FreeGroup.map (Subtype.val : L → A)).comp (FreeGroup.map letter) =
      FreeGroup.map (fun a => (letter a).val) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.map.of, FreeGroup.map.of]
  have hs : ∀ j : F, FreeGroup.map (Subtype.val : L → A) (t j) = r j.val := by
    intro j
    obtain ⟨i, rfl⟩ := face.surjective j
    rw [← hr, ← MonoidHom.comp_apply, hm]
    exact compat i
  exact (h.restrict F L t hs).renumber face letter hr

end WhiteheadDirect

/-!
Check that incidence-level agreement, even before constructing a new
target marking, identifies the signed words with the algebraic deletion.
-/
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened.Numbering
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} {S : P.Shortened F L h} (N : S.Numbering)

/-- Only the compatibility of the lifted ends and the retained lists
is used. No target presentation or new ambient hypothesis is assumed. -/
structure Reading (w : Fin N.faces → List (Fin N.positions)) : Prop where
  labels : ∀ a : N.model.End, m.X.label (N.oldEnd a) = N.oldDir (N.X.label a)
  lifted : ∀ p t, t < N.X.k (N.X.owner p) →
    N.oldEnd (N.disks.endAt p t) = m.disks.endAt (N.position p).val t
  words : ∀ j, (w j).map (fun p => (N.position p).val) =
    (P.tgt.positions (N.face j).val).filter (keepPos m L)

namespace Reading
variable {N} {w : Fin N.faces → List (Fin N.positions)} (R : N.Reading w)
include R

theorem direction (p : Fin N.positions) :
    N.oldDir (N.W.start p) = m.W.start (N.position p).val := by
  have hp : 0 < N.X.k (N.X.owner p) := N.model.pos _
  have eq := R.labels (N.disks.endAt p 0)
  rw [R.lifted p 0 hp, N.disks.labels p 0 hp, m.disks.labels _ 0 (m.pos _)] at eq
  exact eq.symm

theorem letter_eq (p : Fin N.positions) :
    FreeGroup.map (Subtype.val : {a : Fin m.letters // a ∉ L} → Fin m.letters)
      (FreeGroup.map N.letter (WhiteheadDirect.signed N.X (N.W.start p))) =
        WhiteheadDirect.signed m.X (m.W.start (N.position p).val) := by
  rw [← R.direction p]
  simp only [WhiteheadDirect.signed, oldDir, CyclicTowers.Counting.Diagram.letter,
    Equiv.apply_symm_apply]
  split <;> simp

theorem signed_list (l : List (Fin N.positions)) :
    FreeGroup.map (Subtype.val : {a : Fin m.letters // a ∉ L} → Fin m.letters)
      (FreeGroup.map N.letter (readWord N.X (l.map N.W.start))) =
      readWord m.X ((l.map (fun p => (N.position p).val)).map m.W.start) := by
  induction l with
  | nil => simp [readWord]
  | cons p l ih =>
    simp only [List.map_cons, readWord, List.prod_cons, map_mul] at ih ⊢
    rw [R.letter_eq, ih]

theorem compatible (j : Fin N.faces) :
    FreeGroup.map N.letter (readWord N.X ((w j).map N.W.start)) =
      Deletion.deleted (readWord m.X ∘ P.tgt.presented.words) F L (N.face j) := by
  have eq := R.signed_list (w j)
  rw [R.words, ← P.filtered L (N.face j).val, ← Deletion.deleted_read m.X L
    P.tgt.presented.words F (N.face j)] at eq
  exact Function.LeftInverse.injective (f := FreeGroup.map Subtype.val)
    (g := Deletion.keep L) (Deletion.keep_survivors L) eq

/-- The target presentation on numbered letters inherits the ambient
hypothesis from the old presentation and the coefficient theorem. -/
theorem ambient (coef : Coefficients) (ne : F.Nonempty) (eq : F.card = L.card) :
    Ambient.{u} (fun j => readWord N.X ((w j).map N.W.start)) :=
  (P.tgt.presented.deletion coef F L ne h eq).2.renumber N.face N.letter R.compatible

end Reading

theorem Alignment.reading (A : N.Alignment) : N.Reading A.tgt.positions :=
  ⟨A.labels, A.lifted, A.words⟩

end WhiteheadDirect.Model.Polygon.Shortened.Numbering
end
