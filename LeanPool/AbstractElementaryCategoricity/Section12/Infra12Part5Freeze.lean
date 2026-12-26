/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:267-273
- step: the frozen record: a set-sized copy (on a fixed set of size ζ) of an ordered set X ⊇
  supports with its old positions, their colours and both candidate lists.
- excerpt: aec.tex 4740 "Also freeze the following record: which positions of F are old, the tile
  label and rational coordinate of each old position in an exceptional fiber, the exceptional-fiber
  grouping, the labels and supporting lists of both candidates and c, and all order comparisons and
  equalities among these positions. ... Up to renaming the other positions on a set of size at most
  ζ, these records form a set."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; generic in the base
  order; the tile labels are recorded as colours.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_freeze {lab : Type u} {arity : lab → ℕ} {I L α : Type u} [LinearOrder I]
    [LinearOrder L] {ζ : Cardinal.{u}} {m : ℕ} (_hζ : aleph0 ≤ ζ) (hα : #α ≤ ζ) (e : I ↪o L)
    (κ : I → Fin m) (z z' : α → SupportTerm lab arity L) (X : Set L)
    (hX : tupleSupport z ∪ tupleSupport z' ⊆ X) (hXc : #X ≤ ζ) :
    ∃ (F : CFrozen lab arity ζ m) (ιT : ↥F.F.T ↪o L) (ε : α ≃ ↥F.F.A),
      Set.range ιT = X ∧ (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) ∧
      (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) ∧
      (∀ a, SupportTerm.along ιT (F.F.z (ε a)) = z a) ∧
      ∀ a, SupportTerm.along ιT (F.F.z' (ε a)) = z' a := by
  classical
  obtain ⟨j₀⟩ : Nonempty (↥X ↪ ζ.out) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    exact hXc
  obtain ⟨a₀⟩ : Nonempty (α ↪ ζ.out) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    exact hα
  let k : ↥X ≃ ↥(Set.range j₀) := Equiv.ofInjective j₀ j₀.injective
  let ιfun : ↥(Set.range j₀) → L := fun t => (k.symm t).val
  have ιinj : Function.Injective ιfun := fun a b h => k.symm.injective (Subtype.ext h)
  let ordT : LinearOrder ↥(Set.range j₀) := LinearOrder.lift' ιfun ιinj
  let ιT : ↥(Set.range j₀) ↪o L := ⟨⟨ιfun, ιinj⟩, Iff.rfl⟩
  have hrange : Set.range ιT = X := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (k.symm t).property
    · intro hx
      refine ⟨k ⟨x, hx⟩, ?_⟩
      change (k.symm (k ⟨x, hx⟩)).val = x
      rw [Equiv.symm_apply_apply]
  let ε : α ≃ ↥(Set.range a₀) := Equiv.ofInjective a₀ a₀.injective
  have hz : ∀ a, termSupport (z a) ⊆ Set.range ιT := fun a x hx => by
    rw [hrange]
    exact hX (Or.inl (termSupport_subset_tupleSupport z a hx))
  have hz' : ∀ a, termSupport (z' a) ⊆ Set.range ιT := fun a x hx => by
    rw [hrange]
    exact hX (Or.inr (termSupport_subset_tupleSupport z' a hx))
  let F0 : FrozenData lab arity ζ :=
    { A := Set.range a₀
      T := Set.range j₀
      ord := ordT
      base := {t | ιT t ∈ Set.range e}
      z := fun a => (z (ε.symm a)).pullback ιT (hz _)
      z' := fun a => (z' (ε.symm a)).pullback ιT (hz' _) }
  let col : ↥F0.base → Fin m := fun t => κ (Classical.choose t.property)
  refine ⟨⟨F0, col⟩, ιT, ε, hrange, fun t => Iff.rfl, ?_, fun a => ?_, fun a => ?_⟩
  · intro i t ht h
    have h0 : e (Classical.choose ht) = ιT t := Classical.choose_spec ht
    exact congrArg κ (e.injective (h.trans h0.symm))
  · change SupportTerm.along ιT ((z (ε.symm (ε a))).pullback ιT (hz _)) = z a
    rw [SupportTerm.along_pullback, Equiv.symm_apply_apply]
  · change SupportTerm.along ιT ((z' (ε.symm (ε a))).pullback ιT (hz' _)) = z' a
    rw [SupportTerm.along_pullback, Equiv.symm_apply_apply]

end
end AEC
