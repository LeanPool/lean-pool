/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.OrthogonalitySpaces.ClosedSets

/-!
# Representation of complete ortholattices by orthogonality spaces

Every complete ortholattice `α` is the lattice of closed sets of an orthogonality space: on the
set `α` itself, with `x ⊥ y ↔ x ≤ orth y` (`canonical`), the map `x ↦ {x}^⊥⊥ = Iic x` is an
isomorphism of complete ortholattices, with inverse `A ↦ sSup A` (`orderIsoClosedSet`,
`orderIsoClosedSet_orth`, `exists_orderIso_closedSet`).

More precisely, for an orthogonality space `E`, a complete ortholattice `α` and a map
`f : E → α`, there is an isomorphism `Φ` of complete ortholattices from the closed sets of `E`
onto `α` with `Φ {x}^⊥⊥ = f x` exactly when

* `f` reflects orthogonality exactly, `x ⊥ y ↔ f x ≤ orth (f y)` (`IsOrthEmbedding`), and
* the image of `f` is join-dense: every element of `α` is the supremum of the `f x` below it
  (`IsJoinDense`).

Then `Φ A = ⨆_{x ∈ A} f x` (`exists_orderIso_iff`, `orderIso_apply_eq_iSup`). This is the
analogue for ortholattices of the characterisation of the Dedekind–MacNeille completion as
the completion in which the original order is join- and meet-dense. Under the first condition,
join-density is equivalent to: every `{x | f x ≤ s}` is closed and `s ↦ {x | f x ≤ s}` is
injective (`isJoinDense_iff`).

## Main results

* `orderIsoClosedSet`, `orderIsoClosedSet_orth`: the representation theorem.
* `exists_orderIso_iff`: the characterisation of the closed-set lattice of an orthogonality
  space.

## References

* J. C. Dacey, *Orthomodular spaces*, PhD thesis, University of Massachusetts (1968).
* B. A. Davey, H. A. Priestley, *Introduction to lattices and order*, 2nd ed., Cambridge
  University Press (2002), chapter 7 (join-density and the Dedekind–MacNeille completion).
-/

@[expose] public section

namespace LeanPool.OrthogonalitySpaces

open CompleteOrtholattice OrthogonalitySpace

universe u

section Canonical

variable (α : Type u) [CompleteLattice α] [CompleteOrtholattice α]

/-- The canonical orthogonality space of a complete ortholattice: `x ⊥ y ↔ x ≤ orth y`. -/
def canonical : OrthogonalitySpace α where
  Orth x y := x ≤ orth y
  symm h := le_orth_comm.1 h
  orth_of_orth_self {x y} h := by
    rw [eq_bot_of_le_orth_self h]
    exact bot_le

variable {α}

lemma perp_canonical (A : Set α) : (canonical α).perp A = Set.Iic (orth (sSup A)) := by
  ext x
  simp only [mem_perp, canonical, Set.mem_Iic]
  rw [le_orth_comm, sSup_le_iff]
  exact forall₂_congr fun _ _ => le_orth_comm

lemma closure_canonical (A : Set α) : (canonical α).closure A = Set.Iic (sSup A) := by
  rw [OrthogonalitySpace.closure, perp_canonical, perp_canonical, isLUB_Iic.sSup_eq, orth_orth]

lemma principal_canonical (x : α) : ((canonical α).principal x).val = Set.Iic x := by
  rw [ClosedSet.principal_val, closure_canonical, sSup_singleton]

/-- **Representation theorem.** A complete ortholattice is isomorphic to the lattice of closed
sets of its canonical orthogonality space, by `x ↦ {x}^⊥⊥ = Iic x`, with inverse
`A ↦ sSup A`. -/
def orderIsoClosedSet : α ≃o (canonical α).ClosedSet where
  toFun x := (canonical α).principal x
  invFun A := sSup A.val
  left_inv x := by
    simp only [principal_canonical, isLUB_Iic.sSup_eq]
  right_inv A := Subtype.ext <| by
    rw [principal_canonical, ← closure_canonical, ClosedSet.closure_val]
  map_rel_iff' {x y} := by
    rw [Equiv.coe_fn_mk, ClosedSet.le_iff_subset, principal_canonical, principal_canonical]
    exact Set.Iic_subset_Iic

lemma orderIsoClosedSet_apply (x : α) : orderIsoClosedSet x = (canonical α).principal x := rfl

lemma orderIsoClosedSet_symm_apply (A : (canonical α).ClosedSet) :
    orderIsoClosedSet.symm A = sSup A.val := rfl

/-- The representation isomorphism commutes with the orthocomplements. -/
theorem orderIsoClosedSet_orth (x : α) : orderIsoClosedSet (orth x) = orth (orderIsoClosedSet x) :=
  Subtype.ext <| by
    change ((canonical α).principal (orth x)).val =
      (canonical α).perp ((canonical α).principal x).val
    rw [principal_canonical, principal_canonical, perp_canonical, isLUB_Iic.sSup_eq]

variable (α) in
/-- **Representation theorem.** Every complete ortholattice is isomorphic, as a complete
ortholattice, to the lattice of closed sets of an orthogonality space. -/
theorem exists_orderIso_closedSet :
    ∃ (E : Type u) (S : OrthogonalitySpace E) (Φ : α ≃o S.ClosedSet),
      ∀ x, Φ (orth x) = orth (Φ x) :=
  ⟨α, canonical α, orderIsoClosedSet, orderIsoClosedSet_orth⟩

end Canonical

section Characterisation

variable {E α : Type*} [CompleteLattice α] [CompleteOrtholattice α] {S : OrthogonalitySpace E}
  {f : E → α}

/-- `f` reflects orthogonality exactly: `x ⊥ y ↔ f x ≤ orth (f y)`. -/
def IsOrthEmbedding (S : OrthogonalitySpace E) (f : E → α) : Prop :=
  ∀ x y, S.Orth x y ↔ f x ≤ orth (f y)

/-- The image of `f` is join-dense: every `s` is the supremum of the `f x ≤ s`. -/
def IsJoinDense (f : E → α) : Prop := ∀ s : α, s = ⨆ (x) (_ : f x ≤ s), f x

/-- The elements of `E` sent below `s`. -/
def lowerPreimage (f : E → α) (s : α) : Set E := {x | f x ≤ s}

lemma lowerPreimage_eq_perp (ha : IsOrthEmbedding S f) (hb : IsJoinDense f) (s : α) :
    lowerPreimage f s = S.perp (lowerPreimage f (orth s)) := by
  ext x
  simp only [lowerPreimage, mem_perp, Set.mem_ofPred_eq]
  refine ⟨fun h y hy => (ha x y).2 (le_orth_comm.1 (hy.trans (orth_le_orth h))), fun h => ?_⟩
  rw [← orth_le_orth_iff, hb (orth s)]
  exact iSup₂_le fun y hy => le_orth_comm.1 ((ha x y).1 (h y hy))

lemma mem_of_le_iSup (ha : IsOrthEmbedding S f) (A : S.ClosedSet) {x : E}
    (hx : f x ≤ ⨆ z ∈ A.val, f z) : x ∈ A.val := by
  rw [← ClosedSet.closure_val A]
  intro y hy
  exact (ha x y).2 (hx.trans (iSup₂_le fun z hz => (ha z y).1 (S.symm (hy z hz))))

/-- The isomorphism `A ↦ ⨆_{x ∈ A} f x` from the closed sets of `E` onto `α`, under the two
conditions of `exists_orderIso_iff`; its inverse is `s ↦ {x | f x ≤ s}`. -/
def orderIsoOfDense (ha : IsOrthEmbedding S f) (hb : IsJoinDense f) : S.ClosedSet ≃o α where
  toFun A := ⨆ x ∈ A.val, f x
  invFun s := ⟨lowerPreimage f s, by
    change S.closure _ = _
    rw [lowerPreimage_eq_perp ha hb s]
    exact closure_perp _⟩
  left_inv A := Subtype.ext <| Set.Subset.antisymm (fun _ hx => mem_of_le_iSup ha A hx)
    fun x hx => le_iSup₂ (f := fun x (_ : x ∈ A.val) => f x) x hx
  right_inv s := (hb s).symm
  map_rel_iff' {A B} := by
    refine ⟨fun h x hx => mem_of_le_iSup ha B ((le_iSup₂ (f := fun x (_ : x ∈ A.val) => f x)
      x hx).trans h), fun h => biSup_mono fun x hx => h hx⟩

lemma orderIsoOfDense_symm_val (ha : IsOrthEmbedding S f) (hb : IsJoinDense f) (s : α) :
    ((orderIsoOfDense ha hb).symm s).val = lowerPreimage f s := rfl

lemma isOrthEmbedding_of_orderIso (Φ : S.ClosedSet ≃o α) (hcpl : ∀ A, Φ (orth A) = orth (Φ A))
    (hσ : ∀ x, Φ (S.principal x) = f x) : IsOrthEmbedding S f := fun x y => by
  rw [← hσ x, ← hσ y, ← hcpl, Φ.le_iff_le, principal_le_orth_principal]

omit [CompleteOrtholattice α] in
lemma isJoinDense_of_orderIso (Φ : S.ClosedSet ≃o α) (hσ : ∀ x, Φ (S.principal x) = f x) :
    IsJoinDense f := fun s => by
  have key : ∀ x, f x ≤ s ↔ x ∈ (Φ.symm s).val := fun x => by
    rw [← hσ x, ← OrderIso.le_symm_apply, ClosedSet.principal_le_iff]
  conv_lhs => rw [← Φ.apply_symm_apply s, ClosedSet.iSup_principal (Φ.symm s)]
  simp only [OrderIso.map_iSup, hσ]
  exact iSup_congr fun x => iSup_congr_Prop (key x).symm fun _ => rfl

/-- **Characterisation of the closed-set lattice.** For an orthogonality space `E`, a complete
ortholattice `α` and `f : E → α`, there is an isomorphism of complete ortholattices `Φ` from
the closed sets of `E` onto `α` with `Φ {x}^⊥⊥ = f x` if and only if `f` reflects
orthogonality exactly and its image is join-dense. -/
theorem exists_orderIso_iff :
    (∃ Φ : S.ClosedSet ≃o α, (∀ A, Φ (orth A) = orth (Φ A)) ∧ ∀ x, Φ (S.principal x) = f x) ↔
      IsOrthEmbedding S f ∧ IsJoinDense f := by
  constructor
  · rintro ⟨Φ, hcpl, hσ⟩
    exact ⟨isOrthEmbedding_of_orderIso Φ hcpl hσ, isJoinDense_of_orderIso Φ hσ⟩
  · rintro ⟨ha, hb⟩
    refine ⟨orderIsoOfDense ha hb, fun A => ?_, fun x => ?_⟩
    · symm
      rw [← OrderIso.symm_apply_eq]
      apply Subtype.ext
      rw [orderIsoOfDense_symm_val, lowerPreimage_eq_perp ha hb, orth_orth,
        ← orderIsoOfDense_symm_val ha hb, OrderIso.symm_apply_apply]
      rfl
    · refine le_antisymm (iSup₂_le fun y hy => ?_) (le_iSup₂ (f := fun y (_ : y ∈ _) => f y) x
        (ClosedSet.mem_principal x))
      have : S.principal x ≤ (orderIsoOfDense ha hb).symm (f x) :=
        ClosedSet.principal_le_iff.2 (show f x ≤ f x from le_rfl)
      exact this hy

omit [CompleteOrtholattice α] in
/-- An order isomorphism from the closed sets of `E` with `Φ {x}^⊥⊥ = f x` is
`A ↦ ⨆_{x ∈ A} f x`. -/
theorem orderIso_apply_eq_iSup (Φ : S.ClosedSet ≃o α) (hσ : ∀ x, Φ (S.principal x) = f x)
    (A : S.ClosedSet) : Φ A = ⨆ x ∈ A.val, f x := by
  conv_lhs => rw [ClosedSet.iSup_principal A]
  simp only [OrderIso.map_iSup, hσ]

/-- If `f` reflects orthogonality exactly, its image is join-dense if and only if every
`{x | f x ≤ s}` is closed and `s ↦ {x | f x ≤ s}` is injective. -/
theorem isJoinDense_iff (ha : IsOrthEmbedding S f) :
    IsJoinDense f ↔
      (∀ s, S.closure (lowerPreimage f s) = lowerPreimage f s) ∧
        Function.Injective (lowerPreimage f) := by
  refine ⟨fun hb => ⟨fun s => ?_, fun s t h => ?_⟩, fun ⟨_, hinj⟩ s => ?_⟩
  · rw [lowerPreimage_eq_perp ha hb s]
    exact closure_perp _
  · have hb' : ∀ s, s = ⨆ x ∈ lowerPreimage f s, f x := hb
    rw [hb' s, hb' t, h]
  · exact hinj (Set.ext fun x => ⟨fun hx => le_iSup₂ (f := fun x (_ : f x ≤ s) => f x) x hx,
      fun hx => le_trans hx (iSup₂_le fun _ h => h)⟩)

/-- The closed sets `{x}^⊥⊥` reflect orthogonality. -/
theorem isOrthEmbedding_principal : IsOrthEmbedding S S.principal := fun _ _ =>
  principal_le_orth_principal.symm

/-- The closed sets `{x}^⊥⊥` are join-dense among closed sets. -/
theorem isJoinDense_principal : IsJoinDense S.principal := fun A => by
  conv_lhs => rw [ClosedSet.iSup_principal A]
  exact iSup_congr fun x => iSup_congr_Prop ClosedSet.principal_le_iff.symm fun _ => rfl

end Characterisation

end LeanPool.OrthogonalitySpaces
