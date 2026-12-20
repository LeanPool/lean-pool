/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Finset.Powerset
public import LeanPool.RelationalDependencies.Closure

/-!
# Boyce–Codd normal form

A schema `S` is in Boyce–Codd normal form when every set of its attributes that determines
something else in `S` determines all of `S`. `decompose` splits a schema that is not, along a
violating dependency, until every part is.

* `bcnf_of_mem_decompose`: every part is in Boyce–Codd normal form.
* `exists_mem_decompose`: every attribute is in some part.
* `lossless_decompose`: the parts lose nothing: a tuple whose restriction to each part comes from
  the table agrees on `S` with a tuple of the table.

The dependencies of a part are those derived from `F` between its attributes.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

variable {U V : Type*} [DecidableEq U]

/-- `X` violates the normal form of `S`: it determines an attribute of `S` outside `X`, but not
all of `S`. -/
def Violates (F : Set (Finset U × Finset U)) (S X : Finset U) : Prop :=
  X ⊆ S ∧ (∃ a ∈ S, a ∉ X ∧ Derives F X {a}) ∧ ¬ IsSuperkey F S X

/-- Boyce–Codd normal form: nothing violates it. -/
def BCNF (F : Set (Finset U × Finset U)) (S : Finset U) : Prop :=
  ∀ X, ¬ Violates F S X

open Classical in
/-- The attributes of `S` that `X` determines. -/
noncomputable def determined (F : Set (Finset U × Finset U)) (S X : Finset U) : Finset U :=
  S.filter fun a ↦ Derives F X {a}

theorem mem_determined {F : Set (Finset U × Finset U)} {S X : Finset U} {a : U} :
    a ∈ determined F S X ↔ a ∈ S ∧ Derives F X {a} := by
  simp [determined]

theorem derives_determined (F : Set (Finset U × Finset U)) (S X : Finset U) :
    Derives F X (determined F S X) :=
  derives_of_forall fun _ ha ↦ (mem_determined.1 ha).2

theorem Violates.determined_ssubset {F : Set (Finset U × Finset U)} {S X : Finset U}
    (h : Violates F S X) : determined F S X ⊂ S := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha ↦ (mem_determined.1 ha).1, fun heq ↦ h.2.2 ?_⟩
  have hd := derives_determined F S X
  rwa [heq] at hd

theorem Violates.rest_ssubset {F : Set (Finset U × Finset U)} {S X : Finset U}
    (h : Violates F S X) : X ∪ (S \ determined F S X) ⊂ S := by
  obtain ⟨hXS, ⟨a, haS, haX, had⟩, -⟩ := h
  refine Finset.ssubset_iff_subset_ne.2
    ⟨Finset.union_subset hXS Finset.sdiff_subset, fun heq ↦ ?_⟩
  rw [← heq] at haS
  rcases Finset.mem_union.1 haS with h | h
  · exact haX h
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
    exact h2 (mem_determined.2 ⟨h1, had⟩)

open Classical in
/-- The decomposition: split `S` along a violation into what `X` determines, and `X` with the
rest. Both parts are smaller than `S`, so it stops. -/
noncomputable def decompose (F : Set (Finset U × Finset U)) (S : Finset U) : List (Finset U) :=
  if h : ∃ X, Violates F S X then
    decompose F (determined F S h.choose) ++
      decompose F (h.choose ∪ (S \ determined F S h.choose))
  else [S]
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card h.choose_spec.determined_ssubset
  · exact Finset.card_lt_card h.choose_spec.rest_ssubset

/-- To prove something of every decomposition, prove it for a schema in normal form and for a
split. -/
theorem decompose_induction {F : Set (Finset U × Finset U)}
    {P : Finset U → List (Finset U) → Prop} (base : ∀ S, BCNF F S → P S [S])
    (split : ∀ S X D₁ D₂, Violates F S X → P (determined F S X) D₁ →
      P (X ∪ (S \ determined F S X)) D₂ → P S (D₁ ++ D₂)) (S : Finset U) :
    P S (decompose F S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [decompose]
    split_ifs with h
    · exact split S h.choose _ _ h.choose_spec (ih _ h.choose_spec.determined_ssubset)
        (ih _ h.choose_spec.rest_ssubset)
    · exact base S fun X hX ↦ h ⟨X, hX⟩

/-- Every part is in Boyce–Codd normal form. -/
theorem bcnf_of_mem_decompose (F : Set (Finset U × Finset U)) (S : Finset U) :
    ∀ A ∈ decompose F S, BCNF F A := by
  refine decompose_induction (P := fun _ D ↦ ∀ A ∈ D, BCNF F A) ?_ ?_ S
  · intro S hS A hA
    rwa [List.mem_singleton.1 hA]
  · intro S X D₁ D₂ _ h₁ h₂ A hA
    exact (List.mem_append.1 hA).elim (h₁ A) (h₂ A)

/-- Every part is made of attributes of `S`. -/
theorem subset_of_mem_decompose (F : Set (Finset U × Finset U)) (S : Finset U) :
    ∀ A ∈ decompose F S, A ⊆ S := by
  refine decompose_induction (F := F) (P := fun S D ↦ ∀ A ∈ D, A ⊆ S) ?_ ?_ S
  · intro S _ A hA
    rw [List.mem_singleton.1 hA]
  · intro S X D₁ D₂ hX h₁ h₂ A hA
    rcases List.mem_append.1 hA with hA | hA
    · exact (h₁ A hA).trans hX.determined_ssubset.subset
    · exact (h₂ A hA).trans hX.rest_ssubset.subset

/-- Every attribute of `S` is in some part. -/
theorem exists_mem_decompose (F : Set (Finset U × Finset U)) (S : Finset U) :
    ∀ a ∈ S, ∃ A ∈ decompose F S, a ∈ A := by
  refine decompose_induction (F := F) (P := fun S D ↦ ∀ a ∈ S, ∃ A ∈ D, a ∈ A) ?_ ?_ S
  · exact fun S _ a ha ↦ ⟨S, List.mem_singleton.2 rfl, ha⟩
  · intro S X D₁ D₂ _ h₁ h₂ a ha
    by_cases hd : a ∈ determined F S X
    · obtain ⟨A, hA, haA⟩ := h₁ a hd
      exact ⟨A, List.mem_append_left _ hA, haA⟩
    · obtain ⟨A, hA, haA⟩ :=
        h₂ a (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, hd⟩))
      exact ⟨A, List.mem_append_right _ hA, haA⟩

/-- The parts `D` lose nothing of the table `T` on `S`: a tuple that agrees on each part with
some tuple of `T` agrees on `S` with a single tuple of `T`. -/
def Lossless (T : Set (U → V)) (S : Finset U) (D : List (Finset U)) : Prop :=
  ∀ t : U → V, (∀ A ∈ D, ∃ u ∈ T, Agree A t u) → ∃ u ∈ T, Agree S t u

/-- One split loses nothing: if each side is recovered from its parts, so is `S`. -/
theorem Lossless.split {F : Set (Finset U × Finset U)} {T : Set (U → V)}
    (hT : ∀ p ∈ F, Sat T p.1 p.2) {S X : Finset U} (hX : X ⊆ S) {D₁ D₂ : List (Finset U)}
    (h₁ : Lossless T (determined F S X) D₁) (h₂ : Lossless T (X ∪ (S \ determined F S X)) D₂) :
    Lossless T S (D₁ ++ D₂) := by
  intro t h
  obtain ⟨u, hu, htu⟩ := h₁ t fun A hA ↦ h A (List.mem_append_left _ hA)
  obtain ⟨v, hv, htv⟩ := h₂ t fun A hA ↦ h A (List.mem_append_right _ hA)
  have hXd : X ⊆ determined F S X := fun a ha ↦
    mem_determined.2 ⟨hX ha, Derives.refl (Finset.singleton_subset_iff.2 ha)⟩
  have hvu : Agree (determined F S X) v u :=
    sat_of_derives hT (derives_determined F S X) v hv u hu fun a ha ↦
      (htv a (Finset.mem_union_left _ ha)).symm.trans (htu a (hXd ha))
  refine ⟨v, hv, fun a ha ↦ ?_⟩
  by_cases hd : a ∈ determined F S X
  · exact (htu a hd).trans (hvu a hd).symm
  · exact htv a (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, hd⟩))

omit [DecidableEq U] in
/-- An unsplit schema loses nothing. -/
theorem Lossless.refl (T : Set (U → V)) (S : Finset U) : Lossless T S [S] :=
  fun _ h ↦ h S (List.mem_singleton.2 rfl)

/-- **The decomposition is lossless** on every table that satisfies `F`. -/
theorem lossless_decompose {F : Set (Finset U × Finset U)} {T : Set (U → V)}
    (hT : ∀ p ∈ F, Sat T p.1 p.2) (S : Finset U) : Lossless T S (decompose F S) :=
  decompose_induction (F := F) (P := fun S D ↦ Lossless T S D) (fun S _ ↦ Lossless.refl T S)
    (fun _ _ _ _ hX h₁ h₂ ↦ Lossless.split hT hX.1 h₁ h₂) S

/-! ## Deciding the normal form -/

/-- On a finite list of dependencies, what `X` determines in `S` is computed by the closure. -/
theorem determined_eq (F : List (Finset U × Finset U)) (S X : Finset U) :
    determined (deps F) S X = S ∩ attrClosure F X := by
  ext a
  rw [mem_determined, Finset.mem_inter, derives_iff_subset_attrClosure,
    Finset.singleton_subset_iff]

instance (F : List (Finset U × Finset U)) (S X : Finset U) :
    Decidable (IsSuperkey (deps F) S X) :=
  inferInstanceAs (Decidable (Derives (deps F) X S))

instance (F : List (Finset U × Finset U)) (S X : Finset U) :
    Decidable (Violates (deps F) S X) :=
  inferInstanceAs (Decidable
    (X ⊆ S ∧ (∃ a ∈ S, a ∉ X ∧ Derives (deps F) X {a}) ∧ ¬ IsSuperkey (deps F) S X))

/-- The normal form is decidable, by trying every subset of `S`. -/
instance (F : List (Finset U × Finset U)) (S : Finset U) : Decidable (BCNF (deps F) S) :=
  decidable_of_iff (∀ X ∈ S.powerset, ¬ Violates (deps F) S X)
    ⟨fun h X hX ↦ h X (Finset.mem_powerset.2 hX.1) hX, fun h X _ ↦ h X⟩

end LeanPool.RelationalDependencies
