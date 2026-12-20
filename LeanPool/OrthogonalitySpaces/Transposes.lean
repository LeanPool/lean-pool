/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Tactic.TFAE
public import LeanPool.OrthogonalitySpaces.ClosedSets

/-!
# Transposes of correspondences between orthogonality spaces

Two parts `A`, `B` of an orthogonality space are orthogonal (`OrthSets A B`) when every element
of `A` is orthogonal to every element of `B`. A correspondence `f : E → Set E'` extends to parts
by `relImage f A = ⋃_{x ∈ A} f x`. Two correspondences `f : E → Set E'` and
`g : E' → Set E` are *transposes* of each other when `{x} ⊥ g x' ↔ f x ⊥ {x'}` for all
`x, x'` (`Transposes`), the analogue of an adjoint operator.

* `transposes_tfae`: being transposes is equivalent to `A ⊥ relImage g A' ↔ relImage f A ⊥ A'`
  for all parts and to the same relation for closed sets together with the compatibility of
  `A ↦ (relImage f A)^⊥⊥` and `A' ↦ (relImage g A')^⊥⊥` with closures.
* `Transposes.closure_eq`: a transpose is unique up to closure.
* `closedMap f`, `A ↦ (relImage f A)^⊥⊥`, is the induced map on closed sets and is the supremum
  of the closed sets `(f x)^⊥⊥`, `x ∈ A` (`closedMap_eq_iSup`).
* `exists_transposes_tfae`: `f` has a transpose if and only if
  `(relImage f (A^⊥⊥))^⊥⊥ = (relImage f A)^⊥⊥` for every part `A`, if and only if
  `{x | f x ⊆ S'}` is closed for every closed `S'`, if and only
  if `{x | f x ⊥ {x'}}` is closed for every `x'`, if and only if `closedMap f` preserves
  arbitrary suprema and sends `{x}^⊥⊥` to `(f x)^⊥⊥`.
-/

@[expose] public section

namespace LeanPool.OrthogonalitySpaces

namespace OrthogonalitySpace

variable {E E' : Type*} {S : OrthogonalitySpace E} {S' : OrthogonalitySpace E'}

variable (S) in
/-- Two parts are orthogonal when every element of the first is orthogonal to every element
of the second. -/
def OrthSets (A B : Set E) : Prop := ∀ x ∈ A, ∀ y ∈ B, S.Orth x y

lemma orthSets_comm {A B : Set E} : S.OrthSets A B ↔ S.OrthSets B A :=
  ⟨fun h x hx y hy => S.symm (h y hy x hx), fun h x hx y hy => S.symm (h y hy x hx)⟩

lemma orthSets_iff_subset_perp {A B : Set E} : S.OrthSets A B ↔ B ⊆ S.perp A :=
  ⟨fun h y hy x hx => S.symm (h x hx y hy), fun h x hx _ hy => S.symm (h hy x hx)⟩

lemma mem_perp_iff_orthSets {B : Set E} {y : E} : y ∈ S.perp B ↔ S.OrthSets B {y} := by
  rw [orthSets_iff_subset_perp, Set.singleton_subset_iff]

lemma orthSets_closure_left {A B : Set E} : S.OrthSets (S.closure A) B ↔ S.OrthSets A B := by
  rw [orthSets_iff_subset_perp, orthSets_iff_subset_perp, perp_closure]

lemma orthSets_closure_right {A B : Set E} : S.OrthSets A (S.closure B) ↔ S.OrthSets A B := by
  rw [orthSets_comm, orthSets_closure_left, orthSets_comm]

lemma orthSets_singleton_left {x : E} {B : Set E} :
    S.OrthSets {x} B ↔ ∀ y ∈ B, S.Orth x y := by
  simp [OrthSets]

lemma orthSets_singleton_right {x : E} {B : Set E} :
    S.OrthSets B {x} ↔ ∀ y ∈ B, S.Orth y x := by
  simp [OrthSets]

/-- The union of the values of a correspondence over a part of its domain. -/
def relImage (f : E → Set E') (A : Set E) : Set E' := ⋃ x ∈ A, f x

lemma relImage_singleton (f : E → Set E') (x : E) : relImage f {x} = f x := by
  simp [relImage]

lemma relImage_mono (f : E → Set E') {A B : Set E} (h : A ⊆ B) : relImage f A ⊆ relImage f B :=
  Set.biUnion_subset_biUnion_left h

lemma subset_relImage (f : E → Set E') {A : Set E} {x : E} (hx : x ∈ A) :
    f x ⊆ relImage f A :=
  Set.subset_biUnion_of_mem (u := f) hx

lemma orthSets_relImage_left {f : E → Set E'} {A : Set E} {B : Set E'} :
    S'.OrthSets (relImage f A) B ↔ ∀ x ∈ A, S'.OrthSets (f x) B := by
  simp only [OrthSets, relImage, Set.mem_iUnion]
  exact ⟨fun h x hx y hy => h y ⟨x, hx, hy⟩, fun h y ⟨x, hx, hy⟩ => h x hx y hy⟩

lemma orthSets_relImage_right {g : E' → Set E} {A : Set E} {A' : Set E'} :
    S.OrthSets A (relImage g A') ↔ ∀ x' ∈ A', S.OrthSets A (g x') := by
  rw [orthSets_comm, orthSets_relImage_left]
  exact forall₂_congr fun _ _ => orthSets_comm

variable (S S') in
/-- `f : E → Set E'` and `g : E' → Set E` are *transposes* of each other:
`{x} ⊥ g x' ↔ f x ⊥ {x'}`. -/
def Transposes (f : E → Set E') (g : E' → Set E) : Prop :=
  ∀ x x', S.OrthSets {x} (g x') ↔ S'.OrthSets (f x) {x'}

lemma perp_relImage_closure {f : E → Set E'} {g : E' → Set E}
    (h : ∀ A A', S'.OrthSets (relImage f A) A' ↔ S.OrthSets A (relImage g A')) (A : Set E) :
    S'.perp (relImage f (S.closure A)) = S'.perp (relImage f A) := by
  ext y
  rw [mem_perp_iff_orthSets, mem_perp_iff_orthSets, h, h, orthSets_closure_left]

lemma closure_relImage_closure {f : E → Set E'} {g : E' → Set E}
    (h : ∀ A A', S'.OrthSets (relImage f A) A' ↔ S.OrthSets A (relImage g A')) (A : Set E) :
    S'.closure (relImage f (S.closure A)) = S'.closure (relImage f A) :=
  congrArg S'.perp (perp_relImage_closure h A)

lemma orthSets_relImage_of_transposes {f : E → Set E'} {g : E' → Set E}
    (h : Transposes S S' f g) (A : Set E) (A' : Set E') :
    S.OrthSets A (relImage g A') ↔ S'.OrthSets (relImage f A) A' := by
  rw [orthSets_relImage_right, orthSets_relImage_left]
  constructor
  · intro H x hx y hy x' hx'
    exact orthSets_singleton_right.1 ((h x x').1 (orthSets_singleton_left.2 fun z hz =>
      H x' hx' x hx z hz)) y hy
  · intro H x' hx' x hx z hz
    exact orthSets_singleton_left.1 ((h x x').2 (orthSets_singleton_right.2 fun y hy =>
      H x hx y hy x' hx')) z hz

/-- **Transposes.** For `f : E → Set E'` and `g : E' → Set E`, the following are equivalent:
`{x} ⊥ g x' ↔ f x ⊥ {x'}` for all points, `A ⊥ relImage g A' ↔ relImage f A ⊥ A'` for all
parts, and `A ⊥ (relImage g A')^⊥⊥ ↔ (relImage f A)^⊥⊥ ⊥ A'` for closed `A` and `A'` together
with `(relImage f (A^⊥⊥))^⊥⊥ = (relImage f A)^⊥⊥` and
`(relImage g (A'^⊥⊥))^⊥⊥ = (relImage g A')^⊥⊥` for all parts. -/
theorem transposes_tfae (f : E → Set E') (g : E' → Set E) :
    List.TFAE [Transposes S S' f g,
      ∀ A A', S.OrthSets A (relImage g A') ↔ S'.OrthSets (relImage f A) A',
      (∀ A A', S.closure A = A → S'.closure A' = A' →
          (S.OrthSets A (S.closure (relImage g A')) ↔
            S'.OrthSets (S'.closure (relImage f A)) A')) ∧
        (∀ A, S'.closure (relImage f (S.closure A)) = S'.closure (relImage f A)) ∧
        ∀ A', S.closure (relImage g (S'.closure A')) = S.closure (relImage g A')] := by
  tfae_have 2 → 1 := fun h x x' => by
    simpa only [relImage_singleton] using h {x} {x'}
  tfae_have 1 → 2 := orthSets_relImage_of_transposes
  tfae_have 2 → 3 := by
    intro h
    have h1 : ∀ A A', S'.OrthSets (relImage f A) A' ↔ S.OrthSets A (relImage g A') :=
      fun A A' => (h A A').symm
    have h2 : ∀ A' A, S.OrthSets (relImage g A') A ↔ S'.OrthSets A' (relImage f A) :=
      fun A' A => by rw [orthSets_comm, h, orthSets_comm]
    refine ⟨fun A A' _ _ => ?_, closure_relImage_closure h1, closure_relImage_closure h2⟩
    rw [orthSets_closure_right, orthSets_closure_left, h]
  tfae_have 3 → 2 := by
    rintro ⟨ha, hb, hc⟩ A A'
    rw [← orthSets_closure_left, ← orthSets_closure_right, ← hc,
      ha _ _ (closure_closure A) (closure_closure A'), hb, orthSets_closure_left,
      orthSets_closure_right]
  tfae_finish

/-- If `f` and `g` are transposes, `(relImage f (A^⊥⊥))^⊥⊥ = (relImage f A)^⊥⊥` and
`(relImage g (A'^⊥⊥))^⊥⊥ = (relImage g A')^⊥⊥` for all parts. -/
theorem Transposes.closure_relImage_closure {f : E → Set E'} {g : E' → Set E}
    (h : Transposes S S' f g) :
    (∀ A, S'.closure (relImage f (S.closure A)) = S'.closure (relImage f A)) ∧
      ∀ A', S.closure (relImage g (S'.closure A')) = S.closure (relImage g A') :=
  ⟨OrthogonalitySpace.closure_relImage_closure fun A A' =>
      (orthSets_relImage_of_transposes h A A').symm,
    OrthogonalitySpace.closure_relImage_closure fun A' A => by
      rw [orthSets_comm, orthSets_relImage_of_transposes h, orthSets_comm]⟩

/-- A transpose is unique up to closure: two transposes `g₁`, `g₂` of `f` have
`(g₁ x')^⊥⊥ = (g₂ x')^⊥⊥`. -/
theorem Transposes.closure_eq {f : E → Set E'} {g₁ g₂ : E' → Set E}
    (h₁ : Transposes S S' f g₁) (h₂ : Transposes S S' f g₂) (x' : E') :
    S.closure (g₁ x') = S.closure (g₂ x') := by
  refine congrArg S.perp (Set.ext fun x => ?_)
  rw [mem_perp_iff_orthSets, mem_perp_iff_orthSets, orthSets_comm, h₁, ← h₂, orthSets_comm]

variable (S') in
/-- A correspondence induces the map `A ↦ (relImage f A)^⊥⊥` on closed sets. -/
def closedMap (f : E → Set E') (A : S.ClosedSet) : S'.ClosedSet :=
  ⟨S'.closure (relImage f A.val), closure_closure _⟩

/-- `closedMap f A` is the supremum of the closed sets `(f x)^⊥⊥`, `x ∈ A`. -/
theorem closedMap_eq_iSup (f : E → Set E') (A : S.ClosedSet) :
    closedMap S' f A = ⨆ x ∈ A.val, (⟨S'.closure (f x), closure_closure _⟩ : S'.ClosedSet) := by
  apply Subtype.ext
  change S'.closure (relImage f A.val) = _
  rw [ClosedSet.biSup_val]
  exact (closure_biUnion_closure A.val f).symm

/-- The elements `x` with `f x ⊥ {x'}`. -/
def orthPreimage (S' : OrthogonalitySpace E') (f : E → Set E') (x' : E') : Set E :=
  {x | S'.OrthSets (f x) {x'}}

lemma closedMap_sSup_val (f : E → Set E') (F : Set S.ClosedSet) :
    (sSup (closedMap S' f '' F)).val = S'.closure (relImage f (⋃ A ∈ F, A.val)) := by
  rw [ClosedSet.sSup_val, Set.biUnion_image]
  change S'.closure (⋃ A ∈ F, S'.closure (relImage f A.val)) = _
  rw [closure_biUnion_closure F (fun A => relImage f A.val)]
  congr 1
  ext y
  simp [relImage]

/-- A correspondence `f : E → Set E'` has a transpose if and only if
`(relImage f (A^⊥⊥))^⊥⊥ = (relImage f A)^⊥⊥` for every part `A`, if and only if
`{x | f x ⊆ C}` is closed for every closed `C`, if and only if `{x | f x ⊥ {x'}}` is closed
for every `x'`, if and only if `closedMap f` preserves arbitrary suprema and sends
`{x}^⊥⊥` to `(f x)^⊥⊥`. -/
theorem exists_transposes_tfae (f : E → Set E') :
    List.TFAE [∃ g, Transposes S S' f g,
      ∀ A, S'.closure (relImage f (S.closure A)) = S'.closure (relImage f A),
      ∀ C, S'.closure C = C → S.closure {x | f x ⊆ C} = {x | f x ⊆ C},
      ∀ x', S.closure (orthPreimage S' f x') = orthPreimage S' f x',
      (∀ F : Set S.ClosedSet, closedMap S' f (sSup F) = sSup (closedMap S' f '' F)) ∧
        ∀ x, (closedMap S' f (S.principal x)).val = S'.closure (f x)] := by
  tfae_have 1 → 2 := fun ⟨_, h⟩ => h.closure_relImage_closure.1
  tfae_have 2 → 3 := by
    intro h C hC
    refine Set.Subset.antisymm (fun x hx => ?_) (subset_closure _)
    have hsub : relImage f {x | f x ⊆ C} ⊆ C := Set.iUnion₂_subset fun _ h => h
    calc f x ⊆ relImage f (S.closure {x | f x ⊆ C}) := subset_relImage f hx
      _ ⊆ S'.closure (relImage f (S.closure {x | f x ⊆ C})) := subset_closure _
      _ = S'.closure (relImage f {x | f x ⊆ C}) := h _
      _ ⊆ C := (closure_mono hsub).trans hC.le
  tfae_have 3 → 4 := by
    intro h x'
    have : orthPreimage S' f x' = {x | f x ⊆ S'.perp {x'}} := by
      ext x
      change S'.OrthSets (f x) {x'} ↔ f x ⊆ S'.perp {x'}
      rw [orthSets_comm, orthSets_iff_subset_perp]
    rw [this]
    exact h _ (closure_perp _)
  tfae_have 4 → 1 := by
    intro h
    refine ⟨fun x' => S.perp (orthPreimage S' f x'), fun x x' => ?_⟩
    rw [orthSets_comm, ← mem_perp_iff_orthSets]
    change x ∈ S.closure (orthPreimage S' f x') ↔ _
    rw [h]
    rfl
  tfae_have 2 → 5 := by
    intro h
    refine ⟨fun F => Subtype.ext ?_, fun x => ?_⟩
    · rw [closedMap_sSup_val]
      change S'.closure (relImage f (sSup F).val) = _
      rw [ClosedSet.sSup_val, h]
    · change S'.closure (relImage f (S.closure {x})) = _
      rw [h, relImage_singleton]
  tfae_have 5 → 2 := by
    rintro ⟨ha, hb⟩ A
    have hA : (⟨S.closure A, closure_closure A⟩ : S.ClosedSet) = sSup (S.principal '' A) :=
      Subtype.ext (by rw [sSup_image, ClosedSet.biSup_principal_val])
    have key := congrArg Subtype.val (ha (S.principal '' A))
    rw [← hA, ClosedSet.sSup_val, Set.biUnion_image, Set.biUnion_image] at key
    simp only [hb] at key
    rw [closure_biUnion_closure] at key
    exact key
  tfae_finish

end OrthogonalitySpace

end LeanPool.OrthogonalitySpaces
