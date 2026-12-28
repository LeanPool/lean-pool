/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
public import Mathlib.CategoryTheory.Limits.VanKampen
public import TauCeti.CategoryTheory.EquivalenceRelation

/-!
# Giraud's axioms

`GiraudAxioms E` says that the category `E` has finite limits, that it has small coproducts, which
are disjoint and universal, that its equivalence relations are universally effective, and that it
has a small separating family. The conditions are expressed by the definitions of Mathlib:
`IsUniversalColimit`, `CoproductDisjoint`, `IsUniversallyEffectiveEquivalenceRelation` and
`ObjectProperty.IsSeparating`.

## Main definitions

* `GiraudAxioms`: Giraud's axioms.
* `IsCover`: a family of morphisms `Y_j ⟶ X` such that two morphisms from any `Z ⟶ X` are equal
  if they are so after base change to the `Y_j`.

## Main results

* `GiraudAxioms.exists_quotient`: an equivalence relation is the kernel pair of a coequalizer,
  which is a cover.
* `isUniversallyEffectiveEquivalenceRelation_of_isUniversalColimit`: an equivalence relation is
  universally effective if it is the kernel pair of a coequalizer which is a universal colimit.
-/

@[expose] public section

universe v u

open CategoryTheory Limits TauCeti.CategoryTheory

namespace LeanPool.GiraudTheorem

/-- **Giraud's axioms** for a category `E` whose morphisms are in `Type v`: finite limits; small
coproducts, universal and disjoint; universally effective equivalence relations; a small separating
family. -/
structure GiraudAxioms (E : Type u) [Category.{v} E] : Prop where
  /-- The category has finite limits. -/
  hasFiniteLimits : HasFiniteLimits E
  /-- The category has small coproducts. -/
  hasCoproducts : HasCoproducts.{v} E
  /-- The small coproducts are universal. -/
  isUniversalColimit : ∀ {ι : Type v} {X : ι → E} (c : Cofan X), IsColimit c →
    IsUniversalColimit c
  /-- The small coproducts are disjoint. -/
  coproductDisjoint : ∀ {ι : Type v} (X : ι → E), CoproductDisjoint X
  /-- The equivalence relations are universally effective. -/
  isUniversallyEffective : ∀ {R X : E} (p₁ p₂ : R ⟶ X) [IsEquivalenceRelation p₁ p₂],
    IsUniversallyEffectiveEquivalenceRelation p₁ p₂
  /-- There is a small separating family of objects. -/
  exists_isSeparating : ∃ (ι : Type v) (G : ι → E), (ObjectProperty.ofObj G).IsSeparating

section Coproducts

variable {E : Type u} [Category.{v} E]

/-- If the coproducts are universal, an object with a morphism to an initial object is initial. -/
lemma isInitial_of_universal
    (h : ∀ {ι : Type v} {X : ι → E} (c : Cofan X), IsColimit c → IsUniversalColimit c)
    {I A : E} (hI : IsInitial I) (f : A ⟶ I) : Nonempty (IsInitial A) := by
  let c : Cofan (PEmpty.elim : PEmpty.{v + 1} → E) := Cofan.mk I fun i => i.elim
  have hc : IsColimit c := Cofan.IsColimit.mk _ (fun s => hI.to _) (fun _ i => i.elim)
    fun _ _ _ => hI.hom_ext _ _
  let c' : Cofan (PEmpty.elim : PEmpty.{v + 1} → E) := Cofan.mk A fun i => i.elim
  obtain ⟨hc'⟩ := h c hc c' (𝟙 _) f (by ext ⟨i⟩; exact i.elim)
    (fun ⟨i⟩ => i.elim) fun ⟨i⟩ => i.elim
  refine ⟨IsInitial.ofUniqueHom (fun Y => Cofan.IsColimit.desc hc' fun i => i.elim) fun Y m =>
    Cofan.IsColimit.hom_ext hc' _ _ fun i => i.elim⟩

lemma GiraudAxioms.mono_inj (hE : GiraudAxioms E) {ι : Type v} {X : ι → E} (c : Cofan X)
    (hc : IsColimit c) (i : ι) : Mono (c.inj i) :=
  (hE.coproductDisjoint X).mono_inj hc i

/-- An object with morphisms to two distinct summands of a coproduct, which agree in the coproduct,
is initial. -/
lemma GiraudAxioms.disjoint (hE : GiraudAxioms E) {ι : Type v} {X : ι → E} (c : Cofan X)
    (hc : IsColimit c) (i j : ι) (hij : i ≠ j) {P : E} (a : P ⟶ X i) (b : P ⟶ X j)
    (h : a ≫ c.inj i = b ≫ c.inj j) : Nonempty (IsInitial P) := by
  have := hE.hasFiniteLimits
  obtain ⟨hI⟩ := (hE.coproductDisjoint X).nonempty_isInitial_of_ne hc hij _
    (pullback.isLimit (c.inj i) (c.inj j))
  exact isInitial_of_universal hE.isUniversalColimit hI (pullback.lift a b h)

end Coproducts

section Quotients

/-- A family of morphisms `Y_j ⟶ X` such that every morphism `Z ⟶ X` lifts, locally on `Z`, to one
of the `Y_j`: two morphisms from `Z` are equal if they are so after composition with the morphisms
`P ⟶ Z` such that `P ⟶ X` factors through one of the `Y_j`. -/
def IsCover {E : Type u} [Category.{v} E] {κ : Type*} {Y : κ → E} {X : E} (g : ∀ j, Y j ⟶ X) :
    Prop :=
  ∀ {Z T : E} (a : Z ⟶ X) (u v : Z ⟶ T),
    (∀ j {P : E} (k : P ⟶ Z) (k' : P ⟶ Y j), k ≫ a = k' ≫ g j → k ≫ u = k ≫ v) → u = v

/-- In a category satisfying Giraud's axioms, an equivalence relation has a coequalizer, of which
it is the kernel pair, and which is a cover. -/
theorem GiraudAxioms.exists_quotient {E : Type u} [Category.{v} E] (hE : GiraudAxioms E) {R Y : E}
    {r₁ r₂ : R ⟶ Y} (h : IsEquivalenceRelation r₁ r₂) :
    ∃ c : Cofork r₁ r₂, Nonempty (IsColimit c) ∧ IsPullback r₁ r₂ c.π c.π ∧
      IsCover fun _ : Unit => c.π := by
  have := hE.hasFiniteLimits
  obtain ⟨⟨e⟩⟩ := hE.isUniversallyEffective r₁ r₂
  refine ⟨_, ⟨e.isCoequalizer⟩, e.isKernelPair, fun a u v hu => ?_⟩
  have : EffectiveEpi (pullback.fst a e.π) :=
    e.universally_effectiveEpi_π _ _ _ (IsPullback.of_hasPullback a e.π)
  rw [← cancel_epi (pullback.fst a e.π)]
  exact hu () _ _ pullback.condition

variable {D : Type*} [Category* D] {R Y : D} {r₁ r₂ : R ⟶ Y}

/-- A jointly monic pair which is reflexive, symmetric and transitive on the morphisms from every
object is an equivalence relation. -/
lemma isEquivalenceRelation_of_hom [HasPullback r₂ r₁]
    (mono : ∀ {Z : D} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b)
    (refl : ∀ {Z : D} (y : Z ⟶ Y), ∃ a : Z ⟶ R, a ≫ r₁ = y ∧ a ≫ r₂ = y)
    (symm : ∀ {Z : D} (a : Z ⟶ R), ∃ b : Z ⟶ R, b ≫ r₁ = a ≫ r₂ ∧ b ≫ r₂ = a ≫ r₁)
    (trans : ∀ {Z : D} (a b : Z ⟶ R), a ≫ r₂ = b ≫ r₁ →
      ∃ c : Z ⟶ R, c ≫ r₁ = a ≫ r₁ ∧ c ≫ r₂ = b ≫ r₂) : IsEquivalenceRelation r₁ r₂ := by
  refine isEquivalenceRelation_iff.2 ⟨⟨fun Z a b => mono a b⟩, fun Z => ⟨fun y => ?_, ?_, ?_⟩⟩
  · exact Rel.ofPairHom_iff.2 (refl y)
  · intro x y h
    obtain ⟨a, rfl, rfl⟩ := Rel.ofPairHom_iff.1 h
    exact Rel.ofPairHom_iff.2 (symm a)
  · intro x y z h h'
    obtain ⟨a, rfl, rfl⟩ := Rel.ofPairHom_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Rel.ofPairHom_iff.1 h'
    exact Rel.ofPairHom_iff.2 (trans a b hb.symm)

/-- A right adjoint preserves equivalence relations. -/
lemma isEquivalenceRelation_map {T : Type*} [Category* T] [HasPullbacks D] {L : D ⥤ T} {N : T ⥤ D}
    (adj : L ⊣ N) {R Y : T} {r₁ r₂ : R ⟶ Y} (h : IsEquivalenceRelation r₁ r₂) :
    IsEquivalenceRelation (N.map r₁) (N.map r₂) := by
  have key : ∀ {Z : D} (a b : Z ⟶ N.obj Y), Rel.ofPairHom (N.map r₁) (N.map r₂) Z a b ↔
      Rel.ofPairHom r₁ r₂ (L.obj Z) ((adj.homEquiv _ _).symm a) ((adj.homEquiv _ _).symm b) := by
    intro Z a b
    simp only [Rel.ofPairHom_iff]
    refine ((adj.homEquiv Z R).exists_congr fun t => ?_).symm
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, Equiv.eq_symm_apply,
      Equiv.eq_symm_apply]
  refine isEquivalenceRelation_iff.2 ⟨⟨fun Z a b h₁ h₂ =>
    (adj.homEquiv _ _).symm.injective (h.hom_ext ?_ ?_)⟩, fun Z => ⟨fun a => ?_, fun hab => ?_,
      fun hab hbc => ?_⟩⟩
  · rw [← adj.homEquiv_naturality_right_symm, h₁, adj.homEquiv_naturality_right_symm]
  · rw [← adj.homEquiv_naturality_right_symm, h₂, adj.homEquiv_naturality_right_symm]
  · exact (key _ _).2 ((h.equivalence_ofPairHom _).refl _)
  · exact (key _ _).2 ((h.equivalence_ofPairHom _).symm ((key _ _).1 hab))
  · exact (key _ _).2 ((h.equivalence_ofPairHom _).trans ((key _ _).1 hab) ((key _ _).1 hbc))

/-- The base change of a coequalizer which is a universal colimit is a regular epimorphism. -/
lemma isRegularEpi_pullback_fst [HasPullbacks D] {c : Cofork r₁ r₂} (hc : IsUniversalColimit c)
    {Z : D} (a : Z ⟶ c.pt) : IsRegularEpi (pullback.fst a c.π) := by
  have hπ : pullback.snd a c.π ≫ c.π = pullback.fst a c.π ≫ a := pullback.condition.symm
  let P := pullback a c.π
  let S := pullback (r₁ ≫ c.π) a
  have hS : pullback.fst (r₁ ≫ c.π) a ≫ r₁ ≫ c.π = pullback.snd _ _ ≫ a := pullback.condition
  let s₁ : S ⟶ P := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ r₁)
    (by rw [Category.assoc, hS])
  let s₂ : S ⟶ P := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ r₂)
    (by rw [Category.assoc, ← c.condition, hS])
  let d : Cofork s₁ s₂ := Cofork.ofπ (pullback.fst a c.π) (by simp [s₁, s₂])
  let α : parallelPair s₁ s₂ ⟶ parallelPair r₁ r₂ :=
    parallelPairHom _ _ _ _ (pullback.fst _ _) (pullback.snd _ _) (by simp [s₁]) (by simp [s₂])
  have hsq : ∀ (r : R ⟶ Y) (s : S ⟶ P) (h₁ : s ≫ pullback.fst a c.π = pullback.snd _ _)
      (h₂ : s ≫ pullback.snd a c.π = pullback.fst _ _ ≫ r) (h₃ : r ≫ c.π = r₁ ≫ c.π),
      IsPullback s (pullback.fst (r₁ ≫ c.π) a) (pullback.snd a c.π) r := by
    intro r s h₁ h₂ h₃
    refine IsPullback.of_right (h₁₂ := pullback.fst a c.π) (h₂₂ := c.π) (v₁₃ := a) ?_ h₂
      (IsPullback.of_hasPullback a c.π)
    rw [h₁, h₃]
    exact (IsPullback.of_hasPullback (r₁ ≫ c.π) a).flip
  have hq₁ := hsq r₁ s₁ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) rfl
  have hq₂ := hsq r₂ s₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) c.condition.symm
  obtain ⟨hd⟩ := hc d α a (by
    ext ⟨⟩
    · simpa [d, α, s₁] using hS
    · exact hπ) (by
    rintro _ _ (_ | _ | _)
    · exact hq₁
    · exact hq₂
    · simpa using IsPullback.of_horiz_isIso ⟨by simp⟩) (by
    rintro ⟨⟩
    · simpa [d, α, s₁] using (IsPullback.of_hasPullback (r₁ ≫ c.π) a).flip
    · exact IsPullback.of_hasPullback a c.π)
  exact ⟨⟨Cofork.IsColimit.regularEpi hd⟩⟩

/-- An equivalence relation is universally effective if it is the kernel pair of its coequalizer
and the coequalizer is a universal colimit. -/
theorem isUniversallyEffectiveEquivalenceRelation_of_isUniversalColimit [HasPullbacks D]
    (h : IsEquivalenceRelation r₁ r₂) {c : Cofork r₁ r₂} (hk : IsPullback r₁ r₂ c.π c.π)
    (hc : IsUniversalColimit c) : IsUniversallyEffectiveEquivalenceRelation r₁ r₂ := by
  obtain ⟨⟨e⟩⟩ := h
  have hc' := hc.isColimit
  have hs : ∀ s : PushoutCocone r₁ r₂, s.inl = s.inr := fun s => by
    rw [← Category.id_comp s.inl, ← e.reflexivity₁, Category.assoc, s.condition,
      ← Category.assoc, e.reflexivity₂, Category.id_comp]
  refine ⟨⟨{ toEquivalenceRelation := e
             B := c.pt
             π := c.π
             isKernelPair := hk
             isPushout := ⟨⟨c.condition⟩, ⟨PushoutCocone.IsColimit.mk _
               (fun s => Cofork.IsColimit.desc hc' s.inl ?_) (fun s => ?_) (fun s => ?_)
               fun s m h₁ _ => Cofork.IsColimit.hom_ext hc' ?_⟩⟩
             universally_effectiveEpi_π := fun X' Y' i₁ i₂ f' hf => ?_ }⟩⟩
  · rw [s.condition, hs]
  · exact Cofork.IsColimit.π_desc' hc' _ _
  · exact (Cofork.IsColimit.π_desc' hc' _ _).trans (hs s)
  · exact h₁.trans (Cofork.IsColimit.π_desc' hc' _ _).symm
  · have := isRegularEpi_pullback_fst hc i₂
    have h₁ : f' = hf.isoPullback.hom ≫ pullback.fst i₂ c.π := by simp
    have h₂ : IsRegularEpi f' := by
      rw [h₁]
      exact ((MorphismProperty.regularEpi D).cancel_left_of_respectsIso _ _).2 this
    infer_instance

end Quotients

end LeanPool.GiraudTheorem
