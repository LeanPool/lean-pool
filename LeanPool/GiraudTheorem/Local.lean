/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GiraudTheorem.Basic

/-!
# Local arguments in a category satisfying Giraud's axioms

## Main results

* `GiraudAxioms.balanced`: a monomorphism which is an epimorphism is an isomorphism.
* `GiraudAxioms.exists_factor`: every morphism is a quotient by an effective equivalence relation
  followed by a monomorphism.
* `GiraudAxioms.cover_of_epi`, `GiraudAxioms.cover_of_jointlyEpi`: the epimorphisms and the small
  jointly epimorphic families are covers, which means that they are universally epimorphic.
* `GiraudAxioms.glue`: gluing of morphisms along a small jointly epimorphic family.

## Implementation notes

That the category is balanced is proved by the quotient of `X ⊔ X` by the relation which identifies
the two copies of a subobject `A` of `X`: the two maps from `X` to the quotient are equal if
`A ⟶ X` is an epimorphism, and `A` is their equalizer since the relation is effective.
-/

@[expose] public section

universe v u

open CategoryTheory Limits TauCeti.CategoryTheory

namespace LeanPool.GiraudTheorem

variable {E : Type u} [Category.{v} E]

section Coproducts

variable [HasFiniteLimits E] (hE : GiraudAxioms E)

include hE

/-- The decomposition of an object above a coproduct. -/
lemma GiraudAxioms.decomp {ι : Type v} {Ys : ι → E} {c : Cofan Ys} (hc : IsColimit c) {Z : E}
    (a : Z ⟶ c.pt) :
    Nonempty (IsColimit (Cofan.mk Z fun j => pullback.fst a (c.inj j))) :=
  hE.isUniversalColimit c hc (Cofan.mk Z fun j => pullback.fst a (c.inj j))
    (Discrete.natTrans fun ⟨j⟩ => pullback.snd a (c.inj j)) a
    (by ext ⟨j⟩; exact pullback.condition.symm) (.of_discrete _)
    fun ⟨j⟩ => IsPullback.of_hasPullback _ _

/-- Two morphisms are equal if they are so on the pieces of a decomposition. -/
lemma GiraudAxioms.decomp_ext {ι : Type v} {Ys : ι → E} {c : Cofan Ys} (hc : IsColimit c)
    {Z T : E} (a : Z ⟶ c.pt) {u v : Z ⟶ T}
    (h : ∀ j {P : E} (g : P ⟶ Z) (g' : P ⟶ Ys j), g ≫ a = g' ≫ c.inj j → g ≫ u = g ≫ v) :
    u = v := by
  obtain ⟨hd⟩ := hE.decomp hc a
  exact Cofan.IsColimit.hom_ext hd _ _ fun j => h j _ _ pullback.condition

omit [HasFiniteLimits E] in
/-- Two morphisms from the source of `a` and `b`, which land in distinct summands, are equal. -/
lemma GiraudAxioms.eq_of_ne {ι : Type v} {Ys : ι → E} {c : Cofan Ys} (hc : IsColimit c)
    {i j : ι} (hij : i ≠ j) {Z T : E} {a : Z ⟶ Ys i} {b : Z ⟶ Ys j}
    (h : a ≫ c.inj i = b ≫ c.inj j) (u v : Z ⟶ T) : u = v := by
  obtain ⟨hI⟩ := hE.disjoint c hc i j hij a b h
  exact hI.hom_ext _ _

end Coproducts

section Balanced

variable [HasFiniteLimits E] (hE : GiraudAxioms E) {A X : E} (m : A ⟶ X)

/-- The summands of the relation on `X ⊔ X` which identifies the two copies of `A`. -/
def amalgObj (_ : A ⟶ X) (p : ULift.{v} Bool × ULift.{v} Bool) : E :=
  if p.1 = p.2 then X else A

/-- The morphisms of the summands to `X`. -/
def amalgMap (p : ULift.{v} Bool × ULift.{v} Bool) : amalgObj m p ⟶ X :=
  if h : p.1 = p.2 then eqToHom (by simp [amalgObj, h]) else eqToHom (by simp [amalgObj, h]) ≫ m

instance [Mono m] (p : ULift.{v} Bool × ULift.{v} Bool) : Mono (amalgMap m p) := by
  unfold amalgMap
  split_ifs <;> infer_instance

omit [HasFiniteLimits E] in
lemma amalgMap_factor (p : ULift.{v} Bool × ULift.{v} Bool) {Z : E} (z : Z ⟶ X)
    (h : p.1 = p.2 ∨ ∃ z', z' ≫ m = z) : ∃ t : Z ⟶ amalgObj m p, t ≫ amalgMap m p = z := by
  unfold amalgMap
  split_ifs with h1
  · exact ⟨z ≫ eqToHom (by simp [amalgObj, h1]), by simp⟩
  · obtain ⟨z', hz⟩ := h.resolve_left h1
    exact ⟨z' ≫ eqToHom (by simp [amalgObj, h1]), by simp [hz]⟩

omit [HasFiniteLimits E] in
lemma amalgMap_factor' (p : ULift.{v} Bool × ULift.{v} Bool) {Z : E}
    (t : Z ⟶ amalgObj m p) : p.1 = p.2 ∨ ∃ z', z' ≫ m = t ≫ amalgMap m p := by
  unfold amalgMap
  split_ifs with h1
  · exact .inl h1
  · exact .inr ⟨t ≫ eqToHom (by simp [amalgObj, h1]), by simp⟩

include hE in
/-- In a category satisfying Giraud's axioms, a monomorphism which is an epimorphism is an
isomorphism. -/
theorem GiraudAxioms.balanced [Mono m] [Epi m] : IsIso m := by
  have := hE.hasCoproducts
  let Y : E := ∐ fun _ : ULift.{v} Bool => X
  let cY : Cofan (fun _ : ULift.{v} Bool => X) := Cofan.mk Y (Sigma.ι _)
  have hY : IsColimit cY := coproductIsCoproduct _
  let cR : Cofan (amalgObj m) := Cofan.mk (∐ amalgObj m) (Sigma.ι _)
  have hR : IsColimit cR := coproductIsCoproduct _
  let r₁ : cR.pt ⟶ Y := Sigma.desc fun p => amalgMap m p ≫ cY.inj p.1
  let r₂ : cR.pt ⟶ Y := Sigma.desc fun p => amalgMap m p ≫ cY.inj p.2
  have hr₁ : ∀ p, cR.inj p ≫ r₁ = amalgMap m p ≫ cY.inj p.1 := fun p => Sigma.ι_comp_desc _ _
  have hr₂ : ∀ p, cR.inj p ≫ r₂ = amalgMap m p ≫ cY.inj p.2 := fun p => Sigma.ι_comp_desc _ _
  have hmono := hE.mono_inj cY hY
  -- a pair of morphisms lies in the relation if it does so on a decomposition
  have hloc : ∀ {κ : Type v} {Zs : κ → E} {c : Cofan Zs} (_ : IsColimit c) (u₁ u₂ : c.pt ⟶ Y),
      (∀ k, ∃ a : Zs k ⟶ cR.pt, a ≫ r₁ = c.inj k ≫ u₁ ∧ a ≫ r₂ = c.inj k ≫ u₂) →
      ∃ a : c.pt ⟶ cR.pt, a ≫ r₁ = u₁ ∧ a ≫ r₂ = u₂ := by
    intro κ Zs c hc u₁ u₂ h
    choose a h₁ h₂ using h
    refine ⟨Cofan.IsColimit.desc hc a, Cofan.IsColimit.hom_ext hc _ _ fun k => ?_,
      Cofan.IsColimit.hom_ext hc _ _ fun k => ?_⟩
    · rw [Cofan.IsColimit.fac_assoc, h₁]
    · rw [Cofan.IsColimit.fac_assoc, h₂]
  have hrel : IsEquivalenceRelation r₁ r₂ := by
    refine isEquivalenceRelation_of_hom (fun {Z} a b h₁ h₂ => ?_) (fun {Z} y => ?_)
      (fun {Z} a => ?_) fun {Z} a b hab => ?_
    · refine hE.decomp_ext hR a fun p P g g' hg => hE.decomp_ext hR (g ≫ b) fun q Q k k' hk => ?_
      have e₁ : (k ≫ g' ≫ amalgMap m p) ≫ cY.inj p.1 = (k' ≫ amalgMap m q) ≫ cY.inj q.1 := by
        have := congrArg (k ≫ g ≫ ·) h₁
        simpa [reassoc_of% hg, reassoc_of% hk, hr₁] using this
      have e₂ : (k ≫ g' ≫ amalgMap m p) ≫ cY.inj p.2 = (k' ≫ amalgMap m q) ≫ cY.inj q.2 := by
        have := congrArg (k ≫ g ≫ ·) h₂
        simpa [reassoc_of% hg, reassoc_of% hk, hr₂] using this
      by_cases hp : p.1 = q.1
      · by_cases hp' : p.2 = q.2
        · obtain rfl : p = q := Prod.ext hp hp'
          have e₃ := (cancel_mono (cY.inj p.1)).1 e₁
          rw [← Category.assoc, cancel_mono] at e₃
          rw [hg, hk, ← e₃, Category.assoc]
        · exact hE.eq_of_ne hY hp' e₂ _ _
      · exact hE.eq_of_ne hY hp e₁ _ _
    · obtain ⟨hd⟩ := hE.decomp hY y
      refine hloc hd y y fun j => ?_
      obtain ⟨t, ht⟩ := amalgMap_factor m (j, j) (pullback.snd y (cY.inj j)) (.inl rfl)
      exact ⟨t ≫ cR.inj (j, j), by simp [hr₁, reassoc_of% ht, pullback.condition],
        by simp [hr₂, reassoc_of% ht, pullback.condition]⟩
    · obtain ⟨hd⟩ := hE.decomp hR a
      refine hloc hd _ _ fun p => ?_
      obtain ⟨t, ht⟩ := amalgMap_factor m (p.2, p.1) (pullback.snd a (cR.inj p) ≫ amalgMap m p)
        ((amalgMap_factor' m p _).imp Eq.symm id)
      refine ⟨t ≫ cR.inj (p.2, p.1), ?_, ?_⟩
      · simp [hr₁, hr₂, reassoc_of% ht, pullback.condition_assoc]
      · simp [hr₁, hr₂, reassoc_of% ht, pullback.condition_assoc]
    · obtain ⟨hd⟩ := hE.decomp hR a
      refine hloc hd _ _ fun p => ?_
      obtain ⟨hd'⟩ := hE.decomp hR (pullback.fst a (cR.inj p) ≫ b)
      refine hloc hd' _ _ fun q => ?_
      let k := pullback.fst (pullback.fst a (cR.inj p) ≫ b) (cR.inj q)
      let k' := pullback.snd (pullback.fst a (cR.inj p) ≫ b) (cR.inj q)
      have hk : k ≫ pullback.fst a (cR.inj p) ≫ b = k' ≫ cR.inj q := pullback.condition
      have e : (k ≫ pullback.snd a (cR.inj p) ≫ amalgMap m p) ≫ cY.inj p.2 =
          (k' ≫ amalgMap m q) ≫ cY.inj q.1 := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← hr₁, ← hr₂, ← reassoc_of% hk, ← hab,
          pullback.condition_assoc]
      have goal₁ : k ≫ pullback.fst a (cR.inj p) ≫ a ≫ r₁ =
          (k ≫ pullback.snd a (cR.inj p) ≫ amalgMap m p) ≫ cY.inj p.1 := by
        simp [hr₁, pullback.condition_assoc]
      have goal₂ : k ≫ pullback.fst a (cR.inj p) ≫ b ≫ r₂ =
          (k' ≫ amalgMap m q) ≫ cY.inj q.2 := by
        rw [reassoc_of% hk, hr₂, Category.assoc]
      by_cases hp : p.2 = q.1
      · have e' : k ≫ pullback.snd a (cR.inj p) ≫ amalgMap m p = k' ≫ amalgMap m q := by
          obtain ⟨q₁, q₂⟩ := q
          obtain rfl : p.2 = q₁ := hp
          exact (cancel_mono (cY.inj p.2)).1 e
        obtain ⟨t, ht⟩ := amalgMap_factor m (p.1, q.2) (k' ≫ amalgMap m q) (by
          rcases amalgMap_factor' m q k' with h | h
          · rcases amalgMap_factor' m p (k ≫ pullback.snd a (cR.inj p)) with h' | h'
            · exact .inl (h'.trans (hp.trans h))
            · rw [Category.assoc, e'] at h'
              exact .inr h'
          · exact .inr h)
        refine ⟨t ≫ cR.inj (p.1, q.2), ?_, ?_⟩
        · rw [Category.assoc, hr₁, reassoc_of% ht]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').symm.trans goal₁.symm)
        · rw [Category.assoc, hr₂, reassoc_of% ht]
          exact (Category.assoc _ _ _).symm.trans goal₂.symm
      · obtain ⟨hI⟩ := hE.disjoint cY hY p.2 q.1 hp _ _ e
        exact ⟨hI.to _, hI.hom_ext _ _, hI.hom_ext _ _⟩
  obtain ⟨q, -, hq, -⟩ := hE.exists_quotient hrel
  let j₀ : ULift.{v} Bool := ⟨false⟩
  let j₁ : ULift.{v} Bool := ⟨true⟩
  have h01 : cY.inj j₀ ≫ q.π = cY.inj j₁ ≫ q.π := by
    rw [← cancel_epi m]
    obtain ⟨t, ht⟩ := amalgMap_factor m (j₀, j₁) m (.inr ⟨𝟙 _, Category.id_comp _⟩)
    have h₁ : m ≫ cY.inj j₀ = t ≫ cR.inj (j₀, j₁) ≫ r₁ := by rw [hr₁, reassoc_of% ht]
    have h₂ : m ≫ cY.inj j₁ = t ≫ cR.inj (j₀, j₁) ≫ r₂ := by rw [hr₂, reassoc_of% ht]
    rw [reassoc_of% h₁, reassoc_of% h₂, q.condition]
  let t : X ⟶ cR.pt := hq.lift _ _ h01
  have ht₁ : t ≫ r₁ = cY.inj j₀ := hq.lift_fst _ _ _
  have ht₂ : t ≫ r₂ = cY.inj j₁ := hq.lift_snd _ _ _
  obtain ⟨hd⟩ := hE.decomp hR t
  have hs : ∀ p, ∃ s : pullback t (cR.inj p) ⟶ A, s ≫ m = pullback.fst t (cR.inj p) := by
    intro p
    have e₁ : pullback.fst t (cR.inj p) ≫ cY.inj j₀ =
        (pullback.snd t (cR.inj p) ≫ amalgMap m p) ≫ cY.inj p.1 := by
      rw [← ht₁, pullback.condition_assoc, hr₁, Category.assoc]
    have e₂ : pullback.fst t (cR.inj p) ≫ cY.inj j₁ =
        (pullback.snd t (cR.inj p) ≫ amalgMap m p) ≫ cY.inj p.2 := by
      rw [← ht₂, pullback.condition_assoc, hr₂, Category.assoc]
    by_cases h : j₀ = p.1
    · by_cases h' : j₁ = p.2
      · rcases amalgMap_factor' m p (pullback.snd t (cR.inj p)) with h1 | ⟨z, hz⟩
        · rw [← h, ← h'] at h1
          exact absurd h1 (by simp [j₀, j₁])
        · refine ⟨z, hz.trans ?_⟩
          obtain ⟨p₁, p₂⟩ := p
          obtain rfl : j₀ = p₁ := h
          exact ((cancel_mono (cY.inj j₀)).1 e₁).symm
      · obtain ⟨hI⟩ := hE.disjoint cY hY _ _ h' _ _ e₂
        exact ⟨hI.to _, hI.hom_ext _ _⟩
    · obtain ⟨hI⟩ := hE.disjoint cY hY _ _ h _ _ e₁
      exact ⟨hI.to _, hI.hom_ext _ _⟩
  choose s hs using hs
  have hsm : Cofan.IsColimit.desc hd s ≫ m = 𝟙 X := Cofan.IsColimit.hom_ext hd _ _ fun p => by
    rw [Cofan.IsColimit.fac_assoc, hs]
    exact (Category.comp_id _).symm
  exact ⟨_, by rw [← cancel_mono m, Category.assoc, hsm, Category.comp_id, Category.id_comp], hsm⟩

end Balanced

section Covers

variable [HasFiniteLimits E] (hE : GiraudAxioms E)

include hE

/-- Every morphism `p` is the composite of a cover `q` and a monomorphism; a morphism from the
source of `p` which has the same value on two elements with the same image by `p` factors through
`q`. -/
theorem GiraudAxioms.exists_factor {Y X : E} (p : Y ⟶ X) :
    ∃ (Q : E) (q : Y ⟶ Q) (m : Q ⟶ X), q ≫ m = p ∧ Mono m ∧ (IsCover fun _ : Unit => q) ∧
      ∀ {T : E} (t : Y ⟶ T), (∀ {Z : E} (a b : Z ⟶ Y), a ≫ p = b ≫ p → a ≫ t = b ≫ t) →
        ∃ t' : Q ⟶ T, q ≫ t' = t := by
  have hr : IsEquivalenceRelation (pullback.fst p p) (pullback.snd p p) :=
    IsKernelPair.isEquivalenceRelation (IsPullback.of_hasPullback p p)
  obtain ⟨c, ⟨hc⟩, -, hcov⟩ := hE.exists_quotient hr
  let m := Cofork.IsColimit.desc hc p pullback.condition
  have hm : c.π ≫ m = p := Cofork.IsColimit.π_desc' hc _ _
  refine ⟨c.pt, c.π, m, hm, ⟨fun {Z} a b hab => ?_⟩, hcov, fun t ht =>
    ⟨Cofork.IsColimit.desc hc t (ht _ _ pullback.condition), Cofork.IsColimit.π_desc' hc _ _⟩⟩
  refine hcov a a b fun _ P k k' hk' => hcov (k ≫ b) _ _ fun _ Q l l' hl => ?_
  have h1 : (l ≫ k') ≫ p = l' ≫ p := by
    rw [← hm, Category.assoc, ← reassoc_of% hk', hab, ← reassoc_of% hl]
  have h2 : (l ≫ k') ≫ c.π = l' ≫ c.π := by
    have := congrArg (pullback.lift _ _ h1 ≫ ·) c.condition
    simpa using this
  rw [hk', hl, ← h2, Category.assoc]

/-- The epimorphisms are covers. -/
theorem GiraudAxioms.cover_of_epi {Y X : E} (p : Y ⟶ X) [Epi p] : IsCover fun _ : Unit => p := by
  obtain ⟨Q, q, m, hm, hmono, hcov, -⟩ := hE.exists_factor p
  have h2 : Epi (q ≫ m) := by rw [hm]; infer_instance
  have : Epi m := epi_of_epi q m
  have : IsIso m := hE.balanced m
  intro Z T a u v h
  refine hcov (a ≫ inv m) u v fun i P k k' hk => h i k k' ?_
  rw [← hm, ← reassoc_of% hk, IsIso.inv_hom_id, Category.comp_id]

/-- A jointly epimorphic family is a cover. -/
theorem GiraudAxioms.cover_of_jointlyEpi {κ : Type v} {Ys : κ → E} {X : E} (g : ∀ j, Ys j ⟶ X)
    (hg : ∀ {T : E} (u v : X ⟶ T), (∀ j, g j ≫ u = g j ≫ v) → u = v) : IsCover g := by
  have := hE.hasCoproducts
  have h1 : Epi (Sigma.desc g) := ⟨fun u v h => hg u v fun j => by
    simpa using congrArg (Sigma.ι Ys j ≫ ·) h⟩
  intro Z T a u v h
  refine hE.cover_of_epi (Sigma.desc g) a u v fun _ P k k' hk =>
    hE.decomp_ext (coproductIsCoproduct Ys) k' fun j Q l l' hl => ?_
  have h2 : (l ≫ k) ≫ a = l' ≫ g j := by
    rw [Category.assoc, hk, reassoc_of% hl]
    simp
  simpa using h j _ _ h2

/-- Gluing of morphisms along a jointly epimorphic family. -/
theorem GiraudAxioms.glue {κ : Type v} {Ys : κ → E} {X : E} (g : ∀ j, Ys j ⟶ X)
    (hg : ∀ {T : E} (u v : X ⟶ T), (∀ j, g j ≫ u = g j ≫ v) → u = v) {T : E} (x : ∀ j, Ys j ⟶ T)
    (hx : ∀ j k {P : E} (a : P ⟶ Ys j) (b : P ⟶ Ys k), a ≫ g j = b ≫ g k → a ≫ x j = b ≫ x k) :
    ∃ t : X ⟶ T, ∀ j, g j ≫ t = x j := by
  have := hE.hasCoproducts
  have h1 : Epi (Sigma.desc g) := ⟨fun u v h => hg u v fun j => by
    simpa using congrArg (Sigma.ι Ys j ≫ ·) h⟩
  obtain ⟨Q, q, m, hm, hmono, -, hfac⟩ := hE.exists_factor (Sigma.desc g)
  have h2 : Epi (q ≫ m) := by rw [hm]; infer_instance
  have : Epi m := epi_of_epi q m
  have : IsIso m := hE.balanced m
  obtain ⟨t, ht⟩ := hfac (Sigma.desc x) fun {Z} a b hab => by
    refine hE.decomp_ext (coproductIsCoproduct Ys) a fun j P k k' hk =>
      hE.decomp_ext (coproductIsCoproduct Ys) (k ≫ b) fun i P' l l' hl => ?_
    have e₁ : l ≫ k ≫ a = (l ≫ k') ≫ Sigma.ι Ys j := by rw [hk, Category.assoc]; rfl
    have e₂ : l ≫ k ≫ b = l' ≫ Sigma.ι Ys i := hl
    have e₃ := hx j i (l ≫ k') l' (by
      have := congrArg (l ≫ k ≫ ·) hab
      simpa [reassoc_of% e₁, reassoc_of% e₂] using this)
    simpa [reassoc_of% e₁, reassoc_of% e₂] using e₃
  refine ⟨inv m ≫ t, fun j => ?_⟩
  have h3 : g j = Sigma.ι Ys j ≫ q ≫ m := by rw [hm]; simp
  rw [h3]
  simp [ht]

end Covers

end LeanPool.GiraudTheorem
