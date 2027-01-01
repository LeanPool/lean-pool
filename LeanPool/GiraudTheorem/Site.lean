/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GiraudTheorem.Local
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# The site of a separating subcategory

Let `E` be a category satisfying Giraud's axioms and `i : C ⥤ E` a fully faithful functor, with `C`
small, whose image is a separating family. The sieves of `C` whose image in `E` is an epimorphic
family form a topology on `C`, and `E` is equivalent to the category of sheaves of sets on `C`.

## Main definitions

* `giraudTopology`: the topology of the epimorphic families.
* `toSheaf`: the functor which sends `X` to the sheaf `c ↦ Hom(i(c), X)`.
* `giraudEquivalence`: the equivalence of `E` with the category of sheaves on `C`.

## Main results

* `isSheaf_hom`: the presheaf `c ↦ Hom(i(c), X)` is a sheaf.
* `exists_iso_toSheaf`: every sheaf is isomorphic to the image of an object of `E`, the quotient of
  the coproduct of the `i(c)` indexed by its sections by the relation which identifies the sections
  with the same restrictions.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace LeanPool.GiraudTheorem

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] (hE : GiraudAxioms E)
  {C : Type v} [SmallCategory C] (i : C ⥤ E) [i.Full] [i.Faithful]

variable {i} (hi : (ObjectProperty.ofObj i.obj).IsSeparating)

include hi in
omit [HasFiniteLimits E] [i.Full] [i.Faithful] in
/-- Two morphisms are equal if they are so on the morphisms from the objects of `C`. -/
lemma hom_ext_of_isSeparating {X Y : E} {f g : X ⟶ Y}
    (h : ∀ (c : C) (k : i.obj c ⟶ X), k ≫ f = k ≫ g) : f = g :=
  hi f g (ObjectProperty.ofObj_le_iff _ _ |>.2 h)

include hi in
omit [HasFiniteLimits E] [i.Full] [i.Faithful] in
/-- A cover is tested on the morphisms from the objects of `C`. -/
lemma IsCover.ext_gen {κ : Type*} {Ys : κ → E} {X : E} {g : ∀ j, Ys j ⟶ X} (hg : IsCover g)
    {Z T : E} (a : Z ⟶ X) {u v : Z ⟶ T}
    (h : ∀ (c : C) (k : i.obj c ⟶ Z) (j : κ) (k' : i.obj c ⟶ Ys j), k ≫ a = k' ≫ g j →
      k ≫ u = k ≫ v) : u = v :=
  hg a u v fun j P k k' hk => hom_ext_of_isSeparating hi fun c l => by
    rw [← Category.assoc, ← Category.assoc]
    exact h c _ j (l ≫ k') (by rw [Category.assoc, hk, Category.assoc])

variable (i) in
/-- The sieve `S` of `c` is covering if its image in `E` is an epimorphic family. -/
def IsEpiSieve {c : C} (S : Sieve c) : Prop :=
  ∀ (T : E) (u v : i.obj c ⟶ T), (∀ {d : C} (f : d ⟶ c), S f → i.map f ≫ u = i.map f ≫ v) → u = v

omit [i.Full] [i.Faithful] in
include hE in
lemma IsEpiSieve.isCover {c : C} {S : Sieve c} (hS : IsEpiSieve i S) :
    IsCover fun f : (Σ d : C, {f : d ⟶ c // S f}) => i.map f.2.val :=
  hE.cover_of_jointlyEpi _ fun u v h => hS _ u v fun {d} f hf => h ⟨d, f, hf⟩

/-- The topology on `C` whose covering sieves are those whose image in `E` is an epimorphic
family. -/
def giraudTopology : GrothendieckTopology C where
  sieves _ := {S | IsEpiSieve i S}
  top_mem' c := fun T u v h => by simpa using h (𝟙 c) trivial
  pullback_stable' := fun {c d S} f hS => fun T u v h => by
    refine IsCover.ext_gen hi (IsEpiSieve.isCover hE hS) (i.map f) fun c' k j k' hk => ?_
    obtain ⟨g, rfl⟩ := i.map_surjective k
    obtain ⟨g', rfl⟩ := i.map_surjective k'
    refine h g ?_
    have h1 : g ≫ f = g' ≫ j.2.val := i.map_injective (by rw [i.map_comp, i.map_comp, hk])
    change S (g ≫ f)
    rw [h1]
    exact S.downward_closed j.2.property g'
  transitive' := fun {c S} hS R hR => fun T u v h => hS _ u v fun {d} f hf =>
    hR hf _ _ _ fun {e} g hg => by
      rw [← Category.assoc, ← Category.assoc, ← i.map_comp]
      exact h _ hg

lemma mem_giraudTopology {c : C} (S : Sieve c) :
    S ∈ giraudTopology hE hi c ↔ IsEpiSieve i S := Iff.rfl

/-- The presheaf `c ↦ Hom(i(c), X)` is a sheaf. -/
theorem isSheaf_hom (X : E) :
    Presheaf.IsSheaf (giraudTopology hE hi) (i.op ⋙ yoneda.obj X) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro c S hS x hx
  obtain ⟨t, ht⟩ := hE.glue (fun f : (Σ d : C, {f : d ⟶ c // S f}) => i.map f.2.val)
    (fun u v h => hS _ u v fun {d} f hf => h ⟨d, f, hf⟩) (fun f => x f.2.val f.2.property)
    fun j k {P} a b hab => hom_ext_of_isSeparating hi fun e h => by
      obtain ⟨g, hg⟩ := i.map_surjective (h ≫ a)
      obtain ⟨g', hg'⟩ := i.map_surjective (h ≫ b)
      rw [← Category.assoc, ← Category.assoc, ← hg, ← hg']
      exact hx g g' j.2.property k.2.property (i.map_injective (by
        rw [i.map_comp, i.map_comp, hg, hg', Category.assoc, Category.assoc, hab]))
  refine ⟨t, fun d f hf => ht ⟨d, f, hf⟩, fun t' ht' => hS _ _ _ fun {d} f hf => ?_⟩
  exact (ht' f hf).trans (ht ⟨d, f, hf⟩).symm

/-- The functor from `E` to the category of sheaves on `C`. -/
def toSheaf : E ⥤ Sheaf (giraudTopology hE hi) (Type v) where
  obj X := ⟨i.op ⋙ yoneda.obj X, isSheaf_hom hE hi X⟩
  map f := ⟨Functor.whiskerLeft i.op (yoneda.map f)⟩

instance : (toSheaf hE hi).Faithful :=
  ⟨fun {_ _} _ _ h => hom_ext_of_isSeparating hi fun c k =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) h) (op c)) k⟩

instance : (toSheaf hE hi).Full := ⟨fun {X Y} φ => by
  have hφ : ∀ {c d : C} (f : d ⟶ c) (h : i.obj c ⟶ X),
      φ.hom.app (op d) (i.map f ≫ h) = i.map f ≫ φ.hom.app (op c) h := fun f h =>
    NatTrans.naturality_apply φ.hom f.op h
  obtain ⟨t, ht⟩ := hE.glue (fun h : (Σ c : C, (i.obj c ⟶ X)) => h.2)
    (fun u v h => hom_ext_of_isSeparating hi fun c k => h ⟨c, k⟩) (fun h => φ.hom.app (op h.1) h.2)
    fun j k {P} a b hab => hom_ext_of_isSeparating hi fun e h => by
      obtain ⟨g, hg⟩ := i.map_surjective (h ≫ a)
      obtain ⟨g', hg'⟩ := i.map_surjective (h ≫ b)
      have h1 : i.map g ≫ j.2 = i.map g' ≫ k.2 := by
        rw [hg, hg', Category.assoc, Category.assoc, hab]
      have h2 := ((hφ g j.2).symm.trans (congrArg (φ.hom.app (op e)) h1)).trans (hφ g' k.2)
      rw [hg, hg'] at h2
      exact (Category.assoc _ _ _).symm.trans (h2.trans (Category.assoc _ _ _))
  refine ⟨t, ?_⟩
  ext c h
  exact ht ⟨c.unop, h⟩⟩

section EssSurj

omit [HasFiniteLimits E] [i.Full] in
include hE in
/-- Two elements of the coproduct of the `i(c)` indexed by the sections of a presheaf with the same
value give the same section, or have a source with at most one morphism to every object. -/
lemma section_eq (F : Cᵒᵖ ⥤ Type v) {c : Cofan fun j : (Σ c : C, F.obj (op c)) => i.obj j.1}
    (hc : IsColimit c) {e : C} {j k : Σ c : C, F.obj (op c)} (a : e ⟶ j.1) (b : e ⟶ k.1)
    (h : i.map a ≫ c.inj j = i.map b ≫ c.inj k) :
    F.map a.op j.2 = F.map b.op k.2 ∨ ∀ {T : E} (u v : i.obj e ⟶ T), u = v := by
  by_cases hjk : j = k
  · subst hjk
    have := hE.mono_inj c hc j
    rw [i.map_injective ((cancel_mono _).1 h)]
    exact .inl rfl
  · exact .inr fun u v => hE.eq_of_ne hc hjk h u v

omit [HasFiniteLimits E] in
lemma ofPairHom_comp {R A Z Z' : E} {r₁ r₂ : R ⟶ A} (h : Z' ⟶ Z) {u₁ u₂ : Z ⟶ A}
    (hu : Rel.ofPairHom r₁ r₂ Z u₁ u₂) : Rel.ofPairHom r₁ r₂ Z' (h ≫ u₁) (h ≫ u₂) := by
  obtain ⟨t, rfl, rfl⟩ := Rel.ofPairHom_iff.1 hu
  exact Rel.ofPairHom_iff.2 ⟨h ≫ t, Category.assoc _ _ _, Category.assoc _ _ _⟩

omit [i.Full] [i.Faithful] in
include hE in
/-- For a jointly monomorphic pair, the relation is local. -/
lemma ofPairHom_local {R A Z : E} {r₁ r₂ : R ⟶ A}
    (hinj : ∀ {Z : E} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b)
    {u₁ u₂ : Z ⟶ A} (Q : ∀ c : C, (i.obj c ⟶ Z) → Prop)
    (hQ : ∀ {T : E} (u v : Z ⟶ T), (∀ c h, Q c h → h ≫ u = h ≫ v) → u = v)
    (h : ∀ c h, Q c h → Rel.ofPairHom r₁ r₂ _ (h ≫ u₁) (h ≫ u₂)) : Rel.ofPairHom r₁ r₂ _ u₁ u₂ := by
  simp only [Rel.ofPairHom_iff] at h ⊢
  choose t h₁ h₂ using h
  obtain ⟨s, hs⟩ := hE.glue (fun h : (Σ c : C, {h : i.obj c ⟶ Z // Q c h}) => h.2.val)
    (fun u v h => hQ u v fun c k hk => h ⟨c, k, hk⟩) (fun h => t h.1 h.2.val h.2.property)
    fun j k {P} a b hab => hinj _ _
      (by rw [Category.assoc, Category.assoc, h₁, h₁, reassoc_of% hab])
      (by rw [Category.assoc, Category.assoc, h₂, h₂, reassoc_of% hab])
  refine ⟨s, hQ _ _ fun c h hh => ?_, hQ _ _ fun c h hh => ?_⟩
  · rw [← Category.assoc, hs ⟨c, h, hh⟩, h₁]
  · rw [← Category.assoc, hs ⟨c, h, hh⟩, h₂]

variable (P : Cᵒᵖ ⥤ Type v) {cA : Cofan fun j : (Σ c : C, P.obj (op c)) => i.obj j.1}
  (hA : IsColimit cA)

/-- The pairs of sections of a presheaf with the same restrictions to an object. -/
structure SectionRel (P : Cᵒᵖ ⥤ Type v) : Type v where
  /-- The first section. -/
  left : Σ c : C, P.obj (op c)
  /-- The second section. -/
  right : Σ c : C, P.obj (op c)
  /-- The object. -/
  src : C
  /-- The first morphism. -/
  fst : src ⟶ left.1
  /-- The second morphism. -/
  snd : src ⟶ right.1
  /-- The equality of the restrictions. -/
  eq : P.map fst.op left.2 = P.map snd.op right.2

/-- The morphisms to the coproduct which land in one of the summands. -/
def Lands (cA : Cofan fun j : (Σ c : C, P.obj (op c)) => i.obj j.1) {Z : E} (u : Z ⟶ cA.pt) :
    Prop :=
  ∃ (j : Σ c : C, P.obj (op c)) (a : Z ⟶ i.obj j.1), u = a ≫ cA.inj j

omit [HasFiniteLimits E] [i.Full] [i.Faithful] in
lemma Lands.comp {Z Z' : E} {u : Z ⟶ cA.pt} (hu : Lands P cA u) (h : Z' ⟶ Z) :
    Lands P cA (h ≫ u) := by
  obtain ⟨j, a, rfl⟩ := hu
  exact ⟨j, h ≫ a, (Category.assoc _ _ _).symm⟩

include hE hi hA

omit [i.Full] [i.Faithful] in
/-- Locally, a morphism to the coproduct lands in one of the summands. -/
lemma lands_ext {Z : E} (w : Z ⟶ cA.pt) {T : E} (u v : Z ⟶ T)
    (h : ∀ c (h : i.obj c ⟶ Z), Lands P cA (h ≫ w) → h ≫ u = h ≫ v) : u = v := by
  refine hE.decomp_ext hA w fun j P k k' hk => hom_ext_of_isSeparating hi fun c l => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact h c _ ⟨j, l ≫ k', by rw [Category.assoc, hk, Category.assoc]⟩

omit [i.Full] [i.Faithful] in
lemma lands_ext₂ {Z : E} (w w' : Z ⟶ cA.pt) {T : E} (u v : Z ⟶ T)
    (h : ∀ c (h : i.obj c ⟶ Z), Lands P cA (h ≫ w) ∧ Lands P cA (h ≫ w') → h ≫ u = h ≫ v) :
    u = v := by
  refine lands_ext hE hi P hA w u v fun c k hk =>
    lands_ext hE hi P hA (k ≫ w') _ _ fun d l hl => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine h d _ ⟨?_, ?_⟩
  · rw [Category.assoc]
    exact hk.comp P l
  · rwa [Category.assoc]

omit [i.Full] [i.Faithful] in
lemma lands_ext₃ {Z : E} (w w' w'' : Z ⟶ cA.pt) {T : E} (u v : Z ⟶ T)
    (h : ∀ c (h : i.obj c ⟶ Z), (Lands P cA (h ≫ w) ∧ Lands P cA (h ≫ w')) ∧
      Lands P cA (h ≫ w'') → h ≫ u = h ≫ v) : u = v := by
  refine lands_ext₂ hE hi P hA w w' u v fun c k hk =>
    lands_ext hE hi P hA (k ≫ w'') _ _ fun d l hl => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine h d _ ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc]
    exact hk.1.comp P l
  · rw [Category.assoc]
    exact hk.2.comp P l
  · rwa [Category.assoc]

omit hE hi hA [HasFiniteLimits E] in
lemma factor_aux {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ R A : E} {t : Z₁ ⟶ R} {q : Z₂ ⟶ R} {g : Z₃ ⟶ Z₁} {g' : Z₃ ⟶ Z₂}
    {l : Z₄ ⟶ Z₃} {l' : Z₄ ⟶ Z₅} {d : Z₅ ⟶ Z₂} {h : Z₆ ⟶ Z₄} {f : Z₆ ⟶ Z₁} {f' : Z₆ ⟶ Z₅}
    (hf : f = h ≫ l ≫ g) (hf' : f' = h ≫ l') (hg : g ≫ t = g' ≫ q) (hl : l ≫ g' = l' ≫ d)
    (r : R ⟶ A) : f ≫ t ≫ r = f' ≫ d ≫ q ≫ r := by
  rw [hf, hf', Category.assoc, Category.assoc, Category.assoc, reassoc_of% hg, reassoc_of% hl]

/-- The relation on the coproduct of the `i(c)` indexed by the sections of a sheaf, which
identifies the sections with the same restrictions. -/
theorem exists_relation (hP : Presieve.IsSheaf (giraudTopology hE hi) P) :
    ∃ (R : E) (r₁ r₂ : R ⟶ cA.pt),
      (∀ {Z : E} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b) ∧
      ∀ {e : C} {j k : Σ c : C, P.obj (op c)} (a : e ⟶ j.1) (b : e ⟶ k.1),
        Rel.ofPairHom r₁ r₂ _ (i.map a ≫ cA.inj j) (i.map b ≫ cA.inj k) ↔
          P.map a.op j.2 = P.map b.op k.2 := by
  have := hE.hasCoproducts
  let cD : Cofan fun δ : SectionRel P => i.obj δ.src := Cofan.mk (∐ _) (Sigma.ι _)
  have hD : IsColimit cD := coproductIsCoproduct _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : cD.pt ⟶ cA.pt ⨯ cA.pt, ∀ δ : SectionRel P, cD.inj δ ≫ ρ =
      prod.lift (i.map δ.fst ≫ cA.inj δ.left) (i.map δ.snd ≫ cA.inj δ.right) :=
    ⟨Cofan.IsColimit.desc hD _, fun δ => Cofan.IsColimit.fac hD _ δ⟩
  clear_value cD
  obtain ⟨R, q', m, hqm, hm, hq', -⟩ := hE.exists_factor ρ
  have hr₁ : ∀ δ : SectionRel P, cD.inj δ ≫ q' ≫ m ≫ prod.fst = i.map δ.fst ≫ cA.inj δ.left :=
    fun δ => by rw [reassoc_of% hqm, reassoc_of% hρ, prod.lift_fst]
  have hr₂ : ∀ δ : SectionRel P, cD.inj δ ≫ q' ≫ m ≫ prod.snd = i.map δ.snd ≫ cA.inj δ.right :=
    fun δ => by rw [reassoc_of% hqm, reassoc_of% hρ, prod.lift_snd]
  refine ⟨R, m ≫ prod.fst, m ≫ prod.snd, fun {Z} a b h₁ h₂ => ?_, fun {e j k} a b => ⟨?_, ?_⟩⟩
  · rw [← cancel_mono m]
    exact Limits.prod.hom_ext (by simpa using h₁) (by simpa using h₂)
  · intro h
    obtain ⟨t, h₁, h₂⟩ := Rel.ofPairHom_iff.1 h
    let S : Sieve e :=
      { arrows := fun d f => P.map (f ≫ a).op j.2 = P.map (f ≫ b).op k.2
        downward_closed := fun {d d'} f hf g => by
          have := congrArg (P.map g.op) hf
          simpa using this }
    have hS : S ∈ giraudTopology hE hi e := fun T u v h => by
      refine IsCover.ext_gen hi hq' t fun d g _ g' hg => ?_
      refine hE.decomp_ext hD g' fun δ Q l l' hl => hom_ext_of_isSeparating hi fun d' h' => ?_
      obtain ⟨f, hf⟩ := i.map_surjective (h' ≫ l ≫ g)
      obtain ⟨f', hf'⟩ := i.map_surjective (h' ≫ l')
      have hgr : ∀ r : R ⟶ cA.pt, i.map f ≫ t ≫ r = i.map f' ≫ cD.inj δ ≫ q' ≫ r :=
        fun r => factor_aux hf hf' hg hl r
      have e₁ : i.map (f ≫ a) ≫ cA.inj j = i.map (f' ≫ δ.fst) ≫ cA.inj δ.left := by
        rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, ← h₁, hgr, hr₁]
      have e₂ : i.map (f ≫ b) ≫ cA.inj k = i.map (f' ≫ δ.snd) ≫ cA.inj δ.right := by
        rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, ← h₂, hgr, hr₂]
      have : i.map f ≫ u = i.map f ≫ v := by
        rcases section_eq hE P hA _ _ e₁ with h₃ | h₃
        · rcases section_eq hE P hA _ _ e₂ with h₄ | h₄
          · refine h f ?_
            change P.map _ _ = P.map _ _
            rw [h₃, h₄]
            simpa using congrArg (P.map f'.op) δ.eq
          · exact h₄ _ _
        · exact h₃ _ _
      simpa [hf] using this
    refine (hP S hS).isSeparatedFor.ext fun d f hf => ?_
    have h1 : P.map (f ≫ a).op j.2 = P.map (f ≫ b).op k.2 := hf
    simpa using h1
  · intro h
    exact Rel.ofPairHom_iff.2 ⟨cD.inj ⟨j, k, e, a, b, h⟩ ≫ q', by rw [Category.assoc, hr₁],
      by rw [Category.assoc, hr₂]⟩

omit [i.Faithful] in
/-- The relation is an equivalence relation. -/
theorem relation_isEquivalenceRelation {R : E} {r₁ r₂ : R ⟶ cA.pt}
    (hinj : ∀ {Z : E} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b)
    (key : ∀ {e : C} {j k : Σ c : C, P.obj (op c)} (a : e ⟶ j.1) (b : e ⟶ k.1),
      Rel.ofPairHom r₁ r₂ _ (i.map a ≫ cA.inj j) (i.map b ≫ cA.inj k) ↔
        P.map a.op j.2 = P.map b.op k.2) : IsEquivalenceRelation r₁ r₂ := by
  refine isEquivalenceRelation_of_hom hinj (fun y => Rel.ofPairHom_iff.1 ?_)
    (fun a => Rel.ofPairHom_iff.1 ?_) fun a b hab => Rel.ofPairHom_iff.1 ?_
  · refine ofPairHom_local hE hinj (fun c h => Lands P cA (h ≫ y))
      (fun u v h => lands_ext hE hi P hA y u v h) fun c h ⟨j, a, hj⟩ => ?_
    obtain ⟨a, rfl⟩ := i.map_surjective a
    rw [hj]
    exact (key a a).2 rfl
  · refine ofPairHom_local hE hinj
      (fun c h => Lands P cA (h ≫ a ≫ r₁) ∧ Lands P cA (h ≫ a ≫ r₂))
      (fun u v h => lands_ext₂ hE hi P hA _ _ u v h) fun c h ⟨⟨j, x, hj⟩, ⟨k, y, hk⟩⟩ => ?_
    obtain ⟨x, rfl⟩ := i.map_surjective x
    obtain ⟨y, rfl⟩ := i.map_surjective y
    rw [hj, hk]
    refine (key y x).2 ((key x y).1 ?_).symm
    rw [← hj, ← hk]
    exact ofPairHom_comp h (Rel.ofPairHom_iff.2 ⟨a, rfl, rfl⟩)
  · refine ofPairHom_local hE hinj
      (fun c h => (Lands P cA (h ≫ a ≫ r₁) ∧ Lands P cA (h ≫ a ≫ r₂)) ∧ Lands P cA (h ≫ b ≫ r₂))
      (fun u v h => lands_ext₃ hE hi P hA _ _ _ u v h)
      fun c h ⟨⟨⟨j, x, hj⟩, ⟨k, y, hk⟩⟩, ⟨l, z, hl⟩⟩ => ?_
    obtain ⟨x, rfl⟩ := i.map_surjective x
    obtain ⟨y, rfl⟩ := i.map_surjective y
    obtain ⟨z, rfl⟩ := i.map_surjective z
    rw [hj, hl]
    refine (key x z).2 (((key x y).1 ?_).trans ((key y z).1 ?_))
    · rw [← hj, ← hk]
      exact ofPairHom_comp h (Rel.ofPairHom_iff.2 ⟨a, rfl, rfl⟩)
    · rw [← hl, ← hk, hab]
      exact ofPairHom_comp h (Rel.ofPairHom_iff.2 ⟨b, rfl, rfl⟩)

omit hA

/-- Every sheaf on `C` is isomorphic to the image of an object of `E`: the quotient of the
coproduct of the `i(c)` indexed by its sections. -/
theorem exists_iso_toSheaf (F : Sheaf (giraudTopology hE hi) (Type v)) :
    ∃ X : E, Nonempty (F ≅ (toSheaf hE hi).obj X) := by
  have := hE.hasCoproducts
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
  let P : Cᵒᵖ ⥤ Type v := F.obj
  let cA : Cofan fun j : (Σ c : C, P.obj (op c)) => i.obj j.1 := Cofan.mk (∐ _) (Sigma.ι _)
  have hA : IsColimit cA := coproductIsCoproduct _
  clear_value cA
  obtain ⟨R, r₁, r₂, hinj, key⟩ := exists_relation hE hi P hA hF
  have hrel := relation_isEquivalenceRelation hE hi P hA hinj key
  obtain ⟨q, -, hk, hcov⟩ := hE.exists_quotient hrel
  have hq_iff : ∀ {Z : E} (u v : Z ⟶ cA.pt), u ≫ q.π = v ≫ q.π ↔ Rel.ofPairHom r₁ r₂ _ u v := by
    intro Z u v
    refine Iff.trans ⟨fun h => ⟨hk.lift u v h, hk.lift_fst _ _ _, hk.lift_snd _ _ _⟩, ?_⟩
      Rel.ofPairHom_iff.symm
    rintro ⟨t, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, q.condition]
  let θ (c : C) (s : P.obj (op c)) : i.obj c ⟶ q.pt := cA.inj ⟨c, s⟩ ≫ q.π
  have hθ : ∀ {c d : C} (f : d ⟶ c) (s : P.obj (op c)),
      θ d (P.map f.op s) = i.map f ≫ θ c s := by
    intro c d f s
    have h := (key (𝟙 d) f (j := ⟨d, P.map f.op s⟩) (k := ⟨c, s⟩)).2 (by simp)
    rw [i.map_id, Category.id_comp, ← hq_iff, Category.assoc] at h
    exact h
  have hθi : ∀ {c : C} (s s' : P.obj (op c)), θ c s = θ c s' → s = s' := by
    intro c s s' h
    have h1 := (key (𝟙 c) (𝟙 c) (j := ⟨c, s⟩) (k := ⟨c, s'⟩)).1 (by
      rw [i.map_id, Category.id_comp, Category.id_comp, ← hq_iff]
      exact h)
    simpa using h1
  have hθs : ∀ {c : C} (x : i.obj c ⟶ q.pt), ∃ s, θ c s = x := by
    intro c x
    let S : Sieve c :=
      { arrows := fun d f => ∃ s, θ d s = i.map f ≫ x
        downward_closed := by
          rintro d d' f ⟨s, hs⟩ g
          exact ⟨P.map g.op s, by rw [hθ, hs, i.map_comp, Category.assoc]⟩ }
    have hS : S ∈ giraudTopology hE hi c := fun T u v h => by
      refine IsCover.ext_gen hi hcov x fun d g _ g' hg => ?_
      refine hE.decomp_ext hA g' fun j Q l l' hl => hom_ext_of_isSeparating hi fun d' h' => ?_
      obtain ⟨f, hf⟩ := i.map_surjective (h' ≫ l ≫ g)
      obtain ⟨f', hf'⟩ := i.map_surjective (h' ≫ l')
      have : i.map f ≫ u = i.map f ≫ v := by
        refine h f ⟨P.map f'.op j.2, ?_⟩
        rw [hθ]
        have h1 := factor_aux hf hf' hg hl (𝟙 _)
        simpa using h1.symm
      simpa [hf] using this
    choose s hs using fun (d : C) (f : d ⟶ c) (hf : S f) => hf
    obtain ⟨t, ht, -⟩ := hF S hS (fun d f hf => s d f hf)
      (fun d₁ d₂ e g₁ g₂ f₁ f₂ h₁ h₂ h => hθi _ _ (by
        rw [hθ, hθ, hs, hs, ← Category.assoc, ← Category.assoc, ← i.map_comp, ← i.map_comp, h]))
    refine ⟨t, hS _ _ _ fun {d} f hf => ?_⟩
    rw [← hθ, ← hs d f hf]
    exact congrArg (θ d) (ht f hf)
  let φ : F ⟶ (toSheaf hE hi).obj q.pt :=
    ⟨{ app := fun c => ↾fun s => θ c.unop s
       naturality := fun c d f => by
        ext s
        exact hθ f.unop s }⟩
  have h1 : ∀ c, IsIso (φ.hom.app c) := fun c =>
    (isIso_iff_bijective _).2 ⟨fun s s' h => hθi s s' h, fun x => hθs x⟩
  have h2 : IsIso φ.hom := NatIso.isIso_of_isIso_app _
  have h3 : IsIso φ := (isIso_iff_of_reflects_iso φ (sheafToPresheaf _ _)).1 h2
  exact ⟨q.pt, ⟨asIso φ⟩⟩

end EssSurj

instance : (toSheaf hE hi).IsEquivalence where
  essSurj := ⟨fun F => by
    obtain ⟨X, ⟨e⟩⟩ := exists_iso_toSheaf hE hi F
    exact ⟨X, ⟨e.symm⟩⟩⟩

/-- Every category satisfying Giraud's axioms is equivalent to the category of the sheaves on any
small separating full subcategory `C`, for the topology of the epimorphic families. -/
noncomputable def giraudEquivalence : E ≌ Sheaf (giraudTopology hE hi) (Type v) :=
  (toSheaf hE hi).asEquivalence

end LeanPool.GiraudTheorem
