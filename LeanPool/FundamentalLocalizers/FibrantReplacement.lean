/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FundamentalLocalizers.Adjunction
public import LeanPool.FundamentalLocalizers.LocalizedEquivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Fibrant replacement in a category with weak equivalences and fibrations

Let `E` be a category with a terminal object and binary products (for Grothendieck, `E` is
`Cat/S`), with classes `W` (weak equivalences) and `Fib` (fibrations) of morphisms, `Fib` stable
under composition and base change. The fibrant objects are those whose map to the terminal object
is in `Fib` (`Fibrant`). This setting is weaker than a model category: there are no
cofibrations, and only factorizations of maps as a map in `W` followed by a map in `Fib`.

* `map_eq_of_llp`, `exists_lift_and_map_eq`: lifts against fibrant objects along maps with the
  left lifting property with respect to `Fib` exist and are unique in the localization of the
  fibrant objects.
* `fibrantObjects_localization_equivalence`: if every map factors as a map in `W` with the left
  lifting property with respect to `Fib` followed by a map in `Fib`, and `W` has two out of
  three, the inclusion of the fibrant objects induces an equivalence of the localized categories,
  whose quasi-inverse is induced by a fibrant replacement functor.
* `localization_equivalence_of_replacement`: given instead a replacement functor `C` with values in
  the fibrant objects and `i : 𝟭 ⟶ C` in `W`, every full subcategory containing the fibrant
  objects has the same localization (an instance of the « emballage » theorem).
* `rhoAdjunctionOfFibrant`, `cBar_fullyFaithful_of_fibrant`, `bijective_rho_map_of_fibrant`: for a
  coarser class `W₀ ≤ W` agreeing with `W` on maps of fibrant objects, the localization functor
  `E[W₀⁻¹] ⥤ E[W⁻¹]` has a fully faithful right adjoint, and is bijective on maps with fibrant
  target.
* `BaseChangeCube.mem`: if `W` is stable under base change along fibrations, the base change of a
  weak equivalence between fibrations over `S` along any map `S' ⟶ S` is a weak equivalence.

For `E = Cat/S` with `W` the `W`-equivalences over `S`, these describe the localization of the
categories over a base by its fibrant objects. Compare Brown's categories of fibrant objects
(K. S. Brown, *Abstract homotopy theory and generalized sheaf cohomology*, Trans. AMS 186
(1973)), and Mathlib's `HomotopicalAlgebra.FibrantObject` for model categories, which needs a
full model structure.
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory Limits

variable {E : Type*} [Category E] [HasTerminal E]

/-- The fibrant objects: those whose map to the terminal object is in `Fib`. -/
def Fibrant (Fib : MorphismProperty E) : ObjectProperty E := fun X => Fib (terminal.from X)

variable {Fib W : MorphismProperty E}

lemma fibrant_prod [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] {X Y : E}
    [HasBinaryProduct X Y] (hX : Fibrant Fib X) (hY : Fibrant Fib Y) :
    Fibrant Fib (X ⨯ Y) := by
  have h : Fib (prod.snd : X ⨯ Y ⟶ Y) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasBinaryProduct' X Y) hX
  have e : terminal.from (X ⨯ Y) = prod.snd ≫ terminal.from Y := terminal.hom_ext _ _
  unfold Fibrant
  rw [e]
  exact Fib.comp_mem _ _ h hY

lemma fibrant_of_fib [Fib.IsStableUnderComposition] {X Y : E} (f : X ⟶ Y) (hf : Fib f)
    (hY : Fibrant Fib Y) : Fibrant Fib X := by
  have e : terminal.from X = f ≫ terminal.from Y := terminal.hom_ext _ _
  unfold Fibrant
  rw [e]
  exact Fib.comp_mem _ _ hf hY

variable {D : Type*} [Category D] (L : (Fibrant Fib).FullSubcategory ⥤ D)
  [L.IsLocalization (W.inverseImage (Fibrant Fib).ι)]

/-- **Uniqueness of lifts up to `W`.** Let `i : X ⟶ C` have the left lifting property with respect
to `Fib`, and `u₁, u₂ : C ⟶ C'` be maps of fibrant objects with `i ≫ u₁ = i ≫ u₂`. Then `u₁` and
`u₂` agree in the localization of the fibrant objects by `W`. The proof factors the diagonal of
`C'` as a map in `W` followed by a map in `Fib` (a path object) and lifts against it. -/
theorem map_eq_of_llp [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
    [HasBinaryProducts E]
    (hfact : ∀ {X Y : E} (f : X ⟶ Y), ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q)
    {X : E} {C C' : (Fibrant Fib).FullSubcategory} (i : X ⟶ C.obj) (hi : Fib.llp i)
    (u₁ u₂ : C ⟶ C') (h : i ≫ u₁.hom = i ≫ u₂.hom) : L.map u₁ = L.map u₂ := by
  obtain ⟨Z, j, δ, hjδ, hj, hδ⟩ := hfact (diag C'.obj)
  have hZ : Fibrant Fib Z := fibrant_of_fib δ hδ (fibrant_prod C'.property C'.property)
  let Z' : (Fibrant Fib).FullSubcategory := ⟨Z, hZ⟩
  have sq : CommSq ((i ≫ u₁.hom) ≫ j) i δ (prod.lift u₁.hom u₂.hom) := ⟨by
    rw [Category.assoc, hjδ]
    ext
    · simp
    · simp [h]⟩
  have := hi δ hδ
  let ub := sq.lift
  have hub : ub ≫ δ = prod.lift u₁.hom u₂.hom := sq.fac_right
  let jj : C' ⟶ Z' := ObjectProperty.homMk j
  let p₁ : Z' ⟶ C' := ObjectProperty.homMk (δ ≫ prod.fst)
  let p₂ : Z' ⟶ C' := ObjectProperty.homMk (δ ≫ prod.snd)
  have : IsIso (L.map jj) := Localization.inverts L (W.inverseImage (Fibrant Fib).ι) jj hj
  have hp : L.map p₁ = L.map p₂ := by
    rw [← cancel_epi (L.map jj), ← L.map_comp, ← L.map_comp]
    congr 1
    ext
    change j ≫ δ ≫ prod.fst = j ≫ δ ≫ prod.snd
    rw [← Category.assoc, ← Category.assoc, hjδ]
    simp
  have e₁ : u₁ = (ObjectProperty.homMk ub : C ⟶ Z') ≫ p₁ := by
    ext
    change u₁.hom = ub ≫ δ ≫ prod.fst
    rw [← Category.assoc, hub, prod.lift_fst]
  have e₂ : u₂ = (ObjectProperty.homMk ub : C ⟶ Z') ≫ p₂ := by
    ext
    change u₂.hom = ub ≫ δ ≫ prod.snd
    rw [← Category.assoc, hub, prod.lift_snd]
  rw [e₁, e₂, L.map_comp, L.map_comp, hp]

/-- For `u : X ⟶ X'`, `i : X ⟶ C` with the left lifting property with respect to `Fib`, and
`i' : X' ⟶ C'` with `C'` fibrant, there is `v : C ⟶ C'` with `i ≫ v = u ≫ i'`, and for `C`
fibrant its class in the localization of the fibrant objects does not depend on the choice. -/
theorem exists_lift_and_map_eq [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
    [HasBinaryProducts E]
    (hfact : ∀ {X Y : E} (f : X ⟶ Y), ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q)
    {X X' : E} {C C' : (Fibrant Fib).FullSubcategory} (u : X ⟶ X') (i : X ⟶ C.obj)
    (hi : Fib.llp i) (i' : X' ⟶ C'.obj) :
    (∃ v : C.obj ⟶ C'.obj, i ≫ v = u ≫ i') ∧
      ∀ v₁ v₂ : C ⟶ C', i ≫ v₁.hom = u ≫ i' → i ≫ v₂.hom = u ≫ i' → L.map v₁ = L.map v₂ := by
  refine ⟨?_, fun v₁ v₂ h₁ h₂ => map_eq_of_llp L hfact i hi v₁ v₂ (h₁.trans h₂.symm)⟩
  have sq : CommSq (u ≫ i') i (terminal.from C'.obj) (terminal.from C.obj) :=
    ⟨terminal.hom_ext _ _⟩
  have := hi _ C'.property
  exact ⟨sq.lift, sq.fac_left⟩

/-! ### Fibrant replacement -/

section FibrantReplacement

variable [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E]
  (hB : ∀ {X Y : E} (f : X ⟶ Y),
    ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ Fib.llp j ∧ W j ∧ Fib q)

/-- The fibrant replacement `R(X)`: the middle object of a chosen factorization
`X ⟶ R(X) ⟶ ⊤_ E`. -/
noncomputable def repl (X : E) : E := (hB (terminal.from X)).choose

/-- The map `X ⟶ R(X)`, in `W`, with the left lifting property with respect to `Fib`. -/
noncomputable def toRepl (X : E) : X ⟶ repl hB X := (hB (terminal.from X)).choose_spec.choose

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma toRepl_llp (X : E) : Fib.llp (toRepl hB X) :=
  (hB (terminal.from X)).choose_spec.choose_spec.choose_spec.2.1

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma toRepl_mem (X : E) : W (toRepl hB X) :=
  (hB (terminal.from X)).choose_spec.choose_spec.choose_spec.2.2.1

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma fibrant_repl (X : E) : Fibrant Fib (repl hB X) := by
  have h := (hB (terminal.from X)).choose_spec.choose_spec.choose_spec.2.2.2
  have e : terminal.from (repl hB X) = (hB (terminal.from X)).choose_spec.choose_spec.choose :=
    terminal.hom_ext _ _
  unfold Fibrant
  rw [e]
  exact h

/-- The fibrant replacement of `X`, as a fibrant object. -/
noncomputable abbrev replObj (X : E) : (Fibrant Fib).FullSubcategory :=
  ⟨repl hB X, fibrant_repl hB X⟩

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma exists_replMap {X Y : E} (u : X ⟶ Y) :
    ∃ v : repl hB X ⟶ repl hB Y, toRepl hB X ≫ v = u ≫ toRepl hB Y := by
  have sq : CommSq (u ≫ toRepl hB Y) (toRepl hB X) (terminal.from (repl hB Y))
      (terminal.from (repl hB X)) := ⟨terminal.hom_ext _ _⟩
  have := toRepl_llp hB X _ (fibrant_repl hB Y)
  exact ⟨sq.lift, sq.fac_left⟩

/-- A chosen map `R(X) ⟶ R(Y)` of fibrant replacements lifting `u : X ⟶ Y`. -/
noncomputable def replMap {X Y : E} (u : X ⟶ Y) : repl hB X ⟶ repl hB Y :=
  (exists_replMap hB u).choose

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
@[reassoc]
lemma replMap_spec {X Y : E} (u : X ⟶ Y) : toRepl hB X ≫ replMap hB u = u ≫ toRepl hB Y :=
  (exists_replMap hB u).choose_spec

include hB in
omit [HasTerminal E] [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
  [HasBinaryProducts E] in
lemma factorization_of_llp {X Y : E} (f : X ⟶ Y) :
    ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q :=
  let ⟨Z, j, q, h₁, _, h₃, h₄⟩ := hB f
  ⟨Z, j, q, h₁, h₃, h₄⟩

/-- The fibrant replacement functor `E ⥤ D` to the localization of the fibrant objects:
`X ↦ R(X)`, and `u` to the class of a lift, which does not depend on the choice
(`map_eq_of_llp`). -/
noncomputable def replFunctor : E ⥤ D where
  obj X := L.obj (replObj hB X)
  map u := L.map (ObjectProperty.homMk (replMap hB u))
  map_id X := by
    rw [← L.map_id]
    refine map_eq_of_llp L (fun f => factorization_of_llp hB f) (toRepl hB X) (toRepl_llp hB X)
      _ _ ?_
    change toRepl hB X ≫ replMap hB (𝟙 X) = toRepl hB X ≫ 𝟙 _
    rw [replMap_spec, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} u u' := by
    rw [← L.map_comp]
    refine map_eq_of_llp L (fun f => factorization_of_llp hB f) (toRepl hB X) (toRepl_llp hB X)
      _ _ ?_
    change toRepl hB X ≫ replMap hB (u ≫ u') = toRepl hB X ≫ replMap hB u ≫ replMap hB u'
    rw [replMap_spec, replMap_spec_assoc, replMap_spec, Category.assoc]

variable [W.HasTwoOutOfThreeProperty]

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma replMap_mem {X Y : E} (u : X ⟶ Y) (hu : W u) :
    W (replMap hB u) := by
  have h : W (toRepl hB X ≫ replMap hB u) := by
    rw [replMap_spec]
    exact W.comp_mem _ _ hu (toRepl_mem hB Y)
  exact W.of_precomp _ _ (toRepl_mem hB X) h

lemma replFunctor_inverts : W.IsInvertedBy (replFunctor L hB) := fun _ _ u hu =>
  Localization.inverts L (W.inverseImage (Fibrant Fib).ι) _ (replMap_mem hB u hu)

variable {D' : Type*} [Category D'] (L' : E ⥤ D') [L'.IsLocalization W]

/-- The functor `E[W⁻¹] ⥤ D` induced by the fibrant replacement functor. -/
noncomputable def replLoc : D' ⥤ D :=
  Localization.lift (replFunctor L hB) (replFunctor_inverts L hB) L'

noncomputable instance : Localization.Lifting L' W (replFunctor L hB) (replLoc L hB L') :=
  Localization.liftingLift _ _ _

/-- The functor `D ⥤ E[W⁻¹]` induced by the inclusion of the fibrant objects. -/
noncomputable def inclusionLoc : D ⥤ D' :=
  Localization.lift ((Fibrant Fib).ι ⋙ L')
    (show (W.inverseImage (Fibrant Fib).ι).IsInvertedBy _ from
      fun _ _ _ hf => Localization.inverts L' W _ hf) L

noncomputable instance : Localization.Lifting L (W.inverseImage (Fibrant Fib).ι)
    ((Fibrant Fib).ι ⋙ L') (inclusionLoc (W := W) L L') :=
  Localization.liftingLift _ _ _

/-- The fibrant replacement functor followed by the inclusion is isomorphic to `L'`. -/
noncomputable def replCompInclusionIso : replFunctor L hB ⋙ inclusionLoc (W := W) L L' ≅ L' :=
  NatIso.ofComponents (fun X =>
    (Localization.Lifting.iso L (W.inverseImage (Fibrant Fib).ι) ((Fibrant Fib).ι ⋙ L')
      (inclusionLoc (W := W) L L')).app (replObj hB X) ≪≫
      (Localization.isoOfHom L' W (toRepl hB X) (toRepl_mem hB X)).symm) (fun {X Y} u => by
    let e := Localization.Lifting.iso L (W.inverseImage (Fibrant Fib).ι)
      ((Fibrant Fib).ι ⋙ L') (inclusionLoc (W := W) L L')
    let h : replObj hB X ⟶ replObj hB Y := ObjectProperty.homMk (replMap hB u)
    have nat : (inclusionLoc (W := W) L L').map (L.map h) ≫ e.hom.app (replObj hB Y) =
        e.hom.app (replObj hB X) ≫ L'.map (replMap hB u) := e.hom.naturality h
    change (inclusionLoc (W := W) L L').map (L.map h) ≫ e.hom.app (replObj hB Y) ≫
        (Localization.isoOfHom L' W (toRepl hB Y) (toRepl_mem hB Y)).inv =
      (e.hom.app (replObj hB X) ≫
        (Localization.isoOfHom L' W (toRepl hB X) (toRepl_mem hB X)).inv) ≫
        L'.map u
    rw [reassoc_of% nat, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Localization.isoOfHom_hom,
      Localization.isoOfHom_hom, ← L'.map_comp, ← L'.map_comp, replMap_spec])

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E]
  [W.HasTwoOutOfThreeProperty] in
lemma toRepl_mem' (X : (Fibrant Fib).FullSubcategory) :
    W.inverseImage (Fibrant Fib).ι
      (ObjectProperty.homMk (toRepl hB X.obj) : X ⟶ replObj hB X.obj) :=
  toRepl_mem hB X.obj

/-- The fibrant replacement functor, restricted to the fibrant objects, is isomorphic to `L`. -/
noncomputable def inclusionCompReplIso : (Fibrant Fib).ι ⋙ replFunctor L hB ≅ L :=
  NatIso.ofComponents (fun X =>
    (Localization.isoOfHom L (W.inverseImage (Fibrant Fib).ι)
      (ObjectProperty.homMk (toRepl hB X.obj) : X ⟶ replObj hB X.obj) (toRepl_mem' hB X)).symm)
    (fun {X Y} u => by
      change L.map (ObjectProperty.homMk (replMap hB u.hom) :
          replObj hB X.obj ⟶ replObj hB Y.obj) ≫
          (Localization.isoOfHom L (W.inverseImage (Fibrant Fib).ι)
            (ObjectProperty.homMk (toRepl hB Y.obj) : Y ⟶ replObj hB Y.obj)
            (toRepl_mem' hB Y)).inv =
        (Localization.isoOfHom L (W.inverseImage (Fibrant Fib).ι)
          (ObjectProperty.homMk (toRepl hB X.obj) : X ⟶ replObj hB X.obj) (toRepl_mem' hB X)).inv ≫
          L.map u
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Localization.isoOfHom_hom,
        Localization.isoOfHom_hom, ← L.map_comp, ← L.map_comp]
      congr 1
      ext
      exact replMap_spec hB u.hom)

/-- **Fibrant replacement.** If every morphism factors as a map in `W` with the left lifting
property with respect to `Fib` followed by a map in `Fib`, and `Fib` is stable under composition
and base change, the inclusion of the fibrant objects induces an equivalence of the localized
categories, with quasi-inverse induced by the fibrant replacement. -/
theorem fibrantObjects_localization_equivalence :
    Nonempty (inclusionLoc (W := W) L L' ⋙ replLoc L hB L' ≅ 𝟭 D) ∧
      Nonempty (replLoc L hB L' ⋙ inclusionLoc (W := W) L L' ≅ 𝟭 D') := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · have e : L ⋙ inclusionLoc (W := W) L L' ⋙ replLoc L hB L' ≅ L :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Localization.Lifting.iso L (W.inverseImage (Fibrant Fib).ι)
          ((Fibrant Fib).ι ⋙ L') (inclusionLoc (W := W) L L')) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (Fibrant Fib).ι
          (Localization.Lifting.iso L' W (replFunctor L hB) (replLoc L hB L')) ≪≫
        inclusionCompReplIso L hB
    exact Localization.liftNatIso L (W.inverseImage (Fibrant Fib).ι) _ L _ _ e
  · have e : replFunctor L hB ⋙ inclusionLoc (W := W) L L' ≅ L' := replCompInclusionIso L hB L'
    exact Localization.liftNatIso L' W _ L' _ _ e

end FibrantReplacement

/-! ### A replacement functor -/

section Replacement

variable [W.HasTwoOutOfThreeProperty] {C : E ⥤ E} (i : 𝟭 E ⟶ C) (hi : ∀ X, W (i.app X))

omit [HasTerminal E] in
include hi in
/-- `C` sends `W` into `W` (two out of three, `i` being in `W`). -/
lemma map_mem_of_two_out_of_three ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) : W (C.map f) := by
  have h : W (i.app X ≫ C.map f) := by
    rw [← i.naturality f]
    exact W.comp_mem _ _ hf (hi Y)
  exact W.of_precomp _ _ (hi X) h

/-- For a functor `C : E ⥤ E` with values in the fibrant objects and `i : 𝟭 ⟶ C` with
components in `W`, and a full subcategory `F` containing the fibrant objects, the inclusion
`F ⥤ E` induces an equivalence of the localized categories, with quasi-inverse induced by
`C`. -/
theorem localization_equivalence_of_replacement {D' : Type*} [Category D'] (F : ObjectProperty E)
    (hC : ∀ X, Fibrant Fib (C.obj X)) (hF : ∀ X, Fibrant Fib X → F X) (L' : E ⥤ D)
    [L'.IsLocalization W] (LF : F.FullSubcategory ⥤ D') [LF.IsLocalization (W.inverseImage F.ι)] :
    Nonempty ((LocalizerMorphism.fullSubcategoryInclusion W F).localizedFunctor LF L' ⋙
        (LocalizerMorphism.liftToFullSubcategory F C (fun X => hF _ (hC X))
          (map_mem_of_two_out_of_three i hi)).localizedFunctor
          L' LF ≅ 𝟭 D') ∧
      Nonempty ((LocalizerMorphism.liftToFullSubcategory F C (fun X => hF _ (hC X))
          (map_mem_of_two_out_of_three i hi)).localizedFunctor L' LF ⋙
            (LocalizerMorphism.fullSubcategoryInclusion W F).localizedFunctor LF L' ≅ 𝟭 D) :=
  emballage F C _ _ (Or.inr ⟨i, hi⟩) L' LF

variable {W₀ : MorphismProperty E} (hW₀ : W₀ ≤ W)
  (h3 : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), Fibrant Fib X → Fibrant Fib Y → W f → W₀ f)
  (hC : ∀ X, Fibrant Fib (C.obj X))

include hi h3 hC in
/-- `C` sends `W` into `W₀` when `W₀` and `W` agree on maps of fibrant objects. -/
lemma map_mem_W₀ ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) : W₀ (C.map f) :=
  h3 _ (hC X) (hC Y) (map_mem_of_two_out_of_three i hi f hf)

variable {D₀ : Type*} [Category D₀] (L₀ : E ⥤ D₀) [L₀.IsLocalization W₀] (L' : E ⥤ D)
  [L'.IsLocalization W]

/-- For classes `W₀ ≤ W` agreeing on maps between fibrant objects, a replacement `C` with values
in the fibrant objects and a common retraction `r` of `i_{C(X)}` and `C(i_X)`, the functor
`E[W₀⁻¹] ⥤ E[W⁻¹]` is left adjoint to the functor induced by `C`. -/
noncomputable def rhoAdjunctionOfFibrant (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    rho hW₀ L₀ L' ⊣ cBar L₀ L' (map_mem_W₀ i hi h3 hC) :=
  rhoAdjunction hW₀ L₀ L' _ i hi r hr₁ hr₂

include hW₀ in
/-- Under the hypotheses of `rhoAdjunctionOfFibrant`, the right adjoint is fully faithful. -/
theorem cBar_fullyFaithful_of_fibrant (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    Nonempty (cBar L₀ L' (map_mem_W₀ i hi h3 hC)).FullyFaithful :=
  cBar_fullyFaithful hW₀ L₀ L' _ i hi r hr₁ hr₂

include hi h3 hC in
/-- Under the hypotheses of `rhoAdjunctionOfFibrant`, for `Y` fibrant, `E[W₀⁻¹] ⥤ E[W⁻¹]`
induces a bijection `Hom(X, Y) ≃ Hom(X, Y)`. -/
theorem bijective_rho_map_of_fibrant (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _)
    (X : E) {Y : E} (hY : Fibrant Fib Y) :
    Function.Bijective ((rho hW₀ L₀ L').map : (L₀.obj X ⟶ L₀.obj Y) → _) := by
  let adj := rhoAdjunctionOfFibrant i hi hW₀ h3 hC L₀ L' r hr₁ hr₂
  have hu : adj.unit.app (L₀.obj Y) = (rhoUnit hW₀ L₀ L' _ i).app (L₀.obj Y) := rfl
  have : IsIso (L₀.map (i.app Y)) := Localization.inverts L₀ W₀ _ (h3 _ hY (hC Y) (hi Y))
  have : IsIso (adj.unit.app (L₀.obj Y)) := by
    rw [hu, rhoUnit_app]
    infer_instance
  have key : ∀ g : L₀.obj X ⟶ L₀.obj Y, (rho hW₀ L₀ L').map g =
      (adj.homEquiv _ _).symm (g ≫ adj.unit.app (L₀.obj Y)) := fun g => by
    rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  refine ⟨fun g₁ g₂ h => ?_, fun g => ?_⟩
  · rw [key, key] at h
    exact (cancel_mono _).1 ((adj.homEquiv _ _).symm.injective h)
  · refine ⟨adj.homEquiv _ _ g ≫ inv (adj.unit.app (L₀.obj Y)), ?_⟩
    rw [key, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply]

end Replacement

/-! ### Base change of weak equivalences between fibrations -/

section BaseChange

variable {M : Type*} [Category M] {W Fib : MorphismProperty M}

/-- A map `f : X ⟶ Y` over `S` and its base change `X' ⟶ Y'` over `S'` along `g : S' ⟶ S`, the
faces `X' ⟶ X` and `Y' ⟶ Y` being cartesian. -/
structure BaseChangeCube {X Y S S' : M} (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (g : S' ⟶ S) where
  /-- `X_{S'}`. -/
  X' : M
  /-- `Y_{S'}`. -/
  Y' : M
  /-- `X_{S'} → X`. -/
  qX : X' ⟶ X
  /-- `X_{S'} → S'`. -/
  pX : X' ⟶ S'
  /-- `Y_{S'} → Y`. -/
  qY : Y' ⟶ Y
  /-- `Y_{S'} → S'`. -/
  pY : Y' ⟶ S'
  /-- `f_{S'}`. -/
  f' : X' ⟶ Y'
  isPullbackX : IsPullback qX pX p g
  isPullbackY : IsPullback qY pY q g
  wX : f' ≫ qY = qX ≫ f
  wS : f' ≫ pY = pX

variable {X Y S S' : M} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} {g : S' ⟶ S}

/-- The base change of `f` along a map `g ∈ Fib` is in `W`. -/
lemma BaseChangeCube.mem_of_fib [Fib.IsStableUnderBaseChange]
    (hR : ∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
      IsPullback fst snd f g → Fib f → W g → W fst)
    (hf : f ≫ q = p) (hW : W f) (c : BaseChangeCube p q f g) (hg : Fib g) : W c.f' := by
  have sq : IsPullback c.f' c.qX c.qY f := by
    refine IsPullback.of_right (h₁₂ := c.pY) (h₂₂ := q) (v₁₃ := g) ?_ c.wX c.isPullbackY.flip
    rw [c.wS, hf]
    exact c.isPullbackX.flip
  have hqY : Fib c.qY := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    c.isPullbackY.flip hg
  exact hR sq hqY hW

/-- The base change of `f` between fibrations along a map `g ∈ W` is in `W`. -/
lemma BaseChangeCube.mem_of_W [W.IsStableUnderComposition] [W.HasOfPostcompProperty W]
    (hR : ∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
      IsPullback fst snd f g → Fib f → W g → W fst)
    (hp : Fib p) (hq : Fib q) (hW : W f) (c : BaseChangeCube p q f g) (hg : W g) : W c.f' := by
  have hqX : W c.qX := hR c.isPullbackX hp hg
  have hqY : W c.qY := hR c.isPullbackY hq hg
  have h : W (c.f' ≫ c.qY) := by
    rw [c.wX]
    exact W.comp_mem _ _ hqX hW
  exact W.of_postcomp _ _ hqY h

/-- **Base change of weak equivalences.** If `W` is stable under base change along maps of `Fib`
(right properness), every morphism factors as a map in `W` followed by a map in `Fib`, and
`p, q ∈ Fib`, then for `f : X ⟶ Y` over `S` in `W`, every base change of `f` along a map
`S' ⟶ S` is in `W`. -/
theorem BaseChangeCube.mem [HasPullbacks M] [W.IsStableUnderComposition] [W.HasOfPostcompProperty W]
    [Fib.IsStableUnderBaseChange]
    (hfact : ∀ {X Y : M} (f : X ⟶ Y), ∃ (Z : M) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q)
    (hR : ∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
      IsPullback fst snd f g → Fib f → W g → W fst)
    (hp : Fib p) (hq : Fib q) (hf : f ≫ q = p) (hW : W f) (c : BaseChangeCube p q f g) :
    W c.f' := by
  obtain ⟨Sb, j, gb, hjg, hj, hgb⟩ := hfact g
  have tX := IsPullback.of_hasPullback p gb
  have tY := IsPullback.of_hasPullback q gb
  let fb : pullback p gb ⟶ pullback q gb :=
    pullback.lift (pullback.fst p gb ≫ f) (pullback.snd p gb)
      (by rw [Category.assoc, hf, pullback.condition])
  let cb : BaseChangeCube p q f gb :=
    { X' := pullback p gb, Y' := pullback q gb, qX := pullback.fst p gb, pX := pullback.snd p gb
      qY := pullback.fst q gb, pY := pullback.snd q gb, f' := fb, isPullbackX := tX
      isPullbackY := tY, wX := pullback.lift_fst _ _ _, wS := pullback.lift_snd _ _ _ }
  have hfb : W fb := cb.mem_of_fib hR hf hW hgb
  have sX : IsPullback c.qX c.pX p (j ≫ gb) := by
    rw [hjg]
    exact c.isPullbackX
  have sY : IsPullback c.qY c.pY q (j ≫ gb) := by
    rw [hjg]
    exact c.isPullbackY
  let c' : BaseChangeCube (pullback.snd p gb) (pullback.snd q gb) fb j :=
    { X' := c.X', Y' := c.Y', qX := _, pX := c.pX, qY := _, pY := c.pY, f' := c.f'
      isPullbackX := IsPullback.of_right' sX tX
      isPullbackY := IsPullback.of_right' sY tY
      wX := by
        apply pullback.hom_ext
        · simp only [Category.assoc, IsPullback.lift_fst, fb, pullback.lift_fst]
          rw [← Category.assoc, IsPullback.lift_fst, c.wX]
        · simp only [Category.assoc, IsPullback.lift_snd, fb, pullback.lift_snd]
          rw [← Category.assoc, c.wS]
      wS := c.wS }
  have hpb : Fib (pullback.snd p gb) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback tX hp
  have hqb : Fib (pullback.snd q gb) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback tY hq
  exact c'.mem_of_W hR hpb hqb hfb hj

end BaseChange

end LeanPool.FundamentalLocalizers
