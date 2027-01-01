/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FundamentalLocalizers.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Connected components, the mapping path category, and fibres

For a fundamental localizer `W`:

* `mem_of_bijective_of_components`: a functor `f : X ⥤ Y` which is bijective on connected
  components and induces functors `f_i : X_i ⥤ Y_{f(i)}` in `W` on every component is in `W`.
  The proof applies the relative Theorem A over the discrete category `π₀(Y)`.
* The factorisation `f = Comma.snd ∘ sectionComma f` of a functor `f : X' ⥤ X` through the
  comma category `Comma f (𝟭 X)` of pairs `(x', f(x') → x)`. The section `sectionComma f` is left
  adjoint to the projection (`sectionCommaAdjunction`), hence in `W` (`sectionComma_mem`), and
  for `f : X ⥤ Y` over `S` in `W`, the induced functor `Comma (f ⋙ p) (𝟭 S) ⥤ Comma p (𝟭 S)` is
  in `W` (`preLeft_mem`).
* For `p : X ⥤ S` and `s : S`, the inclusions `fiberToOver p s : X_s ⥤ X/s` and
  `fiberToUnder p s : X_s ⥤ s\X` of the strict fibre into the categories over and under `s`, and
  the functor `fiberMap f p s : X_s ⥤ Y_s` induced on fibres by `f : X ⥤ Y` over `S`. When the
  fibre inclusions of `X` and `Y` are in `W`, `f_s ∈ W ↔ (X/s ⥤ Y/s) ∈ W` (`fiberMap_mem_iff`).
* `IsSliceFibration W p`: all `X_{s'} ⥤ X/s`, `x ↦ (x, a)` for `a : s' ⟶ s`, are in `W`. This is
  Grothendieck's definition of a fibration with respect to `W` (for all `S'' ⟶ S' ⟶ S` with
  `S''`, `S'` aspherical, the induced `X'' ⥤ X'` of base changes is in `W`), tested on the diagrams
  `{s'} → S/s → S`. Its fibre inclusions are in `W`, and its transition functors
  `X/s ⥤ X/t` are in `W`, i.e. `p` is `W`-locally constant (`IsSliceFibration.isLocallyConstant`).
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory Function LeanPool.HomotopyTheoryOfCategories

universe u

variable {W : MorphismProperty Cat.{u, u}}

/-! ### Connected components -/

section Components

variable {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y)

/-- The functor `X_i ⥤ Y_{f(i)}` induced by `f` on a connected component `X_i` of `X`. -/
def mapComponent (i : ConnectedComponents X) :
    i.Component ⥤ (f.mapConnectedComponents i).Component :=
  ObjectProperty.lift _ (i.ι ⋙ f) fun x =>
    (f.mapConnectedComponents_mk x.obj).symm.trans (congrArg _ x.property)

/-- The functor `Y ⥤ π₀(Y)` to the discrete category of connected components. -/
abbrev toComponents : Y ⥤ Discrete (ConnectedComponents Y) :=
  ConnectedComponents.functorToDiscrete _ id

variable {f}

lemma mapConnectedComponents_left_eq {c : ConnectedComponents Y}
    (a : CostructuredArrow (f ⋙ toComponents) (Discrete.mk c)) :
    Quotient.mk'' (f.obj a.left) = c :=
  Discrete.eq_of_hom a.hom

/-- The category over a component `f(i)` of `Y` for `X ⥤ π₀(Y)`, mapped to the component `X_i`,
when `f` is injective on components. -/
def overComponentToComponent (hf : Injective f.mapConnectedComponents)
    {i : ConnectedComponents X} :
    CostructuredArrow (f ⋙ toComponents) (Discrete.mk (f.mapConnectedComponents i)) ⥤
      i.Component where
  obj a := ⟨a.left, hf ((f.mapConnectedComponents_mk a.left).trans
    (mapConnectedComponents_left_eq a))⟩
  map g := ObjectProperty.homMk g.left

/-- The component `X_i` mapped to the category over `f(i)` for `X ⥤ π₀(Y)`. -/
def componentToOverComponent {i : ConnectedComponents X} :
    i.Component ⥤ CostructuredArrow (f ⋙ toComponents)
      (Discrete.mk (f.mapConnectedComponents i)) where
  obj x := CostructuredArrow.mk (Y := x.obj)
    (⟨(f.mapConnectedComponents_mk x.obj).symm.trans (congrArg _ x.property)⟩ :
      (f ⋙ toComponents).obj x.obj ⟶ _)
  map g := CostructuredArrow.homMk g.hom (Subsingleton.elim _ _)

/-- The category over a component `c` of `Y` for `Y ⥤ π₀(Y)`, mapped to the component `Y_c`. -/
def overComponentToComponent' (c : ConnectedComponents Y) :
    CostructuredArrow (toComponents (Y := Y)) (Discrete.mk c) ⥤ c.Component where
  obj a := ⟨a.left, Discrete.eq_of_hom a.hom⟩
  map g := ObjectProperty.homMk g.left

/-- The component `Y_c` mapped to the category over `c` for `Y ⥤ π₀(Y)`. -/
def componentToOverComponent' (c : ConnectedComponents Y) :
    c.Component ⥤ CostructuredArrow (toComponents (Y := Y)) (Discrete.mk c) where
  obj y := CostructuredArrow.mk (Y := y.obj) (⟨y.property⟩ : toComponents.obj y.obj ⟶ _)
  map g := CostructuredArrow.homMk g.hom (Subsingleton.elim _ _)

/-- A functor which is bijective on connected components and whose restrictions
`X_i ⥤ Y_{f(i)}` to the components are in a fundamental localizer `W` is in `W`. -/
theorem mem_of_bijective_of_components (hW : IsBasicLocalizer W)
    (hf : Bijective f.mapConnectedComponents) (hi : ∀ i, W (mapComponent f i).toCatHom) :
    W f.toCatHom := by
  refine hW.of_slices f toComponents fun ⟨c⟩ => ?_
  obtain ⟨i, rfl⟩ := hf.2 c
  have hX : W (overComponentToComponent hf.1 (i := i)).toCatHom :=
    functor_retract hW componentToOverComponent (overComponentToComponent hf.1) rfl
      (functor_id_mem hW _)
  have hY : W (overComponentToComponent' (f.mapConnectedComponents i)).toCatHom :=
    functor_retract hW (componentToOverComponent' _) (overComponentToComponent' _) rfl
      (functor_id_mem hW _)
  have hsq : CostructuredArrow.pre f toComponents ⟨f.mapConnectedComponents i⟩ ⋙
      overComponentToComponent' (f.mapConnectedComponents i) =
        overComponentToComponent hf.1 ⋙ mapComponent f i := rfl
  have h2 : W (overComponentToComponent hf.1 ⋙ mapComponent f i).toCatHom :=
    functor_comp_mem hW _ _ hX (hi i)
  rw [← hsq] at h2
  exact functor_of_comp_right hW _ _ hY h2

end Components

/-! ### The mapping path category -/

section MappingPath

variable {X' X : Type u} [SmallCategory X'] [SmallCategory X] (f : X' ⥤ X)

/-- The section `x' ↦ (x', 𝟙 (f x'))` of the projection `Comma f (𝟭 X) ⥤ X'`. -/
@[simps]
def sectionComma : X' ⥤ Comma f (𝟭 X) where
  obj x := ⟨x, f.obj x, 𝟙 _⟩
  map g := ⟨g, f.map g, by simp⟩

/-- `f` factors as `sectionComma f` followed by the second projection. -/
theorem sectionComma_comp_snd : sectionComma f ⋙ Comma.snd f (𝟭 X) = f := rfl

/-- `sectionComma f` is a section of the first projection. -/
theorem sectionComma_comp_fst : sectionComma f ⋙ Comma.fst f (𝟭 X) = 𝟭 X' := rfl

/-- `sectionComma f` is left adjoint to the first projection `Comma f (𝟭 X) ⥤ X'`. -/
def sectionCommaAdjunction : sectionComma f ⊣ Comma.fst f (𝟭 X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x c =>
        { toFun := fun m => m.left
          invFun := fun g =>
            letI m : CommaMorphism ((sectionComma f).obj x) c :=
              { left := g, right := f.map g ≫ c.hom, w := (Category.id_comp _).symm }
            m
          left_inv := fun m => Comma.hom_ext _ _ rfl (m.w.trans (Category.id_comp _))
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun g h => by
        refine Comma.hom_ext _ _ rfl ?_
        change f.map (g ≫ h) ≫ _ = f.map g ≫ f.map h ≫ _
        rw [f.map_comp, Category.assoc]
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The section `X' ⥤ Comma f (𝟭 X)` is in every fundamental localizer. -/
theorem sectionComma_mem (hW : IsBasicLocalizer W) : W (sectionComma f).toCatHom :=
  functor_mem_of_adjunction hW (sectionCommaAdjunction f)

/-- For `f : X ⥤ Y` over `S` in `W`, the induced functor
`Comma (f ⋙ p) (𝟭 S) ⥤ Comma p (𝟭 S)` is in `W`. -/
theorem preLeft_mem (hW : IsBasicLocalizer W) {X Y S : Type u} [SmallCategory X]
    [SmallCategory Y] [SmallCategory S] (f : X ⥤ Y) (p : Y ⥤ S) (hf : W f.toCatHom) :
    W (Comma.preLeft f p (𝟭 S)).toCatHom := by
  have h : W (sectionComma (f ⋙ p) ⋙ Comma.preLeft f p (𝟭 S)).toCatHom :=
    functor_comp_mem hW f (sectionComma p) hf (sectionComma_mem p hW)
  exact functor_of_comp_left hW _ _ (sectionComma_mem _ hW) h

end MappingPath

/-! ### Fibres -/

section Fibres

variable {X Y S : Type u} [SmallCategory X] [SmallCategory Y] [SmallCategory S]

open Functor Fiber in
/-- The inclusion `X_s ⥤ X/s` of the strict fibre of `p` into the category over `s`. -/
def fiberToOver (p : X ⥤ S) (s : S) : p.Fiber s ⥤ CostructuredArrow p s where
  obj a := CostructuredArrow.mk (eqToHom a.property : p.obj a.val ⟶ s)
  map {a b} φ := CostructuredArrow.homMk φ.val (by
    have := φ.property
    rw [IsHomLift.fac' p (𝟙 s) φ.val]
    simp)

open Functor Fiber in
/-- The inclusion `X_s ⥤ s\X` of the strict fibre of `p` into the category under `s`. -/
def fiberToUnder (p : X ⥤ S) (s : S) : p.Fiber s ⥤ StructuredArrow s p where
  obj a := StructuredArrow.mk (eqToHom a.property.symm : s ⟶ p.obj a.val)
  map {a b} φ := StructuredArrow.homMk φ.val (by
    have := φ.property
    rw [IsHomLift.fac' p (𝟙 s) φ.val]
    simp)

open Functor Fiber in
/-- The functor `f_s : X_s ⥤ Y_s` induced on strict fibres by `f : X ⥤ Y` over `S`. -/
def fiberMap (f : X ⥤ Y) (p : Y ⥤ S) (s : S) : (f ⋙ p).Fiber s ⥤ p.Fiber s :=
  inducedFunctor (F := fiberInclusion ⋙ f) (fiberInclusion_comp_eq_const (p := f ⋙ p))

/-- For `f : X ⥤ Y` over `S` such that the fibre inclusions `X_s ⥤ X/s` and `Y_s ⥤ Y/s` are in
`W`, the functor `f_s : X_s ⥤ Y_s` is in `W` iff `X/s ⥤ Y/s` is. -/
theorem fiberMap_mem_iff (hW : IsBasicLocalizer W) (f : X ⥤ Y) (p : Y ⥤ S) (s : S)
    (hX : W (fiberToOver (f ⋙ p) s).toCatHom) (hY : W (fiberToOver p s).toCatHom) :
    W (fiberMap f p s).toCatHom ↔ W (CostructuredArrow.pre f p s).toCatHom :=
  mem_iff_of_comm_sq hW _ _ _ _ rfl hX hY

/-- `p : X ⥤ S` is a `W`-fibration, tested on the categories over objects: for every
`a : s' ⟶ s`, the functor `X_{s'} ⥤ X/s`, `x ↦ (x, a)`, is in `W`. -/
def IsSliceFibration (W : MorphismProperty Cat.{u, u}) (p : X ⥤ S) : Prop :=
  ∀ ⦃s' s : S⦄ (a : s' ⟶ s), W (fiberToOver p s' ⋙ CostructuredArrow.map a).toCatHom

/-- `p : X ⥤ S` is a `W`-fibration, tested on the categories under objects: for every
`a : s ⟶ s'`, the functor `X_{s'} ⥤ s\X`, `x ↦ (x, a)`, is in `W`. -/
def IsCosliceFibration (W : MorphismProperty Cat.{u, u}) (p : X ⥤ S) : Prop :=
  ∀ ⦃s s' : S⦄ (a : s ⟶ s'), W (fiberToUnder p s' ⋙ StructuredArrow.map a).toCatHom

lemma costructuredArrow_map_id (p : X ⥤ S) (s : S) :
    CostructuredArrow.map (S := p) (𝟙 s) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => CostructuredArrow.map_id) (fun _ _ g => by
    ext
    simp)

lemma structuredArrow_map_id (p : X ⥤ S) (s : S) :
    StructuredArrow.map (T := p) (𝟙 s) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => StructuredArrow.map_id) (fun _ _ g => by
    ext
    simp)

/-- The fibre inclusions `X_s ⥤ X/s` of a slice fibration are in `W`. -/
theorem IsSliceFibration.fiberToOver_mem {p : X ⥤ S} (h : IsSliceFibration W p) (s : S) :
    W (fiberToOver p s).toCatHom := by
  have := h (𝟙 s)
  rwa [costructuredArrow_map_id, Functor.comp_id] at this

/-- The fibre inclusions `X_s ⥤ s\X` of a coslice fibration are in `W`. -/
theorem IsCosliceFibration.fiberToUnder_mem {p : X ⥤ S} (h : IsCosliceFibration W p) (s : S) :
    W (fiberToUnder p s).toCatHom := by
  have := h (𝟙 s)
  rwa [structuredArrow_map_id, Functor.comp_id] at this

/-- The transition functors `X/s ⥤ X/t` of a slice fibration are in a fundamental localizer `W`:
a slice fibration is `W`-locally constant. -/
theorem IsSliceFibration.isLocallyConstant (hW : IsBasicLocalizer W) {p : X ⥤ S}
    (h : IsSliceFibration W p) : IsLocallyConstant W p := fun s _ v =>
  functor_of_comp_left hW _ _ (h.fiberToOver_mem s) (h v)

end Fibres

end LeanPool.FundamentalLocalizers
