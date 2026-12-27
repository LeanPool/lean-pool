/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.HomotopyTheoryOfCategories.Localizer
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.ZMod.Defs

/-!
# Fundamental localizers: functor-level calculus, `W₀` and total asphericity

A *fundamental localizer* (Grothendieck's *localisateur fondamental*, also called a *basic
localizer*) is a class `W` of functors between small categories which is weakly saturated (LA),
contains `A ⥤ e` for every `A` with a terminal object (LB), and satisfies the relative form of
Quillen's Theorem A (LC). These axioms are `IsBasicLocalizer` of the project
`HomotopyTheoryOfCategories`, which also defines `W₀`, `W₋₁`, the minimal fundamental localizer
`W∞` (`Winfty`), and proves Theorem A and the membership of adjoint functors. This file adds:

* a functor-level form of the axioms (`functor_comp_mem`, `functor_of_comp_left`, ...), so that
  `W` can be applied to composites of functors written with `⋙`;
* `mem_iff_of_comm_sq`: in a commutative square whose vertical sides are in `W`, the top side is
  in `W` iff the bottom side is;
* `IsGrothendieckLocalizer`: the variant of the axioms in which `g ∘ f, f ∘ g ∈ W` imply
  `f ∈ W`, and Theorem A is only asked over the target, and its relation with fundamental
  localizers;
* `isAspherical_W₀_iff`: a small category is `W₀`-aspherical iff it is connected;
* total asphericity (`IsTotallyAspherical`), its characterisation for `W₀`
  (`isTotallyAspherical_W₀_iff`), its monotonicity, and the fact that `W ≤ W₀` is needed to
  deduce that products of representables are connected: `W₋₁` and the class of all functors are
  fundamental localizers not contained in `W₀`, and the one-object category `B(ℤ/2)` is totally
  `W₋₁`-aspherical but not totally `W∞`-aspherical (`isTotallyAspherical_WNeg₁_singleObj`,
  `not_isTotallyAspherical_Winfty_singleObj`).

## References

* A. Grothendieck, *Pursuing Stacks*, § 40 and § 81 (1983).
* G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005), § 1.1.
* D.-C. Cisinski, *Les préfaisceaux comme modèles des types d'homotopie*, Astérisque 308
  (2006), § 4.1.
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory Limits Function LeanPool.HomotopyTheoryOfCategories

universe u

/-! ### The axioms on functors -/

section Calculus

variable {W : MorphismProperty Cat.{u, u}} (hW : IsBasicLocalizer W)
  {A B C D : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
include hW

/-- The identity functor of a small category is in a fundamental localizer. -/
theorem functor_id_mem (A : Type u) [SmallCategory A] : W (𝟭 A).toCatHom :=
  hW.id_mem (Cat.of A)

/-- A fundamental localizer is stable under composition of functors. -/
theorem functor_comp_mem (F : A ⥤ B) (G : B ⥤ C) (hF : W F.toCatHom) (hG : W G.toCatHom) :
    W (F ⋙ G).toCatHom :=
  hW.comp_mem F.toCatHom G.toCatHom hF hG

/-- Two out of three: `F` and `F ⋙ G` in `W` give `G` in `W`. -/
theorem functor_of_comp_left (F : A ⥤ B) (G : B ⥤ C) (hF : W F.toCatHom)
    (hFG : W (F ⋙ G).toCatHom) : W G.toCatHom :=
  hW.of_precomp F.toCatHom G.toCatHom hF hFG

/-- Two out of three: `G` and `F ⋙ G` in `W` give `F` in `W`. -/
theorem functor_of_comp_right (F : A ⥤ B) (G : B ⥤ C) (hG : W G.toCatHom)
    (hFG : W (F ⋙ G).toCatHom) : W F.toCatHom :=
  hW.of_postcomp F.toCatHom G.toCatHom hG hFG

/-- Weak saturation: a retraction `r` of `i` with `i ∘ r` in `W` is in `W`. -/
theorem functor_retract (i : A ⥤ B) (r : B ⥤ A) (h : i ⋙ r = 𝟭 A) (hri : W (r ⋙ i).toCatHom) :
    W r.toCatHom :=
  hW.retract i.toCatHom r.toCatHom (congrArg Functor.toCatHom h) hri

/-- A functor with a right adjoint is in a fundamental localizer. -/
theorem functor_mem_of_adjunction {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) : W F.toCatHom := by
  have := adj.isLeftAdjoint
  exact mem_of_isLeftAdjoint hW F

/-- In a commutative square whose vertical sides `i`, `j` are in `W`, the top side `a` is in `W`
iff the bottom side `b` is. -/
theorem mem_iff_of_comm_sq (a : A ⥤ B) (i : A ⥤ C) (j : B ⥤ D) (b : C ⥤ D) (h : a ⋙ j = i ⋙ b)
    (hi : W i.toCatHom) (hj : W j.toCatHom) : W a.toCatHom ↔ W b.toCatHom := by
  constructor
  · intro ha
    have := functor_comp_mem hW _ _ ha hj
    rw [h] at this
    exact functor_of_comp_left hW _ _ hi this
  · intro hb
    have := functor_comp_mem hW _ _ hi hb
    rw [← h] at this
    exact functor_of_comp_right hW _ _ hj this

/-- A functor `A ⥤ B` in `W` relates the asphericity of `A` and of `B`. -/
theorem isAspherical_iff_of_mem (F : A ⥤ B) (hF : W F.toCatHom) :
    IsAspherical W A ↔ IsAspherical W B := by
  have e : F ⋙ Functor.star B = Functor.star A := Functor.punit_ext' _ _
  unfold IsAspherical
  rw [← e]
  exact ⟨fun h => functor_of_comp_left hW _ _ hF h, fun h => functor_comp_mem hW _ _ hF h⟩

/-- A functor `F` is `W`-aspherical iff every `A/b ⥤ B/b` is in `W`. -/
theorem isAsphericalFunctor_iff (F : A ⥤ B) :
    IsAsphericalFunctor W F ↔ ∀ b : B, W (CostructuredArrow.pre F (𝟭 B) b).toCatHom := by
  refine forall_congr' fun b => ?_
  have : HasTerminal (CostructuredArrow (𝟭 B) b) :=
    (CostructuredArrow.mkIdTerminal (S := 𝟭 B) (Y := b)).hasTerminal
  have e : (CostructuredArrow.pre F (𝟭 B) b).toCatHom ≫ (Functor.star _).toCatHom =
      (Functor.star (CostructuredArrow F b)).toCatHom :=
    congrArg Functor.toCatHom (Functor.punit_ext' _ _)
  constructor
  · intro hF
    refine hW.of_postcomp _ (Functor.star _).toCatHom (hW.aspherical_of_hasTerminal _) ?_
    rw [e]
    exact hF
  · intro hF
    have := hW.comp_mem _ _ hF (hW.aspherical_of_hasTerminal (CostructuredArrow (𝟭 B) b))
    rw [e] at this
    exact this

end Calculus

/-! ### Grothendieck's localizers -/

/-- A *localizer* in the sense of Grothendieck's *Les Dérivateurs*: a class `W` of functors
between small categories containing the identities, with two out of three (L 1 a, b), such that
`g ∘ f ∈ W` and `f ∘ g ∈ W` imply `f ∈ W` (L 1 c), every small category with a terminal object is
`W`-aspherical (L 3), and every `W`-aspherical functor is in `W` (L 4, Theorem A over the
target). -/
structure IsGrothendieckLocalizer (W : MorphismProperty Cat.{u, u}) : Prop where
  /-- L 1 a): `W` contains the identities. -/
  containsIdentities : W.ContainsIdentities
  /-- L 1 b): two out of three. -/
  twoOutOfThree : W.HasTwoOutOfThreeProperty
  /-- L 1 c): if `g ∘ f` and `f ∘ g` are in `W`, so is `f`. -/
  of_comp_of_comp : ∀ {X Y : Cat.{u, u}} (f : X ⟶ Y) (g : Y ⟶ X), W (f ≫ g) → W (g ≫ f) → W f
  /-- L 3: a small category with a terminal object is aspherical. -/
  aspherical_of_hasTerminal : ∀ (A : Type u) [SmallCategory A] [HasTerminal A], IsAspherical W A
  /-- L 4: Theorem A over the target. -/
  mem_of_isAsphericalFunctor : ∀ {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B),
    IsAsphericalFunctor W F → W F.toCatHom

namespace IsGrothendieckLocalizer

variable {W : MorphismProperty Cat.{u, u}} (hW : IsGrothendieckLocalizer W)
include hW

/-- L 1 c) gives the retract axiom of a fundamental localizer. -/
theorem retract {X Y : Cat.{u, u}} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) (hri : W (r ≫ i)) :
    W r :=
  hW.of_comp_of_comp r i hri (h ▸ hW.containsIdentities.id_mem X)

/-- A functor with a right adjoint is in a Grothendieck localizer. -/
theorem mem_of_isLeftAdjoint {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)
    [F.IsLeftAdjoint] : W F.toCatHom :=
  hW.mem_of_isAsphericalFunctor F fun b =>
    have := isLeftAdjoint_iff_hasTerminal_costructuredArrow (F := F) |>.1 inferInstance b
    hW.aspherical_of_hasTerminal _

end IsGrothendieckLocalizer

/-- A fundamental localizer satisfying L 1 c) is a Grothendieck localizer. -/
theorem isGrothendieckLocalizer_of_isBasicLocalizer {W : MorphismProperty Cat.{u, u}}
    (hW : IsBasicLocalizer W)
    (hc : ∀ {X Y : Cat.{u, u}} (f : X ⟶ Y) (g : Y ⟶ X), W (f ≫ g) → W (g ≫ f) → W f) :
    IsGrothendieckLocalizer W where
  containsIdentities := hW.containsIdentities
  twoOutOfThree := hW.twoOutOfThree
  of_comp_of_comp := hc
  aspherical_of_hasTerminal := hW.aspherical_of_hasTerminal
  mem_of_isAsphericalFunctor F hF := mem_of_isAsphericalFunctor hW F hF

/-! ### `W₀` -/

/-- A connected category has a single connected component. -/
lemma bijective_mapConnectedComponents_star (A : Type u) [SmallCategory A] [IsConnected A] :
    Bijective (Functor.star A).mapConnectedComponents :=
  ⟨fun x y _ => Quotient.inductionOn₂ x y fun a b => Quotient.sound (isPreconnected_zigzag a b),
    fun y => Quotient.inductionOn y fun _ =>
      ⟨Quotient.mk _ (Classical.arbitrary A), Quotient.sound (Zigzag.of_hom (eqToHom (by ext)))⟩⟩

/-- A small category is `W₀`-aspherical iff it is connected (non-empty, and any two objects are
joined by a zigzag). -/
theorem isAspherical_W₀_iff (A : Type u) [SmallCategory A] :
    IsAspherical W₀ A ↔ IsConnected A := by
  change Bijective (Functor.star A).mapConnectedComponents ↔ _
  constructor
  · rintro ⟨hinj, hsurj⟩
    obtain ⟨x, -⟩ := hsurj (Quotient.mk _ ⟨⟨⟩⟩)
    induction x using Quotient.inductionOn with | h a => ?_
    have : Nonempty A := ⟨a⟩
    exact zigzag_isConnected fun a a' => Quotient.exact (hinj (a₁ := Quotient.mk _ a)
      (a₂ := Quotient.mk _ a') rfl)
  · exact fun _ => bijective_mapConnectedComponents_star A

/-- If `W ≤ W₀`, `F ∈ W` and `B` is connected, then `A` is connected. -/
theorem isConnected_of_mem {W : MorphismProperty Cat.{u, u}} (hW₀ : W ≤ W₀)
    {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (hF : W F.toCatHom)
    (hB : IsConnected B) : IsConnected A := by
  rw [← isAspherical_W₀_iff] at hB ⊢
  exact (isAspherical_iff_of_mem isBasicLocalizer_W₀ F (hW₀ _ hF)).2 hB

/-! ### Total asphericity -/

/-- The product `a × b` of two representable presheaves on `A`, computed objectwise:
`(a × b)(c) = Hom(c, a) × Hom(c, b)`. -/
@[simps obj]
def representableProduct {A : Type u} [SmallCategory A] (a b : A) : Aᵒᵖ ⥤ Type u where
  obj c := (c.unop ⟶ a) × (c.unop ⟶ b)
  map f := TypeCat.ofHom fun x => (f.unop ≫ x.1, f.unop ≫ x.2)

/-- The object `(c, (p, q))` of the category of elements of `a × b` given by a span
`a ← c → b`. -/
def span {A : Type u} [SmallCategory A] {a b c : A} (p : c ⟶ a) (q : c ⟶ b) :
    CostructuredArrow yoneda (representableProduct a b) :=
  CostructuredArrow.mk (Y := c)
    { app := fun _ => TypeCat.ofHom fun f => (f ≫ p, f ≫ q)
      naturality := by
        intros; ext x
        exact Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _) }

/-- The span `a ← c → b` that an object of the category of elements of `a × b` stands for. -/
def spanOf {A : Type u} [SmallCategory A] {a b : A}
    (Y : CostructuredArrow yoneda (representableProduct a b)) :
    (Y.left ⟶ a) × (Y.left ⟶ b) :=
  (show (representableProduct a b).obj (Opposite.op Y.left) from
    Y.hom.app (Opposite.op Y.left) (𝟙 Y.left))

/-- `A` is *totally `W`-aspherical*: `A` is `W`-aspherical, and so is the category of elements of
the product `a × b` of any two representable presheaves. -/
def IsTotallyAspherical (W : MorphismProperty Cat.{u, u}) (A : Type u) [SmallCategory A] :
    Prop :=
  IsAspherical W A ∧
    ∀ a b : A, IsAspherical W (CostructuredArrow yoneda (representableProduct a b))

/-- `A` is non-empty, and the product of any two representable presheaves on `A` is connected
(its category of elements, the category of spans `a ← c → b`, is connected). -/
def HasConnectedProducts (A : Type u) [SmallCategory A] : Prop :=
  Nonempty A ∧ ∀ a b : A, IsConnected (CostructuredArrow yoneda (representableProduct a b))

/-- Total `W₀`-asphericity is the connectedness of the products of representables (which forces
`A` itself to be connected). -/
theorem isTotallyAspherical_W₀_iff (A : Type u) [SmallCategory A] :
    IsTotallyAspherical W₀ A ↔ HasConnectedProducts A := by
  simp only [IsTotallyAspherical, HasConnectedProducts, isAspherical_W₀_iff]
  constructor
  · exact fun ⟨_, h⟩ => ⟨inferInstance, h⟩
  · rintro ⟨hA, h⟩
    refine ⟨zigzag_isConnected fun a b => ?_, h⟩
    obtain ⟨Y⟩ := (h a b).is_nonempty
    exact Zigzag.of_inv_hom (spanOf Y).1 (spanOf Y).2

/-- Total asphericity is monotone in the localizer. -/
theorem IsTotallyAspherical.mono {W W' : MorphismProperty Cat.{u, u}} (h : W ≤ W')
    {A : Type u} [SmallCategory A] (hA : IsTotallyAspherical W A) : IsTotallyAspherical W' A :=
  ⟨h _ hA.1, fun a b => h _ (hA.2 a b)⟩

/-- A totally `W∞`-aspherical category is totally `W`-aspherical for every fundamental
localizer `W`. -/
theorem IsTotallyAspherical.of_Winfty {W : MorphismProperty Cat.{u, u}} (hW : IsBasicLocalizer W)
    {A : Type u} [SmallCategory A] (h : IsTotallyAspherical Winfty A) : IsTotallyAspherical W A :=
  h.mono (Winfty_le hW)

/-- For `W ≤ W₀`, a totally `W`-aspherical category has connected products of representables. -/
theorem IsTotallyAspherical.hasConnectedProducts {W : MorphismProperty Cat.{u, u}} (hW : W ≤ W₀)
    {A : Type u} [SmallCategory A] (h : IsTotallyAspherical W A) : HasConnectedProducts A :=
  (isTotallyAspherical_W₀_iff A).1 (h.mono hW)

/-! ### Fundamental localizers not contained in `W₀` -/

/-- The class of all functors is a fundamental localizer. -/
theorem isBasicLocalizer_top : IsBasicLocalizer (⊤ : MorphismProperty Cat.{u, u}) where
  containsIdentities := ⟨fun _ => trivial⟩
  twoOutOfThree :=
    { comp_mem := fun _ _ _ _ => trivial
      of_postcomp := fun _ _ _ _ => trivial
      of_precomp := fun _ _ _ _ => trivial }
  retract _ _ _ _ := trivial
  aspherical_of_hasTerminal _ _ _ := trivial
  of_slices _ _ _ := trivial

/-- The functor from the two-point discrete category to the point is not in `W₀`. -/
theorem star_two_not_mem_W₀ :
    ¬ W₀ (Functor.star (Discrete (ULift.{u} Bool))).toCatHom := by
  rintro ⟨hinj, -⟩
  have := Quotient.exact (hinj (a₁ := Quotient.mk _ ⟨⟨true⟩⟩) (a₂ := Quotient.mk _ ⟨⟨false⟩⟩) rfl)
  simpa using eq_of_zigzag _ this

/-- `W₋₁` is a fundamental localizer not contained in `W₀`. -/
theorem not_WNeg₁_le_W₀ : ¬ WNeg₁.{u} ≤ W₀.{u} := fun h =>
  star_two_not_mem_W₀ (h _ (show Nonempty _ ↔ Nonempty _ from
    ⟨fun _ => ⟨⟨⟨⟩⟩⟩, fun _ => ⟨⟨⟨true⟩⟩⟩⟩))

/-- The class of all functors is not contained in `W₀`. -/
theorem not_top_le_W₀ : ¬ (⊤ : MorphismProperty Cat.{u, u}) ≤ W₀.{u} := fun h =>
  star_two_not_mem_W₀ (h _ trivial)

/-! ### `B(ℤ/2)` is totally `W₋₁`-aspherical but not totally `W∞`-aspherical -/

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- The one-object category of `ℤ/2`. -/
abbrev BZ2 := SingleObj Z2

/-- The spans of the object of `B(ℤ/2)` with itself. -/
abbrev SpansBZ2 := CostructuredArrow yoneda (representableProduct (SingleObj.star Z2)
  (SingleObj.star Z2))

/-- An arrow of `B(ℤ/2)`, as an element of the group. -/
abbrev toZ2 {a b : BZ2} (f : a ⟶ b) : Z2 := f

/-- An element of the group, as an arrow of `B(ℤ/2)`. -/
abbrev ofZ2 (m : Z2) : SingleObj.star Z2 ⟶ SingleObj.star Z2 := m

lemma spanOf_eq {Y Y' : SpansBZ2} (g : Y ⟶ Y') :
    spanOf Y = (g.left ≫ (spanOf Y').1, g.left ≫ (spanOf Y').2) := by
  have e1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (CostructuredArrow.w g) (Opposite.op Y.left)) (𝟙 Y.left)
  have nat := NatTrans.naturality_apply Y'.hom g.left.op (𝟙 Y'.left)
  unfold spanOf
  rw [← e1, NatTrans.comp_app_apply]
  simp only [yoneda_map_app, yoneda_obj_map, Quiver.Hom.unop_op, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, Category.id_comp, Category.comp_id] at nat ⊢
  exact nat

/-- The invariant `x₁⁻¹ x₂` of a span `(x₁, x₂)`, constant on connected components: the
diagonal action of `ℤ/2` on `ℤ/2 × ℤ/2` has two orbits. -/
def spanInvariant (Y : SpansBZ2) : Z2 := (toZ2 (spanOf Y).1)⁻¹ * toZ2 (spanOf Y).2

lemma spanInvariant_eq {Y Y' : SpansBZ2} (g : Y ⟶ Y') : spanInvariant Y = spanInvariant Y' := by
  unfold spanInvariant
  rw [spanOf_eq g]
  change (toZ2 (spanOf Y').1 * toZ2 g.left)⁻¹ * (toZ2 (spanOf Y').2 * toZ2 g.left) = _
  rw [mul_comm (toZ2 (spanOf Y').1), mul_comm (toZ2 (spanOf Y').2), mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

lemma spanInvariant_zigzag {Y Y' : SpansBZ2} (h : Zigzag Y Y') :
    spanInvariant Y = spanInvariant Y' := by
  induction h with
  | refl => rfl
  | tail _ hzag ih =>
    rcases hzag with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact ih.trans (spanInvariant_eq g)
    · exact ih.trans (spanInvariant_eq g).symm

lemma spanInvariant_span (p q : SingleObj.star Z2 ⟶ SingleObj.star Z2) :
    spanInvariant (span p q) = (toZ2 p)⁻¹ * toZ2 q := by
  change (toZ2 (𝟙 _ ≫ p))⁻¹ * toZ2 (𝟙 _ ≫ q) = _
  rw [Category.id_comp, Category.id_comp]

/-- `B(ℤ/2)` is totally `W₋₁`-aspherical. -/
theorem isTotallyAspherical_WNeg₁_singleObj : IsTotallyAspherical WNeg₁.{0} BZ2 :=
  ⟨⟨fun _ => ⟨⟨⟨⟩⟩⟩, fun _ => ⟨SingleObj.star Z2⟩⟩,
    fun a b => ⟨fun _ => ⟨⟨⟨⟩⟩⟩, fun _ => ⟨span (𝟙 a) (show a ⟶ b from (1 : Z2))⟩⟩⟩

/-- The product of the representable presheaf of `B(ℤ/2)` with itself is not connected. -/
theorem not_hasConnectedProducts_singleObj : ¬ HasConnectedProducts BZ2 := by
  rintro ⟨-, h⟩
  have hc := h (SingleObj.star Z2) (SingleObj.star Z2)
  have := spanInvariant_zigzag (isPreconnected_zigzag (span (ofZ2 1) (ofZ2 1))
    (span (ofZ2 1) (ofZ2 (Multiplicative.ofAdd (1 : ZMod 2)))))
  rw [spanInvariant_span, spanInvariant_span] at this
  revert this
  decide

/-- `B(ℤ/2)` is not totally `W∞`-aspherical: total asphericity depends on the fundamental
localizer, and `W ≤ W₀` cannot be dropped from `IsTotallyAspherical.hasConnectedProducts`. -/
theorem not_isTotallyAspherical_Winfty_singleObj : ¬ IsTotallyAspherical Winfty.{0} BZ2 :=
  fun h => not_hasConnectedProducts_singleObj
    (h.hasConnectedProducts (Winfty_le isBasicLocalizer_W₀))

end LeanPool.FundamentalLocalizers
