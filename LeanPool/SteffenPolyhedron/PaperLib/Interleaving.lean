/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/PersistentHomology/Interleaving.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Shift Functors, Vector Interleavings, and Extended Interleaving Distance

This module develops order-translation shift functors on preordered additive commutative monoids,
vector-indexed interleavings between persistence functors `F G : P ⥤ C`, the algebraic calculus of
vector interleavings (reflexivity, natural-isomorphism equivalence at shift `0`, symmetry, shift
monotonicity, triangle composition, and right whiskering), the extended interleaving distance in
`ℝ≥0∞` along any monotone additive shift ray `σ : ℝ≥0 →+ P`, and domain-authentic multiparameter
separation witnesses on the 2-parameter persistence poset `Fin 2 → ℝ`.

## Main definitions

- `PaperLib.CategoryTheory.Preorder.Diagram`, `PaperLib.CategoryTheory.Preorder.shiftFunctor`,
  `PaperLib.CategoryTheory.Preorder.shiftFunctorZeroIso`,
  `PaperLib.CategoryTheory.Preorder.shiftFunctorAddIso`,
  `PaperLib.CategoryTheory.Preorder.shiftNatTrans`,
  `PaperLib.CategoryTheory.Preorder.shiftNatTransOfLE`:
  order-translation endofunctors `p ↦ p + v` on `P`, coherent zero and addition natural
  isomorphisms, and canonical shift natural transformations for `0 ≤ v` and `v ≤ w`.
- `PaperLib.CategoryTheory.Interleaving`, `PaperLib.CategoryTheory.Interleaving.φNatTrans`,
  `PaperLib.CategoryTheory.Interleaving.ψNatTrans`,
  `PaperLib.CategoryTheory.Interleaving.ofNatTransPair`:
  `v`-interleavings between persistence functors `F G : P ⥤ C` and their bundled natural
  transformation projections and constructor.
- `PaperLib.CategoryTheory.Preorder.diagShiftRay`, `PaperLib.CategoryTheory.interleavingDist`,
  `PaperLib.CategoryTheory.diagInterleavingDist`:
  extended interleaving distance in `ℝ≥0∞` along a monotone shift ray and the multiparameter
  diagonal interleaving distance on `ι → ℝ`.
- `PaperLib.CategoryTheory.upperOrthantFunctor`,
  `PaperLib.CategoryTheory.interleavingUpperOrthantDiagShiftRay`,
  `PaperLib.CategoryTheory.interleavingUpperOrthantAddDiagShiftRay`:
  upper-orthant indicator persistence functors and canonical diagonal interleavings on `Fin 2 → ℝ`.

## Main results

- `PaperLib.CategoryTheory.Interleaving.refl`, `PaperLib.CategoryTheory.Interleaving.ofIso`,
  `PaperLib.CategoryTheory.Interleaving.toIso`,
  `PaperLib.CategoryTheory.Interleaving.zeroEquivIso`,
  `PaperLib.CategoryTheory.nonempty_interleaving_zero_iff_iso`,
  `PaperLib.CategoryTheory.Interleaving.symm`, `PaperLib.CategoryTheory.Interleaving.symmEquiv`,
  `PaperLib.CategoryTheory.Interleaving.mono`, `PaperLib.CategoryTheory.Interleaving.trans`,
  `PaperLib.CategoryTheory.Interleaving.whiskerRight`:
  algebraic calculus of vector interleavings.
- `PaperLib.CategoryTheory.monotone_shift_nonneg`,
  `PaperLib.CategoryTheory.Preorder.monotone_diagShiftRay`,
  `PaperLib.CategoryTheory.interleavingDist_eq_zero_of_iso`,
  `PaperLib.CategoryTheory.interleavingDist_self`,
  `PaperLib.CategoryTheory.interleavingDist_comm`,
  `PaperLib.CategoryTheory.interleavingDist_triangle`,
  `PaperLib.CategoryTheory.interleavingDist_whiskerRight_le`,
  `PaperLib.CategoryTheory.interleavingDist_eq_top_iff`:
  extended pseudometric laws, 1-Lipschitz functoriality, and infinite-distance characterization.
- `PaperLib.CategoryTheory.diagInterleavingDist_upperOrthantFunctor_add_diagShiftRay`,
  `PaperLib.CategoryTheory.diagInterleavingDist_upperOrthantFunctor_add_diagShiftRay_one`,
  `PaperLib.CategoryTheory.diagInterleavingDist_upperOrthantFunctor_const_pempty_of_base`,
  `PaperLib.CategoryTheory.diagInterleavingDist_upperOrthantFunctor_diagShiftRay`,
  `PaperLib.CategoryTheory.diagInterleavingDist_upperOrthantFunctor_diagShiftRay_one`,
  `PaperLib.CategoryTheory.diagInterleavingDist_upperOrthantFunctor_const_pempty`:
  exact finite (`c` and `1`) and infinite (`⊤`) separation witnesses on `Fin 2 → ℝ` at any
  basepoint `a` and at `0`.

## References

- M. Lesnick, *The Theory of the Interleaving Distance on Multidimensional Persistence Modules*,
  Foundations of Computational Mathematics 15 (2015), 613–650, DOI `10.1007/s10208-015-9255-y`.
- M. B. Botnan and M. Lesnick, *An Introduction to Multiparameter Persistence*, in
  *Representations of Algebras and Related Structures*, EMS Series of Congress Reports (2023),
  DOI `10.4171/ecr/19/4`.
-/

public section

open scoped NNReal ENNReal

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

namespace Preorder

/-- Persistence diagram out of a preordered indexing set `P` equipped with its canonical thin
category structure `Preorder.smallCategory P` (avoiding instance clashes with product or pi
categories on concrete multiparameter posets such as `ι → ℝ` or `α × β`). -/
abbrev Diagram (P : Type*) [Preorder P] (C : Type*) [Category* C] :=
  @Functor P (_root_.Preorder.smallCategory P) C _

section ShiftFunctor

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Order-translation endofunctor `p ↦ p + v` on a preordered additive commutative monoid `P`. -/
@[expose]
def shiftFunctor (v : P) : P ⥤ P where
  obj p := p + v
  map h := homOfLE (add_le_add_left h.le v)

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.shiftFunctor`. -/
lemma shiftFunctor_def (v : P) :
    shiftFunctor v =
      { obj := fun p ↦ p + v, map := fun h ↦ homOfLE (add_le_add_left h.le v) } := rfl

/-- Object evaluation of `PaperLib.CategoryTheory.Preorder.shiftFunctor` at `p`. -/
@[simp, grind =] lemma shiftFunctor_obj (v p : P) : (shiftFunctor v).obj p = p + v := rfl

/-- Morphism action of `PaperLib.CategoryTheory.Preorder.shiftFunctor` on `h : p ⟶ q`. -/
@[simp] lemma shiftFunctor_map (v : P) {p q : P} (h : p ⟶ q) :
    (shiftFunctor v).map h = homOfLE (add_le_add_left h.le v) := rfl

variable (P) in
/-- Canonical natural isomorphism `shiftFunctor (0 : P) ≅ 𝟭 P` induced by `p + 0 = p`. -/
@[expose]
def shiftFunctorZeroIso : shiftFunctor (0 : P) ≅ 𝟭 P :=
  NatIso.ofComponents (fun p ↦ eqToIso (add_zero p)) fun _ ↦ Subsingleton.elim _ _

/-- Component at `p` of the forward morphism of
`PaperLib.CategoryTheory.Preorder.shiftFunctorZeroIso`. -/
@[simp] lemma shiftFunctorZeroIso_hom_app (p : P) :
    (shiftFunctorZeroIso P).hom.app p = eqToHom (add_zero p) := rfl

/-- Component at `p` of the inverse morphism of
`PaperLib.CategoryTheory.Preorder.shiftFunctorZeroIso`. -/
@[simp] lemma shiftFunctorZeroIso_inv_app (p : P) :
    (shiftFunctorZeroIso P).inv.app p = eqToHom (add_zero p).symm := rfl

/-- Canonical natural isomorphism `shiftFunctor u ⋙ shiftFunctor w ≅ shiftFunctor (u + w)`
induced by associativity of addition in `P`. -/
@[expose]
def shiftFunctorAddIso (u w : P) :
    shiftFunctor u ⋙ shiftFunctor w ≅ shiftFunctor (u + w) :=
  NatIso.ofComponents (fun p ↦ eqToIso (add_assoc p u w)) fun _ ↦ Subsingleton.elim _ _

/-- Component at `p` of the forward morphism of
`PaperLib.CategoryTheory.Preorder.shiftFunctorAddIso`. -/
@[simp] lemma shiftFunctorAddIso_hom_app (u w p : P) :
    (shiftFunctorAddIso u w).hom.app p = eqToHom (add_assoc p u w) := rfl

/-- Component at `p` of the inverse morphism of
`PaperLib.CategoryTheory.Preorder.shiftFunctorAddIso`. -/
@[simp] lemma shiftFunctorAddIso_inv_app (u w p : P) :
    (shiftFunctorAddIso u w).inv.app p = eqToHom (add_assoc p u w).symm := rfl

/-- Canonical shift natural transformation `𝟭 P ⟶ shiftFunctor v` associated with a nonnegative
shift vector `0 ≤ v`. -/
@[expose]
def shiftNatTrans {v : P} (hv : 0 ≤ v) : 𝟭 P ⟶ shiftFunctor v where
  app p := homOfLE (le_add_of_nonneg_right hv : p ≤ p + v)
  naturality _ _ _ := Subsingleton.elim _ _

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.shiftNatTrans`. -/
lemma shiftNatTrans_def {v : P} (hv : 0 ≤ v) :
    shiftNatTrans hv =
      { app := fun p ↦ homOfLE (le_add_of_nonneg_right hv : p ≤ p + v)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } := rfl

/-- Component at `p` of `PaperLib.CategoryTheory.Preorder.shiftNatTrans`. -/
@[simp, grind =] lemma shiftNatTrans_app {v : P} (hv : 0 ≤ v) (p : P) :
    (shiftNatTrans hv).app p = homOfLE (le_add_of_nonneg_right hv : p ≤ p + v) := rfl

/-- Coherence of the canonical zero-shift natural transformation with `shiftFunctorZeroIso`:
`shiftNatTrans (le_refl (0 : P))` equals `(shiftFunctorZeroIso P).inv`. -/
@[simp] theorem shiftNatTrans_zero :
    shiftNatTrans (le_refl (0 : P)) = (shiftFunctorZeroIso P).inv := by
  ext p; exact Subsingleton.elim _ _

/-- Canonical transition natural transformation `shiftFunctor v ⟶ shiftFunctor w` induced by an
order relation `v ≤ w` in `P`. -/
@[expose]
def shiftNatTransOfLE {v w : P} (hvw : v ≤ w) : shiftFunctor v ⟶ shiftFunctor w where
  app p := homOfLE (add_le_add_right hvw p)
  naturality {_ _} _ := Subsingleton.elim _ _

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.shiftNatTransOfLE`. -/
lemma shiftNatTransOfLE_def {v w : P} (hvw : v ≤ w) :
    shiftNatTransOfLE hvw =
      { app := fun p ↦ homOfLE (add_le_add_right hvw p)
        naturality := fun {_ _} _ ↦ Subsingleton.elim _ _ } := rfl

/-- Component at `p` of `PaperLib.CategoryTheory.Preorder.shiftNatTransOfLE`. -/
@[simp, grind =] lemma shiftNatTransOfLE_app {v w : P} (hvw : v ≤ w) (p : P) :
    (shiftNatTransOfLE hvw).app p = homOfLE (add_le_add_right hvw p) := rfl

/-- Compatibility of `shiftNatTrans` with `shiftNatTransOfLE`: composing `shiftNatTrans hv` with
`shiftNatTransOfLE hvw` yields `shiftNatTrans (hv.trans hvw)`. -/
@[reassoc (attr := simp)]
theorem shiftNatTrans_comp_shiftNatTransOfLE {v w : P} (hv : 0 ≤ v) (hvw : v ≤ w) :
    shiftNatTrans hv ≫ shiftNatTransOfLE hvw = shiftNatTrans (hv.trans hvw) := by
  ext p; exact Subsingleton.elim _ _

end ShiftFunctor

section DiagShiftRay

/-- Canonical diagonal shift ray `δ ↦ (fun _ ↦ (δ : ℝ))` on the multiparameter poset `ι → ℝ`. -/
@[expose]
def diagShiftRay (ι : Type*) : ℝ≥0 →+ (ι → ℝ) where
  toFun δ _ := (δ : ℝ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.diagShiftRay`. -/
lemma diagShiftRay_def (ι : Type*) :
    diagShiftRay ι =
      { toFun := fun δ _ ↦ (δ : ℝ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Coordinate evaluation of `PaperLib.CategoryTheory.Preorder.diagShiftRay`. -/
@[simp, grind =] lemma diagShiftRay_apply (ι : Type*) (δ : ℝ≥0) (i : ι) :
    diagShiftRay ι δ i = (δ : ℝ) := rfl

/-- Coordinatewise monotonicity of the diagonal shift ray
`PaperLib.CategoryTheory.Preorder.diagShiftRay`. -/
lemma monotone_diagShiftRay (ι : Type*) : Monotone (diagShiftRay ι) :=
  fun _ _ hab _ ↦ NNReal.coe_le_coe.mpr hab

end DiagShiftRay

end Preorder

section VectorInterleaving

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C]

/-- A `v`-interleaving (`0 ≤ v`) between persistence functors `F G : P ⥤ C`, consisting of
natural shift morphism families `φ_p : F(p) ⟶ G(p + v)` and `ψ_p : G(p) ⟶ F(p + v)` whose
two-step composites equal the internal persistence structure morphisms of shift `2 • v`. -/
@[ext]
structure Interleaving (F G : P ⥤ C) {v : P} (hv : 0 ≤ v) where
  /-- Forward family of shift morphisms `F(p) ⟶ G(p + v)`. -/
  φ : ∀ p : P, F.obj p ⟶ G.obj (p + v)
  /-- Backward family of shift morphisms `G(p) ⟶ F(p + v)`. -/
  ψ : ∀ p : P, G.obj p ⟶ F.obj (p + v)
  /-- Naturality of `φ` with respect to order transitions `p ≤ q`. -/
  naturality_φ : ∀ {p q : P} (h : p ≤ q),
    F.map (homOfLE h) ≫ φ q = φ p ≫ G.map (homOfLE (add_le_add_left h v))
  /-- Naturality of `ψ` with respect to order transitions `p ≤ q`. -/
  naturality_ψ : ∀ {p q : P} (h : p ≤ q),
    G.map (homOfLE h) ≫ ψ q = ψ p ≫ F.map (homOfLE (add_le_add_left h v))
  /-- Left interleaving triangle identity at `p`. -/
  φ_ψ : ∀ p : P,
    φ p ≫ ψ (p + v) =
      F.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))
  /-- Right interleaving triangle identity at `p`. -/
  ψ_φ : ∀ p : P,
    ψ p ≫ φ (p + v) =
      G.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))

attribute [reassoc] Interleaving.naturality_φ Interleaving.naturality_ψ
attribute [reassoc (attr := simp)] Interleaving.φ_ψ Interleaving.ψ_φ

/-- Forward shift natural transformation `F ⟶ shiftFunctor v ⋙ G` of a `v`-interleaving. -/
@[expose]
def Interleaving.φNatTrans {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) :
    F ⟶ Preorder.shiftFunctor v ⋙ G where
  app p := I.φ p
  naturality {_ _} f := I.naturality_φ f.le

/-- Definitional unfolding of `PaperLib.CategoryTheory.Interleaving.φNatTrans`. -/
lemma Interleaving.φNatTrans_def {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) :
    I.φNatTrans =
      { app := fun p ↦ I.φ p, naturality := fun {_ _} f ↦ I.naturality_φ f.le } := rfl

/-- Component at `p` of `PaperLib.CategoryTheory.Interleaving.φNatTrans`. -/
@[simp, grind =] lemma Interleaving.φNatTrans_app {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (p : P) :
    I.φNatTrans.app p = I.φ p := rfl

/-- Backward shift natural transformation `G ⟶ shiftFunctor v ⋙ F` of a `v`-interleaving. -/
@[expose]
def Interleaving.ψNatTrans {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) :
    G ⟶ Preorder.shiftFunctor v ⋙ F where
  app p := I.ψ p
  naturality {_ _} f := I.naturality_ψ f.le

/-- Definitional unfolding of `PaperLib.CategoryTheory.Interleaving.ψNatTrans`. -/
lemma Interleaving.ψNatTrans_def {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) :
    I.ψNatTrans =
      { app := fun p ↦ I.ψ p, naturality := fun {_ _} f ↦ I.naturality_ψ f.le } := rfl

/-- Component at `p` of `PaperLib.CategoryTheory.Interleaving.ψNatTrans`. -/
@[simp, grind =] lemma Interleaving.ψNatTrans_app {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (p : P) :
    I.ψNatTrans.app p = I.ψ p := rfl

/-- Constructs a `v`-interleaving from bundled shift natural transformations
`φ : F ⟶ shiftFunctor v ⋙ G` and `ψ : G ⟶ shiftFunctor v ⋙ F` satisfying the triangle
identities. -/
@[expose]
def Interleaving.ofNatTransPair {F G : P ⥤ C} {v : P} (hv : 0 ≤ v)
    (φ : F ⟶ Preorder.shiftFunctor v ⋙ G)
    (ψ : G ⟶ Preorder.shiftFunctor v ⋙ F)
    (hφψ : ∀ p : P,
      φ.app p ≫ ψ.app (p + v) =
        F.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))))
    (hψφ : ∀ p : P,
      ψ.app p ≫ φ.app (p + v) =
        G.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))) :
    Interleaving F G hv where
  φ p := φ.app p
  ψ p := ψ.app p
  naturality_φ h := φ.naturality (homOfLE h)
  naturality_ψ h := ψ.naturality (homOfLE h)
  φ_ψ := hφψ
  ψ_φ := hψφ

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.ofNatTransPair`. -/
@[simp, grind =] lemma Interleaving.ofNatTransPair_φ {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (φ : F ⟶ Preorder.shiftFunctor v ⋙ G) (ψ : G ⟶ Preorder.shiftFunctor v ⋙ F)
    {hφψ : ∀ p : P,
      φ.app p ≫ ψ.app (p + v) =
        F.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))}
    {hψφ : ∀ p : P,
      ψ.app p ≫ φ.app (p + v) =
        G.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))}
    (p : P) :
    (Interleaving.ofNatTransPair hv φ ψ hφψ hψφ).φ p = φ.app p := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.ofNatTransPair`. -/
@[simp, grind =] lemma Interleaving.ofNatTransPair_ψ {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (φ : F ⟶ Preorder.shiftFunctor v ⋙ G) (ψ : G ⟶ Preorder.shiftFunctor v ⋙ F)
    {hφψ : ∀ p : P,
      φ.app p ≫ ψ.app (p + v) =
        F.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))}
    {hψφ : ∀ p : P,
      ψ.app p ≫ φ.app (p + v) =
        G.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))}
    (p : P) :
    (Interleaving.ofNatTransPair hv φ ψ hφψ hψφ).ψ p = ψ.app p := rfl

/-- Reflexive `0`-interleaving of any persistence functor `F : P ⥤ C` with itself. -/
@[expose]
def Interleaving.refl (F : P ⥤ C) : Interleaving F F (le_refl (0 : P)) where
  φ p := F.map (homOfLE (add_zero p).symm.le)
  ψ p := F.map (homOfLE (add_zero p).symm.le)
  naturality_φ _ := by simp only [← F.map_comp, homOfLE_comp]
  naturality_ψ _ := by simp only [← F.map_comp, homOfLE_comp]
  φ_ψ _ := by simp only [← F.map_comp, homOfLE_comp]
  ψ_φ _ := by simp only [← F.map_comp, homOfLE_comp]

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.refl`. -/
@[simp, grind =] lemma Interleaving.refl_φ (F : P ⥤ C) (p : P) :
    (Interleaving.refl F).φ p = F.map (homOfLE (add_zero p).symm.le) := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.refl`. -/
@[simp, grind =] lemma Interleaving.refl_ψ (F : P ⥤ C) (p : P) :
    (Interleaving.refl F).ψ p = F.map (homOfLE (add_zero p).symm.le) := rfl

/-- Canonical `0`-interleaving induced by a natural isomorphism `e : F ≅ G`. -/
@[expose]
def Interleaving.ofIso {F G : P ⥤ C} (e : F ≅ G) : Interleaving F G (le_refl (0 : P)) where
  φ p := e.hom.app p ≫ G.map (homOfLE (add_zero p).symm.le)
  ψ p := e.inv.app p ≫ F.map (homOfLE (add_zero p).symm.le)
  naturality_φ h := by
    rw [← Category.assoc, e.hom.naturality (homOfLE h), Category.assoc, Category.assoc,
      ← G.map_comp, ← G.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ h := by
    rw [← Category.assoc, e.inv.naturality (homOfLE h), Category.assoc, Category.assoc,
      ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp]
  φ_ψ p := by
    rw [Category.assoc, ← Category.assoc (G.map _),
      e.inv.naturality (homOfLE (add_zero p).symm.le), Category.assoc,
      ← Category.assoc (e.hom.app p), e.hom_inv_id_app, Category.id_comp,
      ← F.map_comp, homOfLE_comp]
  ψ_φ p := by
    rw [Category.assoc, ← Category.assoc (F.map _),
      e.hom.naturality (homOfLE (add_zero p).symm.le), Category.assoc,
      ← Category.assoc (e.inv.app p), e.inv_hom_id_app, Category.id_comp,
      ← G.map_comp, homOfLE_comp]

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.ofIso`. -/
@[simp, grind =] lemma Interleaving.ofIso_φ {F G : P ⥤ C} (e : F ≅ G) (p : P) :
    (Interleaving.ofIso e).φ p = e.hom.app p ≫ G.map (homOfLE (add_zero p).symm.le) := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.ofIso`. -/
@[simp, grind =] lemma Interleaving.ofIso_ψ {F G : P ⥤ C} (e : F ≅ G) (p : P) :
    (Interleaving.ofIso e).ψ p = e.inv.app p ≫ F.map (homOfLE (add_zero p).symm.le) := rfl

/-- Natural isomorphism `F ≅ G` reconstructed from a `0`-interleaving between `F` and `G`. -/
@[expose]
def Interleaving.toIso {F G : P ⥤ C} (I : Interleaving F G (le_refl (0 : P))) : F ≅ G where
  hom :=
    { app := fun p ↦ I.φ p ≫ G.map (homOfLE (add_zero p).le)
      naturality := fun {p q} f ↦ by
        simp_rw [Category.assoc]
        rw [← homOfLE_leOfHom f, I.naturality_φ_assoc f.le,
          ← G.map_comp, ← G.map_comp, homOfLE_comp, homOfLE_comp] }
  inv :=
    { app := fun p ↦ I.ψ p ≫ F.map (homOfLE (add_zero p).le)
      naturality := fun {p q} f ↦ by
        simp_rw [Category.assoc]
        rw [← homOfLE_leOfHom f, I.naturality_ψ_assoc f.le,
          ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp] }
  hom_inv_id := by
    ext p
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
    rw [I.naturality_ψ_assoc (add_zero p).le, I.φ_ψ_assoc,
      ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp,
      Subsingleton.elim (homOfLE _) (𝟙 p), F.map_id]
  inv_hom_id := by
    ext p
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
    rw [I.naturality_φ_assoc (add_zero p).le, I.ψ_φ_assoc,
      ← G.map_comp, ← G.map_comp, homOfLE_comp, homOfLE_comp,
      Subsingleton.elim (homOfLE _) (𝟙 p), G.map_id]

/-- Forward natural isomorphism component at `p` of `PaperLib.CategoryTheory.Interleaving.toIso`. -/
@[simp, grind =]
lemma Interleaving.toIso_hom_app {F G : P ⥤ C} (I : Interleaving F G (le_refl (0 : P))) (p : P) :
    I.toIso.hom.app p = I.φ p ≫ G.map (homOfLE (add_zero p).le) := rfl

/-- Inverse natural isomorphism component at `p` of `PaperLib.CategoryTheory.Interleaving.toIso`. -/
@[simp, grind =]
lemma Interleaving.toIso_inv_app {F G : P ⥤ C} (I : Interleaving F G (le_refl (0 : P))) (p : P) :
    I.toIso.inv.app p = I.ψ p ≫ F.map (homOfLE (add_zero p).le) := rfl

/-- Reconstructing a natural isomorphism from the `0`-interleaving of `e : F ≅ G` recovers `e`. -/
@[simp] theorem Interleaving.toIso_ofIso {F G : P ⥤ C} (e : F ≅ G) :
    (Interleaving.ofIso e).toIso = e := by
  refine Iso.ext <| NatTrans.ext <| funext fun p ↦ ?_
  rw [Interleaving.toIso_hom_app, Interleaving.ofIso_φ, Category.assoc, ← G.map_comp,
    homOfLE_comp, Subsingleton.elim (homOfLE _) (𝟙 p), G.map_id, Category.comp_id]

/-- Constructing the `0`-interleaving associated to `I.toIso` recovers the `0`-interleaving `I`. -/
@[simp] theorem Interleaving.ofIso_toIso {F G : P ⥤ C} (I : Interleaving F G (le_refl (0 : P))) :
    Interleaving.ofIso I.toIso = I := by
  ext p
  · rw [Interleaving.ofIso_φ, Interleaving.toIso_hom_app, Category.assoc, ← G.map_comp,
      homOfLE_comp, Subsingleton.elim (homOfLE _) (𝟙 (p + 0)), G.map_id, Category.comp_id]
  · rw [Interleaving.ofIso_ψ, Interleaving.toIso_inv_app, Category.assoc, ← F.map_comp,
      homOfLE_comp, Subsingleton.elim (homOfLE _) (𝟙 (p + 0)), F.map_id, Category.comp_id]

/-- Equivalence between `0`-interleavings of persistence functors `F, G : P ⥤ C` and natural
isomorphisms `F ≅ G`. -/
@[expose]
def Interleaving.zeroEquivIso (F G : P ⥤ C) :
    Interleaving F G (le_refl (0 : P)) ≃ (F ≅ G) where
  toFun := Interleaving.toIso
  invFun := Interleaving.ofIso
  left_inv := Interleaving.ofIso_toIso
  right_inv := Interleaving.toIso_ofIso

/-- Definitional unfolding of `PaperLib.CategoryTheory.Interleaving.zeroEquivIso`. -/
lemma Interleaving.zeroEquivIso_def (F G : P ⥤ C) :
    Interleaving.zeroEquivIso F G =
      { toFun := Interleaving.toIso
        invFun := Interleaving.ofIso
        left_inv := Interleaving.ofIso_toIso
        right_inv := Interleaving.toIso_ofIso } := rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.Interleaving.zeroEquivIso`. -/
@[simp] lemma Interleaving.zeroEquivIso_apply {F G : P ⥤ C}
    (I : Interleaving F G (le_refl (0 : P))) :
    Interleaving.zeroEquivIso F G I = I.toIso := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.Interleaving.zeroEquivIso`. -/
@[simp] lemma Interleaving.zeroEquivIso_symm_apply {F G : P ⥤ C} (e : F ≅ G) :
    (Interleaving.zeroEquivIso F G).symm e = Interleaving.ofIso e := rfl

/-- Two persistence functors `F G : P ⥤ C` admit a `0`-interleaving if and only if they are
naturally isomorphic. -/
theorem nonempty_interleaving_zero_iff_iso (F G : P ⥤ C) :
    Nonempty (Interleaving F G (le_refl (0 : P))) ↔ Nonempty (F ≅ G) :=
  (Interleaving.zeroEquivIso F G).nonempty_congr

/-- Symmetry of `v`-interleavings, swapping the forward and backward shift families. -/
@[expose]
def Interleaving.symm {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) :
    Interleaving G F hv where
  φ := I.ψ
  ψ := I.φ
  naturality_φ := I.naturality_ψ
  naturality_ψ := I.naturality_φ
  φ_ψ := I.ψ_φ
  ψ_φ := I.φ_ψ

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.symm`. -/
@[simp, grind =]
lemma Interleaving.symm_φ {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) (p : P) :
    I.symm.φ p = I.ψ p := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.symm`. -/
@[simp, grind =]
lemma Interleaving.symm_ψ {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) (p : P) :
    I.symm.ψ p = I.φ p := rfl

/-- Involution law for `PaperLib.CategoryTheory.Interleaving.symm`. -/
@[simp] lemma Interleaving.symm_symm {F G : P ⥤ C} {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) :
    I.symm.symm = I := rfl

/-- Equivalence `Interleaving F G hv ≃ Interleaving G F hv` induced by `Interleaving.symm`. -/
@[expose]
def Interleaving.symmEquiv (F G : P ⥤ C) {v : P} (hv : 0 ≤ v) :
    Interleaving F G hv ≃ Interleaving G F hv where
  toFun := Interleaving.symm
  invFun := Interleaving.symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.Interleaving.symmEquiv`. -/
@[simp]
lemma Interleaving.symmEquiv_apply {F G : P ⥤ C} {v : P} (hv : 0 ≤ v) (I : Interleaving F G hv) :
    Interleaving.symmEquiv F G hv I = I.symm := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.Interleaving.symmEquiv`. -/
@[simp] lemma Interleaving.symmEquiv_symm_apply {F G : P ⥤ C} {v : P} (hv : 0 ≤ v)
    (I : Interleaving G F hv) :
    (Interleaving.symmEquiv F G hv).symm I = I.symm := rfl

/-- Monotonicity of vector interleavings in the shift parameter: a `v`-interleaving promotes to a
`w`-interleaving whenever `v ≤ w`. -/
@[expose]
def Interleaving.mono {F G : P ⥤ C} {v w : P} {hv : 0 ≤ v} (hvw : v ≤ w)
    (I : Interleaving F G hv) : Interleaving F G (hv.trans hvw) where
  φ p := I.φ p ≫ G.map (homOfLE (add_le_add_right hvw p))
  ψ p := I.ψ p ≫ F.map (homOfLE (add_le_add_right hvw p))
  naturality_φ h := by
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc h, ← G.map_comp, ← G.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ h := by
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc h, ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp]
  φ_ψ p := by
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc (add_le_add_right hvw p), I.φ_ψ_assoc,
      ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp]
  ψ_φ p := by
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc (add_le_add_right hvw p), I.ψ_φ_assoc,
      ← G.map_comp, ← G.map_comp, homOfLE_comp, homOfLE_comp]

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.mono`. -/
@[simp, grind =] lemma Interleaving.mono_φ {F G : P ⥤ C} {v w : P} {hv : 0 ≤ v} (hvw : v ≤ w)
    (I : Interleaving F G hv) (p : P) :
    (I.mono hvw).φ p = I.φ p ≫ G.map (homOfLE (add_le_add_right hvw p)) := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.mono`. -/
@[simp, grind =] lemma Interleaving.mono_ψ {F G : P ⥤ C} {v w : P} {hv : 0 ≤ v} (hvw : v ≤ w)
    (I : Interleaving F G hv) (p : P) :
    (I.mono hvw).ψ p = I.ψ p ≫ F.map (homOfLE (add_le_add_right hvw p)) := rfl

/-- Triangle composition of vector interleavings: a `u`-interleaving between `F` and `G` followed
by a `w`-interleaving between `G` and `H` yields a `(u + w)`-interleaving between `F` and `H`. -/
@[expose]
def Interleaving.trans {F G H : P ⥤ C} {u w : P} {hu : 0 ≤ u} {hw : 0 ≤ w}
    (I₁ : Interleaving F G hu) (I₂ : Interleaving G H hw) :
    Interleaving F H (add_nonneg hu hw) where
  φ p := I₁.φ p ≫ I₂.φ (p + u) ≫ H.map (homOfLE (add_assoc p u w).le)
  ψ p :=
    I₂.ψ p ≫ I₁.ψ (p + w) ≫
      F.map (homOfLE ((add_right_comm p w u).trans (add_assoc p u w)).le)
  naturality_φ h := by
    simp_rw [Category.assoc]
    rw [I₁.naturality_φ_assoc h, I₂.naturality_φ_assoc (add_le_add_left h u),
      ← H.map_comp, ← H.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ h := by
    simp_rw [Category.assoc]
    rw [I₂.naturality_ψ_assoc h, I₁.naturality_ψ_assoc (add_le_add_left h w),
      ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp]
  φ_ψ p := by
    simp_rw [Category.assoc]
    rw [I₂.naturality_ψ_assoc (add_assoc p u w).le, I₂.φ_ψ_assoc,
      I₁.naturality_ψ_assoc (add_le_add_left (add_assoc p u w).le w),
      I₁.naturality_ψ_assoc ((le_add_of_nonneg_right hw).trans (le_add_of_nonneg_right hw)),
      I₁.φ_ψ_assoc]
    simp only [← F.map_comp, homOfLE_comp]
  ψ_φ p := by
    have hwu : p + w + u ≤ p + (u + w) :=
      ((add_right_comm p w u).trans (add_assoc p u w)).le
    simp_rw [Category.assoc]
    rw [I₁.naturality_φ_assoc hwu, I₁.ψ_φ_assoc,
      I₂.naturality_φ_assoc (add_le_add_left hwu u),
      I₂.naturality_φ_assoc ((le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right hu)),
      I₂.ψ_φ_assoc]
    simp only [← H.map_comp, homOfLE_comp]

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.trans`. -/
@[simp, grind =] lemma Interleaving.trans_φ {F G H : P ⥤ C} {u w : P} {hu : 0 ≤ u} {hw : 0 ≤ w}
    (I₁ : Interleaving F G hu) (I₂ : Interleaving G H hw) (p : P) :
    (I₁.trans I₂).φ p = I₁.φ p ≫ I₂.φ (p + u) ≫ H.map (homOfLE (add_assoc p u w).le) := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.trans`. -/
@[simp, grind =] lemma Interleaving.trans_ψ {F G H : P ⥤ C} {u w : P} {hu : 0 ≤ u} {hw : 0 ≤ w}
    (I₁ : Interleaving F G hu) (I₂ : Interleaving G H hw) (p : P) :
    (I₁.trans I₂).ψ p =
      I₂.ψ p ≫ I₁.ψ (p + w) ≫
        F.map (homOfLE ((add_right_comm p w u).trans (add_assoc p u w)).le) := rfl

end VectorInterleaving

section WhiskerRight

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- Right whiskering of a `v`-interleaving along any functor `L : C ⥤ D`. -/
@[expose]
def Interleaving.whiskerRight {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (L : C ⥤ D) :
    Interleaving (F ⋙ L) (G ⋙ L) hv where
  φ p := L.map (I.φ p)
  ψ p := L.map (I.ψ p)
  naturality_φ h := by simp only [Functor.comp_map, ← L.map_comp, I.naturality_φ h]
  naturality_ψ h := by simp only [Functor.comp_map, ← L.map_comp, I.naturality_ψ h]
  φ_ψ p := by simp only [Functor.comp_map, ← L.map_comp, I.φ_ψ p]
  ψ_φ p := by simp only [Functor.comp_map, ← L.map_comp, I.ψ_φ p]

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.whiskerRight`. -/
@[simp, grind =] lemma Interleaving.whiskerRight_φ {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (L : C ⥤ D) (p : P) :
    (I.whiskerRight L).φ p = L.map (I.φ p) := rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.Interleaving.whiskerRight`. -/
@[simp, grind =] lemma Interleaving.whiskerRight_ψ {F G : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (L : C ⥤ D) (p : P) :
    (I.whiskerRight L).ψ p = L.map (I.ψ p) := rfl

end WhiskerRight

section InterleavingDistance

variable {P : Type*} [AddCommMonoid P] [Preorder P]

/-- A monotone additive monoid homomorphism `σ : ℝ≥0 →+ P` maps every `δ : ℝ≥0` into the
nonnegative cone `{v : P | 0 ≤ v}`. -/
lemma monotone_shift_nonneg {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (δ : ℝ≥0) : 0 ≤ σ δ := by
  simpa only [map_zero] using hσ (zero_le : 0 ≤ δ)

variable [IsOrderedAddMonoid P] {C : Type*} [Category* C]

/-- Extended interleaving distance in `ℝ≥0∞` between persistence functors `F G : P ⥤ C` along a
monotone shift ray `σ : ℝ≥0 →+ P`, taking value `⊤` when no finite `σ δ`-interleaving exists. -/
@[expose]
noncomputable def interleavingDist (σ : ℝ≥0 →+ P) (hσ : Monotone σ) (F G : P ⥤ C) : ℝ≥0∞ :=
  sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | Nonempty (Interleaving F G (monotone_shift_nonneg hσ δ))})

/-- Definitional characterization of `PaperLib.CategoryTheory.interleavingDist` as an infimum in
`ℝ≥0∞`. -/
lemma interleavingDist_def (σ : ℝ≥0 →+ P) (hσ : Monotone σ) (F G : P ⥤ C) :
    interleavingDist σ hσ F G =
      sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
        {δ : ℝ≥0 | Nonempty (Interleaving F G (monotone_shift_nonneg hσ δ))}) := rfl

/-- Any `σ δ`-interleaving between `F` and `G` bounds `interleavingDist σ hσ F G` above by `δ`. -/
theorem interleavingDist_le_of_interleaving {σ : ℝ≥0 →+ P} {hσ : Monotone σ} {F G : P ⥤ C}
    {δ : ℝ≥0} (I : Interleaving F G (monotone_shift_nonneg hσ δ)) :
    interleavingDist σ hσ F G ≤ (δ : ℝ≥0∞) :=
  sInf_le ⟨δ, ⟨I⟩, rfl⟩

/-- Naturally isomorphic persistence functors `F ≅ G` have extended interleaving distance `0`. -/
theorem interleavingDist_eq_zero_of_iso (σ : ℝ≥0 →+ P) (hσ : Monotone σ) {F G : P ⥤ C}
    (e : F ≅ G) : interleavingDist σ hσ F G = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  simpa only [ENNReal.coe_zero] using
    interleavingDist_le_of_interleaving (hσ := hσ) (δ := 0)
      ((Interleaving.ofIso e).mono (map_zero σ).symm.le)

/-- Self-distance of any persistence functor under `PaperLib.CategoryTheory.interleavingDist` is
`0`. -/
@[simp] theorem interleavingDist_self (σ : ℝ≥0 →+ P) (hσ : Monotone σ) (F : P ⥤ C) :
    interleavingDist σ hσ F F = 0 :=
  interleavingDist_eq_zero_of_iso σ hσ (Iso.refl F)

/-- Symmetry of the extended interleaving distance:
`interleavingDist σ hσ F G = interleavingDist σ hσ G F`. -/
theorem interleavingDist_comm (σ : ℝ≥0 →+ P) (hσ : Monotone σ) (F G : P ⥤ C) :
    interleavingDist σ hσ F G = interleavingDist σ hσ G F := by
  have hset :
      {δ : ℝ≥0 | Nonempty (Interleaving F G (monotone_shift_nonneg hσ δ))} =
        {δ : ℝ≥0 | Nonempty (Interleaving G F (monotone_shift_nonneg hσ δ))} := by
    ext δ
    exact ⟨fun ⟨I⟩ ↦ ⟨I.symm⟩, fun ⟨I⟩ ↦ ⟨I.symm⟩⟩
  rw [interleavingDist_def, interleavingDist_def, hset]

/-- Whenever `interleavingDist σ hσ F G < ε`, there exists a strictly smaller shift parameter
`δ < ε` admitting a `σ δ`-interleaving between `F` and `G`. -/
theorem exists_lt_interleaving_of_interleavingDist_lt {σ : ℝ≥0 →+ P} {hσ : Monotone σ}
    {F G : P ⥤ C} {ε : ℝ≥0} (h : interleavingDist σ hσ F G < (ε : ℝ≥0∞)) :
    ∃ δ < ε, Nonempty (Interleaving F G (monotone_shift_nonneg hσ δ)) := by
  rw [interleavingDist_def, sInf_lt_iff] at h
  rcases h with ⟨_, ⟨δ, hI, rfl⟩, hδε⟩
  exact ⟨δ, ENNReal.coe_lt_coe.mp hδε, hI⟩

/-- Whenever `interleavingDist σ hσ F G < ε`, `F` and `G` admit a `σ ε`-interleaving. -/
theorem nonempty_interleaving_of_interleavingDist_lt {σ : ℝ≥0 →+ P} {hσ : Monotone σ}
    {F G : P ⥤ C} {ε : ℝ≥0} (h : interleavingDist σ hσ F G < (ε : ℝ≥0∞)) :
    Nonempty (Interleaving F G (monotone_shift_nonneg hσ ε)) := by
  obtain ⟨δ, hδε, ⟨I⟩⟩ := exists_lt_interleaving_of_interleavingDist_lt h
  exact ⟨I.mono (hσ hδε.le)⟩

private lemma ennreal_le_add_sInf {c a : ℝ≥0∞} {S : Set ℝ≥0∞} (h : ∀ b ∈ S, c ≤ a + b) :
    c ≤ a + sInf S := by
  by_contra! hlt
  generalize hs₀ : sInf S = s₀ at hlt
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hlt.ne_top le_self_add
  have hs : s₀ ≠ ⊤ := ne_top_of_le_ne_top hlt.ne_top le_add_self
  lift a to ℝ≥0 using ha
  lift s₀ to ℝ≥0 using hs
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hlt
  have hlt_s : sInf S < ((s₀ + r : ℝ≥0) : ℝ≥0∞) := by
    rw [hs₀, ENNReal.coe_lt_coe]
    exact lt_add_of_pos_right s₀ hr0
  obtain ⟨b, hbS, hb⟩ := sInf_lt_iff.mp hlt_s
  have hcb : c ≤ (a : ℝ≥0∞) + (s₀ : ℝ≥0∞) + (r : ℝ≥0∞) :=
    calc
      c ≤ (a : ℝ≥0∞) + b := h b hbS
      _ ≤ (a : ℝ≥0∞) + ((s₀ + r : ℝ≥0) : ℝ≥0∞) := add_le_add_right hb.le (a : ℝ≥0∞)
      _ = (a : ℝ≥0∞) + (s₀ : ℝ≥0∞) + (r : ℝ≥0∞) := by rw [ENNReal.coe_add, ← add_assoc]
  exact not_le_of_gt hr hcb

/-- Triangle inequality for the extended interleaving distance in `ℝ≥0∞`. -/
theorem interleavingDist_triangle (σ : ℝ≥0 →+ P) (hσ : Monotone σ) (F G H : P ⥤ C) :
    interleavingDist σ hσ F H ≤
      interleavingDist σ hσ F G + interleavingDist σ hσ G H := by
  rw [interleavingDist_def σ hσ F G, interleavingDist_def σ hσ G H, add_comm]
  refine ennreal_le_add_sInf fun x hx ↦ ?_
  rcases hx with ⟨δ₁, ⟨I₁⟩, rfl⟩
  rw [add_comm]
  refine ennreal_le_add_sInf fun y hy ↦ ?_
  rcases hy with ⟨δ₂, ⟨I₂⟩, rfl⟩
  rw [← ENNReal.coe_add]
  exact interleavingDist_le_of_interleaving ((I₁.trans I₂).mono (map_add σ δ₁ δ₂).symm.le)

/-- The extended interleaving distance equals `⊤` if and only if no `σ δ`-interleaving exists for
any finite shift parameter `δ : ℝ≥0`. -/
theorem interleavingDist_eq_top_iff {σ : ℝ≥0 →+ P} {hσ : Monotone σ} {F G : P ⥤ C} :
    interleavingDist σ hσ F G = ⊤ ↔
      ∀ δ : ℝ≥0, IsEmpty (Interleaving F G (monotone_shift_nonneg hσ δ)) := by
  rw [interleavingDist_def, eq_top_iff, le_sInf_iff]
  refine ⟨fun h δ ↦ ⟨fun I ↦ ENNReal.not_top_le_coe (h (δ : ℝ≥0∞) ⟨δ, ⟨I⟩, rfl⟩)⟩, ?_⟩
  rintro h _ ⟨δ, ⟨I⟩, rfl⟩
  exact ((h δ).false I).elim

end InterleavingDistance

section WhiskerRightDistance

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- Functoriality (1-Lipschitz stability) of the extended interleaving distance under
postcomposition with any functor `L : C ⥤ D`. -/
theorem interleavingDist_whiskerRight_le (σ : ℝ≥0 →+ P) (hσ : Monotone σ)
    (F G : P ⥤ C) (L : C ⥤ D) :
    interleavingDist σ hσ (F ⋙ L) (G ⋙ L) ≤ interleavingDist σ hσ F G := by
  rw [interleavingDist_def σ hσ F G, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact interleavingDist_le_of_interleaving (I.whiskerRight L)

end WhiskerRightDistance

section DiagInterleavingDistance

variable {ι : Type*} {C : Type*} [Category* C]

/-- Canonical diagonal extended interleaving distance on the multiparameter poset `ι → ℝ`. -/
@[expose]
noncomputable def diagInterleavingDist (F G : Preorder.Diagram (ι → ℝ) C) : ℝ≥0∞ :=
  interleavingDist (Preorder.diagShiftRay ι) (Preorder.monotone_diagShiftRay ι) F G

/-- Definitional unfolding of `PaperLib.CategoryTheory.diagInterleavingDist`. -/
lemma diagInterleavingDist_def (F G : Preorder.Diagram (ι → ℝ) C) :
    diagInterleavingDist F G =
      interleavingDist (Preorder.diagShiftRay ι) (Preorder.monotone_diagShiftRay ι) F G := rfl

/-- Self-distance of any multiparameter persistence diagram under
`PaperLib.CategoryTheory.diagInterleavingDist` is `0`. -/
@[simp] theorem diagInterleavingDist_self (F : Preorder.Diagram (ι → ℝ) C) :
    diagInterleavingDist F F = 0 :=
  interleavingDist_self _ _ F

end DiagInterleavingDistance

section SeparationWitnesses

attribute [-instance] _root_.CategoryTheory.pi in
/-- Upper-orthant indicator persistence functor on the 2-parameter poset `Fin 2 → ℝ`, sending `p`
to `PLift (a ≤ p)` and order transitions to coordinatewise transitivity. -/
@[expose]
def upperOrthantFunctor (a : Fin 2 → ℝ) : Preorder.Diagram (Fin 2 → ℝ) Type where
  obj p := PLift (a ≤ p)
  map h := ↾fun x ↦ ⟨x.down.trans h.le⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Definitional unfolding of `PaperLib.CategoryTheory.upperOrthantFunctor`. -/
lemma upperOrthantFunctor_def (a : Fin 2 → ℝ) :
    upperOrthantFunctor a =
      { obj := fun p ↦ PLift (a ≤ p)
        map := fun h ↦ ↾fun x ↦ ⟨x.down.trans h.le⟩
        map_id := fun _ ↦ by ext; rfl
        map_comp := fun _ _ ↦ by ext; rfl } := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Object evaluation of `PaperLib.CategoryTheory.upperOrthantFunctor` at `p`. -/
@[simp, grind =] lemma upperOrthantFunctor_obj (a p : Fin 2 → ℝ) :
    (upperOrthantFunctor a).obj p = PLift (a ≤ p) := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Morphism action of `PaperLib.CategoryTheory.upperOrthantFunctor` on an order transition
`p ≤ q`. -/
@[simp] lemma upperOrthantFunctor_map (a : Fin 2 → ℝ) {p q : Fin 2 → ℝ} (h : p ≤ q) :
    (upperOrthantFunctor a).map (homOfLE h) = ↾fun x ↦ ⟨x.down.trans h⟩ := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Pointwise action of `PaperLib.CategoryTheory.upperOrthantFunctor` on `x : PLift (a ≤ p)` along
`p ≤ q`. -/
lemma upperOrthantFunctor_map_apply (a : Fin 2 → ℝ) {p q : Fin 2 → ℝ} (h : p ≤ q)
    (x : PLift (a ≤ p)) :
    (upperOrthantFunctor a).map (homOfLE h) x = ⟨x.down.trans h⟩ := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Canonical diagonal `c`-interleaving between `upperOrthantFunctor 0` and
`upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) c)` on `Fin 2 → ℝ`. -/
@[expose]
def interleavingUpperOrthantDiagShiftRay (c : ℝ≥0) :
    Interleaving (upperOrthantFunctor (0 : Fin 2 → ℝ))
      (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) c))
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c) where
  φ _ := ↾fun x ↦ ⟨fun i ↦ le_add_of_nonneg_left (x.down i)⟩
  ψ _ := ↾fun x ↦ ⟨fun i ↦ add_nonneg ((NNReal.coe_nonneg c).trans (x.down i))
    (NNReal.coe_nonneg c)⟩
  naturality_φ _ := by ext; rfl
  naturality_ψ _ := by ext; rfl
  φ_ψ _ := by ext; rfl
  ψ_φ _ := by ext; rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Definitional unfolding of `PaperLib.CategoryTheory.interleavingUpperOrthantDiagShiftRay`. -/
lemma interleavingUpperOrthantDiagShiftRay_def (c : ℝ≥0) :
    interleavingUpperOrthantDiagShiftRay c =
      { φ := fun _ ↦ ↾fun x ↦ ⟨fun i ↦ le_add_of_nonneg_left (x.down i)⟩
        ψ := fun _ ↦ ↾fun x ↦ ⟨fun i ↦ add_nonneg ((NNReal.coe_nonneg c).trans (x.down i))
          (NNReal.coe_nonneg c)⟩
        naturality_φ := fun _ ↦ by ext; rfl
        naturality_ψ := fun _ ↦ by ext; rfl
        φ_ψ := fun _ ↦ by ext; rfl
        ψ_φ := fun _ ↦ by ext; rfl } := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Forward shift component at `p` of
`PaperLib.CategoryTheory.interleavingUpperOrthantDiagShiftRay`. -/
@[simp, grind =] lemma interleavingUpperOrthantDiagShiftRay_φ (c : ℝ≥0) (p : Fin 2 → ℝ) :
    (interleavingUpperOrthantDiagShiftRay c).φ p =
      ↾fun x ↦ ⟨fun i ↦ le_add_of_nonneg_left (x.down i)⟩ := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Backward shift component at `p` of
`PaperLib.CategoryTheory.interleavingUpperOrthantDiagShiftRay`. -/
@[simp, grind =] lemma interleavingUpperOrthantDiagShiftRay_ψ (c : ℝ≥0) (p : Fin 2 → ℝ) :
    (interleavingUpperOrthantDiagShiftRay c).ψ p =
      ↾fun x ↦ ⟨fun i ↦ add_nonneg ((NNReal.coe_nonneg c).trans (x.down i))
        (NNReal.coe_nonneg c)⟩ := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Canonical diagonal `c`-interleaving between `upperOrthantFunctor a` and
`upperOrthantFunctor (a + Preorder.diagShiftRay (Fin 2) c)` on `Fin 2 → ℝ` for any basepoint `a`. -/
@[expose]
def interleavingUpperOrthantAddDiagShiftRay (a : Fin 2 → ℝ) (c : ℝ≥0) :
    Interleaving (upperOrthantFunctor a)
      (upperOrthantFunctor (a + Preorder.diagShiftRay (Fin 2) c))
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c) where
  φ _ := ↾fun x ↦ ⟨add_le_add_left x.down (Preorder.diagShiftRay (Fin 2) c)⟩
  ψ _ := ↾fun x ↦ ⟨(le_add_of_nonneg_right fun _ ↦ NNReal.coe_nonneg c).trans
    (x.down.trans (le_add_of_nonneg_right fun _ ↦ NNReal.coe_nonneg c))⟩
  naturality_φ _ := by ext; rfl
  naturality_ψ _ := by ext; rfl
  φ_ψ _ := by ext; rfl
  ψ_φ _ := by ext; rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Definitional unfolding of
`PaperLib.CategoryTheory.interleavingUpperOrthantAddDiagShiftRay`. -/
lemma interleavingUpperOrthantAddDiagShiftRay_def (a : Fin 2 → ℝ) (c : ℝ≥0) :
    interleavingUpperOrthantAddDiagShiftRay a c =
      { φ := fun _ ↦ ↾fun x ↦ ⟨add_le_add_left x.down (Preorder.diagShiftRay (Fin 2) c)⟩
        ψ := fun _ ↦ ↾fun x ↦ ⟨(le_add_of_nonneg_right fun _ ↦ NNReal.coe_nonneg c).trans
          (x.down.trans (le_add_of_nonneg_right fun _ ↦ NNReal.coe_nonneg c))⟩
        naturality_φ := fun _ ↦ by ext; rfl
        naturality_ψ := fun _ ↦ by ext; rfl
        φ_ψ := fun _ ↦ by ext; rfl
        ψ_φ := fun _ ↦ by ext; rfl } := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Forward shift component at `p` of
`PaperLib.CategoryTheory.interleavingUpperOrthantAddDiagShiftRay`. -/
@[simp, grind =]
lemma interleavingUpperOrthantAddDiagShiftRay_φ (a : Fin 2 → ℝ) (c : ℝ≥0) (p : Fin 2 → ℝ) :
    (interleavingUpperOrthantAddDiagShiftRay a c).φ p =
      ↾fun x ↦ ⟨add_le_add_left x.down (Preorder.diagShiftRay (Fin 2) c)⟩ := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- Backward shift component at `p` of
`PaperLib.CategoryTheory.interleavingUpperOrthantAddDiagShiftRay`. -/
@[simp, grind =]
lemma interleavingUpperOrthantAddDiagShiftRay_ψ (a : Fin 2 → ℝ) (c : ℝ≥0) (p : Fin 2 → ℝ) :
    (interleavingUpperOrthantAddDiagShiftRay a c).ψ p =
      ↾fun x ↦ ⟨(le_add_of_nonneg_right fun _ ↦ NNReal.coe_nonneg c).trans
        (x.down.trans (le_add_of_nonneg_right fun _ ↦ NNReal.coe_nonneg c))⟩ := rfl

attribute [-instance] _root_.CategoryTheory.pi in
/-- On the 2-parameter poset `Fin 2 → ℝ`, for every basepoint `a` and shift `c : ℝ≥0`, the diagonal
interleaving distance between `upperOrthantFunctor a` and
`upperOrthantFunctor (a + Preorder.diagShiftRay (Fin 2) c)` equals `c`. -/
theorem diagInterleavingDist_upperOrthantFunctor_add_diagShiftRay (a : Fin 2 → ℝ) (c : ℝ≥0) :
    diagInterleavingDist (upperOrthantFunctor a)
      (upperOrthantFunctor (a + Preorder.diagShiftRay (Fin 2) c)) = (c : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [diagInterleavingDist_def]
    exact interleavingDist_le_of_interleaving (interleavingUpperOrthantAddDiagShiftRay a c)
  · rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨I⟩, rfl⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact le_of_add_le_add_left (PLift.down (I.φ a ⟨le_rfl⟩) 0)

attribute [-instance] _root_.CategoryTheory.pi in
/-- Finite positive separation witness on `Fin 2 → ℝ` at basepoint `a`: shifting
`upperOrthantFunctor a` by `(1, 1)` produces diagonal interleaving distance `1`. -/
theorem diagInterleavingDist_upperOrthantFunctor_add_diagShiftRay_one (a : Fin 2 → ℝ) :
    diagInterleavingDist (upperOrthantFunctor a)
      (upperOrthantFunctor (a + Preorder.diagShiftRay (Fin 2) 1)) = 1 := by
  simpa only [ENNReal.coe_one] using
    diagInterleavingDist_upperOrthantFunctor_add_diagShiftRay a 1

attribute [-instance] _root_.CategoryTheory.pi in
/-- Infinite separation witness on `Fin 2 → ℝ` at basepoint `a`: the diagonal interleaving distance
between `upperOrthantFunctor a` and the constant `PEmpty`-valued persistence diagram equals `⊤`. -/
theorem diagInterleavingDist_upperOrthantFunctor_const_pempty_of_base (a : Fin 2 → ℝ) :
    diagInterleavingDist (upperOrthantFunctor a)
      ((@Functor.const (Fin 2 → ℝ)
        (_root_.Preorder.smallCategory (Fin 2 → ℝ)) Type _).obj PEmpty) = ⊤ := by
  rw [diagInterleavingDist_def, interleavingDist_eq_top_iff]
  intro δ
  exact ⟨fun I ↦ PEmpty.elim (I.φ a ⟨le_rfl⟩)⟩

attribute [-instance] _root_.CategoryTheory.pi in
/-- On the 2-parameter poset `Fin 2 → ℝ`, the diagonal interleaving distance between
`upperOrthantFunctor 0` and `upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) c)` equals `c`. -/
theorem diagInterleavingDist_upperOrthantFunctor_diagShiftRay (c : ℝ≥0) :
    diagInterleavingDist (upperOrthantFunctor (0 : Fin 2 → ℝ))
      (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) c)) = (c : ℝ≥0∞) := by
  simpa only [zero_add] using diagInterleavingDist_upperOrthantFunctor_add_diagShiftRay 0 c

attribute [-instance] _root_.CategoryTheory.pi in
/-- Finite positive separation witness on `Fin 2 → ℝ`: shifting the upper-orthant indicator functor
by `(1, 1)` produces diagonal interleaving distance `1`. -/
theorem diagInterleavingDist_upperOrthantFunctor_diagShiftRay_one :
    diagInterleavingDist (upperOrthantFunctor (0 : Fin 2 → ℝ))
      (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1)) = 1 := by
  simpa only [ENNReal.coe_one] using
    diagInterleavingDist_upperOrthantFunctor_diagShiftRay 1

attribute [-instance] _root_.CategoryTheory.pi in
/-- Infinite separation witness on `Fin 2 → ℝ`: the diagonal interleaving distance between
`upperOrthantFunctor 0` and the constant `PEmpty`-valued persistence diagram equals `⊤`. -/
theorem diagInterleavingDist_upperOrthantFunctor_const_pempty :
    diagInterleavingDist (upperOrthantFunctor (0 : Fin 2 → ℝ))
      ((@Functor.const (Fin 2 → ℝ)
        (_root_.Preorder.smallCategory (Fin 2 → ℝ)) Type _).obj PEmpty) = ⊤ :=
  diagInterleavingDist_upperOrthantFunctor_const_pempty_of_base 0

end SeparationWitnesses

end PaperLib.CategoryTheory

end
