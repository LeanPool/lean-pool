/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProjectiveLine.NormalizationPullback
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.GaloisTwist
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.PointClass

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Hodge–Tate image of dX/X is the units extension class mod (ker θ)². Cup product with
the Hodge–Tate image of a point class on P¹ is injective. -/

@[expose] public section

namespace GRH

open thickeningOver CategoryTheory CommAlgCat MvPolynomial NNRat TotalH PadicTest WittVector freeAb
  CategoryTheory.Functor


variable {p k} [Field k] [EmbeddedInQpBar p k]

/-- The morphism from ℤ[𝔸¹∖0] to the multiplicative group A ↦ A^× (written additively) on
k-algebras, sending [v] to the coordinate of v, a unit. -/
noncomputable def Gm.ofCoord : freeAb (@unimodular k _ 1).toFunctor ⟶ forget₂ .. ⋙ Gm :=
  desc (fun _ v ↦ ⟨(by
  simpa [unimodular, Set.range_unique] using v.property : IsUnit (v.val.down 0)).unit⟩)
    fun _ _ _ _ ↦ Gm.ext.2 rfl

/-- The morphism t ↦ 1 − μt from the additive group of T = R[1/p] to the units of B =
W(R^♭)[1/p]/(ker θ)², on p-adic tests with ring R; μ = [ε] − 1. -/
noncomputable def thickeningOver.oneSubMu : genericCoeff ⟶ thickeningOver ⋙ forget₂ .. ⋙ Gm :=
  ⟨fun c ↦ AddCommGrpCat.uliftFunctor.map
  (AddCommGrpCat.ofHom (MonoidHom.toAdditiveRight (.toHomUnits ⟨⟨(1 - mulMu c ·.toAdd), by
    change 1 - mulMu c 0 = 1
    rw [map_zero, sub_zero]⟩, by
    intro a b
    change 1 - mulMu c (a.toAdd + b.toAdd) =
      (1 - mulMu c a.toAdd) * (1 - mulMu c b.toAdd)
    have zero : mulMu c a.toAdd * mulMu c b.toAdd = 0 := by
      have product := mulMu_proj_mul c (mulMu c a.toAdd) b.toAdd
      erw [proj_mulMu, zero_mul, _root_.map_zero] at product
      exact product.symm
    have additive : mulMu c (a.toAdd + b.toAdd) = mulMu c a.toAdd + mulMu c b.toAdd :=
      _root_.map_add (mulMu c) a.toAdd b.toAdd
    rw [additive]
    linear_combination -zero⟩))), fun _ _ _ ↦ AddCommGrpCat.ext fun _ ↦
  Gm.ext.2 ((_root_.map_sub ..).trans (congrArg₂ _ (map_one _) (map_mulMu ..))).symm⟩

lemma thickeningOver.shortExact_oneSubMu : ∃ w,
  ShortComplex.ShortExact ⟨oneSubMu, whiskerRight proj _, w⟩ := by
  choose s i e using exact_mulMu_proj
  refine shortExact_of_app (fun c ⟨t⟩ ⟨u⟩ h ↦ ?_)
    (fun c ⟨u⟩ ↦ ?_) fun c ⟨u⟩ ↦ (s ..).elim fun _ h ↦
    ⟨⟨((IsNilpotent.isUnit_quotient_mk_iff ⟨2, c.ker_thickeningProj_sq⟩).1
      (.of_map (RingHom.quotientKerEquivOfSurjective (s c)) _ ⟨u, h.symm⟩)).unit⟩, Gm.ext.2 h⟩
  · have values : (1 : thickeningOver.obj c) - mulMu c t = 1 - mulMu c u := Gm.ext.1 h
    exact congrArg ULift.up (i c (sub_right_inj.1 values))
  · have image : proj c u.val = 1 ↔ ∃ t, 1 - mulMu c t = u.val := by
      let projection : thickeningOver.obj c →ₐ[k] genericOver.obj c := (proj c).hom
      have exactness : projection (1 - u.val) = 0 ↔
          ∃ t : genericOver.obj c, mulMu c t = 1 - u.val := e c (1 - u.val)
      rw [_root_.map_sub, _root_.map_one, sub_eq_zero, eq_comm (a := 1)] at exactness
      refine exactness.trans (exists_congr fun _ ↦ ?_)
      constructor <;> intro h <;> linear_combination -h
    constructor
    · intro h
      obtain ⟨t, ht⟩ := image.1 (Gm.ext.1 h)
      exact ⟨⟨t⟩, Gm.ext.2 ht⟩
    · rintro ⟨⟨t⟩, ht⟩
      exact Gm.ext.2 (image.2 ⟨t, Gm.ext.1 ht⟩)

private lemma pull_symbol_form_comp_contraction
    (ω : HodgeTest.sqZeroExt ⋙ freeAb.obj (unimodular (k := k) (d := 1)).toFunctor ⟶ hodgeCoeff)
    (hω : ∀ (c : HodgeTest k)
        (v : (unimodular (k := k) (d := 1)).toFunctor.obj (HodgeTest.sqZeroExt.obj c)),
      ∃ w : c.Index → c.baseAlg, (v.val.down 0).fst • w = (v.val.down 0).snd ∧
        ω.app c (.of v) = ⟨ExteriorAlgebra.ι c.baseAlg w⟩) :
    comp
      ((Comparison.restrict HodgeTatePair.toHodgeTest hodgeCoeff).pull
        (whiskerRight HodgeTatePair.toSqZero
          (freeAb.obj (unimodular (k := k) (d := 1)).toFunctor)) 0 (.mk₀ ω)).toTotalH
      (HodgeTatePair.contractionPow 1) =
    ((Comparison.restrict HodgeTatePair.toTest genericCoeff).pull
      (whiskerRight HodgeTatePair.toGeneric
        (freeAb.obj (unimodular (k := k) (d := 1)).toFunctor)) 1
      (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
        shortExact_oneSubMu.2.extClass)).toTotalH := by
  let N : CommAlg k ⥤ AddCommGrpCat := freeAb.obj (unimodular (k := k) (d := 1)).toFunctor
  let α : HodgeTatePair.pairAlg ⋙ N ⟶ HodgeTatePair.toHodgeTest ⋙ hodgeCoeff :=
    whiskerRight HodgeTatePair.toSqZero N ≫ HodgeTatePair.toHodgeTest.whiskerLeft ω
  simp only [Abelian.Ext.toTotalH, Comparison.pull, H.map, H.push, mapExtAddHom,
    whiskeringLeft_obj_obj, AddMonoidHom.coe_comp, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Function.comp_apply, Abelian.Ext.mapExactFunctor_mk₀, whiskeringLeft_obj_map,
    AddMonoidHom.flip_apply, Abelian.Ext.bilinearComp_apply_apply, Abelian.Ext.comp_mk₀_id,
    Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mapExactFunctor_comp, whiskerLeft_twice,
    Abelian.Ext.mapExactFunctor_extClass, Abelian.Ext.mk₀_comp_mk₀_assoc]
  change TotalH.comp (homClass α)
    (TotalH.comp HodgeTatePair.contractionCocycle.cohomClass (HodgeTatePair.contractionPow 0)) = _
  let D : Cocycle (HodgeTatePair.pairAlg ⋙ N) HodgeTatePair.formCoeff :=
    ⟨fun {c d} f ↦ α.app c ≫ HodgeTatePair.contractionCocycle.component f,
      by
        intro c d e f g
        change α.app c ≫ HodgeTatePair.contractionCocycle.component (f ≫ g) = _
        rw [HodgeTatePair.contractionCocycle.cocycle_comp]
        simp [Preadditive.comp_add, ↓NatTrans.naturality_assoc]⟩
  have natural : D.cohomClass.comp (homClass (𝟙 _)) =
      pullbackAlong α HodgeTatePair.contractionCocycle.cohomClass :=
    D.cohomClass_naturality _ α (𝟙 _) fun c d f ↦ (Category.comp_id _).symm
  rw [comp_assoc_of_eq natural.symm, comp_id]
  erw [← homClass_comp_of]
  refine Cocycle.cohomClass_comp_eq_extClass _
    (shortExact_oneSubMu.2.map_of_exact (restrictAlong _)) _ _
    (fun _ ↦ Gm.ofCoord _ ≫ Gm.map (CommRingCat.ofHom (.pullbackFst ..))) (fun X ↦ ?_)
    fun X Y f ↦ AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun ⟨⟨v⟩, hv⟩ ↦ ?_)
  · simp only [← Functor.map_comp, comp_obj, ShortComplex.map_X₃, whiskeringLeft_obj_obj,
      forget₂_commRingCat_obj, ShortComplex.map_X₂, AlgHom.toRingHom_eq_coe, ShortComplex.map_g,
      whiskeringLeft_obj_map, whiskerLeft_app, whiskerRight_app, Functor.comp_map,
      forget₂_commRingCat_map, Category.assoc, NatTrans.comp_app, associator_inv_app,
      associator_hom_app, Category.comp_id, Category.id_comp, NatTrans.naturality]
    congr with ⟨⟨b, t⟩, pullback⟩
    exact pullback
  · obtain ⟨w, scaling, coefficient⟩ :=
      hω (HodgeTatePair.toHodgeTest.obj X) ⟨_, unimodular.map (HodgeTatePair.toSqZero X) hv⟩
    let project : HodgeTatePair.formCoeff.obj Y ⟶ HodgeTatePair.scalarCoeff.obj Y :=
      AddCommGrpCat.uliftFunctor.map
        (AddCommGrpCat.ofHom ExteriorAlgebra.algebraMapInv.toAddMonoidHom)
    let values := project ≫ (oneSubMu (k := k)).app (HodgeTatePair.toTest.obj Y)
    have formValue : (D.component f) (.of ⟨⟨v⟩, hv⟩) =
        HodgeTatePair.contractionCocycle.component f
          ⟨ExteriorAlgebra.ι (HodgeTatePair.toHodgeTest.obj X).baseAlg w⟩ := by
      change HodgeTatePair.contractionCocycle.component f
        (ω.app (HodgeTatePair.toHodgeTest.obj X) (.of
          ⟨_, unimodular.map (HodgeTatePair.toSqZero X) hv⟩)) = _
      rw [coefficient]
    change _ = values (D.component f (.of ⟨⟨v⟩, hv⟩)) + _
    rw [formValue]
    simp only [values, project, ← Functor.map_comp, comp_obj, forget₂_commRingCat_obj,
      Subfunctor.toFunctor_obj, ShortComplex.map_X₂,
      whiskeringLeft_obj_obj, AlgHom.toRingHom_eq_coe, Functor.comp_map, forget₂_commRingCat_map,
      Category.assoc, AddCommGrpCat.hom_comp, AlgCat.forget₂_module_obj, ModuleCat.forget₂_obj,
      NatTrans.naturality_assoc, AddMonoidHom.coe_comp]
    erw [← sub_eq_iff_eq_add', Gm.ext]
    change _ * (1 - mulMu (HodgeTatePair.toTest.obj Y)
      (-ExteriorAlgebra.algebraMapInv (contraction f.2 (.ι _ w)))) = _ + _
    have unitValue : (Additive.toMul
        ((Gm.ofCoord (k := k)).app (HodgeTatePair.pairAlg.obj X) (.of ⟨⟨v⟩, hv⟩)).down).val =
        v 0 := by
      unfold Gm.ofCoord
      erw [freeAb.desc_of]
      exact IsUnit.unit_spec _
    erw [mul_one_sub, ← mulMu_proj_mul, proj.naturality_apply, unitValue,
      (v 0).property, ← scaling, map_smulₛₗ]
    have contracted : ExteriorAlgebra.algebraMapInv (contraction f.2 (ExteriorAlgebra.ι _ w)) =
        (f.2 w).1 := by
      have h := contraction_iota_mul f.2 w 1
      simpa [exteriorMapSnd, Algebra.smul_def] using congrArg
        ExteriorAlgebra.algebraMapInv h
    erw [contracted, mul_neg, _root_.map_neg, sub_neg_eq_add]
    congr 1
    let coordinate : X.PairRing :=
      (Additive.toMul
        ((Gm.ofCoord (k := k)).app (HodgeTatePair.pairAlg.obj X) (.of ⟨⟨v⟩, hv⟩)).down).val
    change thickeningOver.map f.fst coordinate.val.1 = thickeningOver.map f.fst (v 0).val.1
    exact congrArg (fun u : X.PairRing ↦ thickeningOver.map f.fst u.val.1) unitValue

private lemma origin_comp_oneSub_eq_zero (χ : Multiplicative ℚ →* OFlat) :
    origin ⟨true⟩ (pointFunctor PadicTest) ≫
      oneSub (charTwist χ <| cond ·.down (NNRat.coeHom : ℚ≥0 →+ ℚ) (-NNRat.coeHom)) = 0 := by
  apply freeAb.hom_ext
  intro c y
  let q : (twoDiscs.obj c) := ⟨⟨true⟩, ⟨evalZero (tilt.obj c)⟩⟩
  let twist (b : ULift.{1} Bool) :=
    charTwist χ (cond b.down (NNRat.coeHom : ℚ≥0 →+ ℚ) (-NNRat.coeHom))
  let δ : freeAb twoDiscs ⟶ freeAb twoDiscs := oneSub twist
  let z : freeAb (pointFunctor PadicTest) ⟶ freeAb twoDiscs := origin ⟨true⟩ _
  have target : (z.app c) (.of y) = .of q := by erw [freeAb.desc_of]
  change ((z ≫ δ).app c) (.of y) = _
  rw [NatTrans.comp_app]
  change (δ.app c) ((z.app c) (.of y)) = 0
  rw [target]
  erw [freeAb.desc_of]
  change FreeAddCommGroup.of q - FreeAddCommGroup.of
    ⟨q.1, ⟨charTwist χ (coeHom : ℚ≥0 →+ ℚ) ≫ q.2.down⟩⟩ = 0
  have twisted : charTwist χ (coeHom : ℚ≥0 →+ ℚ) ≫ q.2.down = q.2.down :=
    charTwist_comp_evalZero χ (coeHom : ℚ≥0 →+ ℚ)
  rw [twisted]
  exact sub_self _

private lemma oneSub_comp_eq_zero_of_fixed {B : ULift.{1} Bool → CommAlg OFlat}
    (Δ : ∀ i, B i ⟶ B i) {C : AbFunctor PadicTest}
    (F : freeAb (tiltPointsSum B) ⟶ C)
    (fixed : ∀ c (t : (tiltPointsSum B).obj c),
      F.app c (.of ⟨t.1, ⟨Δ t.1 ≫ t.2.down⟩⟩) = F.app c (.of t)) :
    oneSub Δ ≫ F = 0 := by
  apply freeAb.hom_ext
  intro c t
  change F.app c ((oneSub Δ).app c (.of t)) = 0
  erw [freeAb.desc_of, _root_.map_sub]
  exact sub_eq_zero.2 (fixed c t).symm

private lemma projFirst_map_generator {B : ULift.{1} Bool → CommAlg OFlat}
    {X : PadicTest ⥤ Type 1} (b : tilt ⋙ reprBy (B ⟨true⟩) ⟶ X)
    (c : PadicTest) (t : (tiltPointsSum B).obj c) :
    ((projFirst ≫ freeAb.map b).app c) (.of t) =
      match t with
      | ⟨⟨true⟩, u⟩ => .of (b.app c u)
      | ⟨⟨false⟩, _⟩ => 0 := by
  rcases t with ⟨⟨_ | _⟩, u⟩
  · change (freeAb.map b).app c (((projFirst (B := B)).app c) (.of ⟨⟨false⟩, u⟩)) = 0
    erw [freeAb.desc_of, _root_.map_zero]
  · change (freeAb.map b).app c (((projFirst (B := B)).app c) (.of ⟨⟨true⟩, u⟩)) = .of (b.app c u)
    have projection : ((projFirst (B := B)).app c) (.of ⟨⟨true⟩, u⟩) = .of u := by
      exact freeAb.desc_of _ _ c _
    exact (congrArg (fun v ↦ (freeAb.map b).app c v) projection).trans (freeAb.map_of b c u)

/-- For d = 1, λ₁[dT/T] is `restrictToPairs` of the boundary, for the pair (𝔸¹, 𝔸¹ ∖ 0), of the
pull-back along T of the extension 0 → R[1/p] → B^× → R[1/p]^× → 0, with B =
`thickeningOver`, first map t ↦ 1 − μt. -/
lemma hodgeTateMap_symbolClass : hodgeTateMap 1 symbolClass =
  restrictToPairs (((relFreeAb.shortExact _).2.map_of_exact (restrictAlong _)).extClass.comp
  (H.map _ (genericOver.whiskerLeft Gm.ofCoord) 1 shortExact_oneSubMu.2.extClass) rfl) := by
  obtain ⟨ω, hω, eω⟩ := symbolClass_one k
  have chain := (comp_assoc_of_eq
    (Comparison.pull_comp_restrictAlong (relFreeAb.shortExact unimodular).2.extClass (.mk₀ ω)
      (rfl : 1 + 0 = 1)) _).symm.trans
    ((congrArg _ (pull_symbol_form_comp_contraction ω hω)).trans
      (Comparison.pull_comp_restrictAlong (relFreeAb.shortExact unimodular).2.extClass _
        (rfl : 1 + 1 = 2)))
  simpa [eω, Abelian.Ext.mapExactFunctor_extClass, hodgeTateMap, restrictToPairs] using! chain

lemma thickeningOver.teichmullerLift_epsTilt c : teichmullerLift c (algebraMap _ _ epsTilt) = 1 +
    mulMu c 1 := by
  have lift : teichmullerLift (k := k) c (algebraMap OFlat (tilt.obj c) epsTilt) =
      algebraMap (WittVector p OFlat) c.Thickening (teichmuller p epsTilt) :=
    congrArg (algebraMap (WittVector p c.TiltRing) c.Thickening) (map_teichmuller ..).symm
  have scalar : mulMu c 1 = algebraMap (WittVector p OFlat) c.Thickening mu := by
    have atOne := mulMu_thickeningProj c (1 : c.Thickening)
    erw [_root_.map_one, mul_one] at atOne
    exact atOne
  rw [lift, scalar]
  simp only [mu, _root_.map_sub, _root_.map_one]
  exact ((add_comm (1 : c.Thickening) (_ - 1)).trans (sub_add_cancel _ _)).symm

seal genericAlg thickeningOver

private noncomputable def lineDiscCoordinates : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶
    thickeningOver (p := p) ⋙ affineSpace k 1 :=
    ⟨(↾fun t ↦ ⟨fun _ ↦ teichmullerLift · (t.down.hom (.single 1 1))⟩),
    by intros; ext; with_unfolding_all exact congr(⟨fun _ ↦ .mk _ $(.symm ((IsLocalization.map_eq
    (powers_le_comap_powers ..) _).trans (congrArg _ (map_teichmuller ..))))⟩)⟩

private lemma lineDiscCoordinates_invariant (c : PadicTest) (i : Bool)
    (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c) :
    let b := lineDiscCoordinates (p := p) (k := k) ≫ whiskerRight proj _
    b c ⟨charTwist epsPow (cond i coeHom (-coeHom)) ≫ t.down⟩ = b c t := by
    intro b
    let θ : Multiplicative ℚ →* genericOver.obj c :=
      (proj (k := k) c).hom.toRingHom.toMonoidHom.comp
        ((teichmullerLift c).comp ((algebraMap OFlat _).toMonoidHom.comp epsPow))
    let sign : Multiplicative ℚ := .ofAdd ((cond i coeHom (-coeHom) : ℚ≥0 →+ ℚ) 1)
    have kernel : sign ∈ θ.ker := by
      cases i <;> simp [θ, sign, teichmullerLift_epsTilt, proj_mulMu]
    change ULift.up (fun _ : Fin 1 ↦ proj c (teichmullerLift c
      (((charTwist epsPow (cond i (coeHom : ℚ≥0 →+ ℚ) (-coeHom)) ≫ t.down).hom)
        (.single 1 1)))) =
        ULift.up (fun _ : Fin 1 ↦ proj c (teichmullerLift c (t.down.hom (.single 1 1))))
    apply congrArg ULift.up
    funext j
    simp only [charTwist, RingHom.toMonoidHom_eq_coe, yoneda_obj_obj, CommAlgCat.hom_comp,
      ConcreteCategory.hom_ofHom, AlgHom.coe_comp, Function.comp_apply,
      AddMonoidAlgebra.lift_single,
      MonoidHom.mul_apply, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
      AddMonoidHom.coe_toMultiplicative, toAdd_ofAdd, AddMonoidAlgebra.of_apply, one_smul, map_mul,
      AlgHom.commutes]
    change θ sign * proj c (teichmullerLift c (t.down.hom (.single 1 1))) =
      proj c (teichmullerLift c (t.down.hom (.single 1 1)))
    rw [θ.mem_ker.mp kernel, one_mul]

private lemma lineDiscCoordinates_inverse (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt.obj c) :
    let A := lineDiscCoordinates (p := p) (k := k)
    (A c ⟨discToTorus coeHom ≫ t⟩).down 0 * (A c ⟨discToTorus (-coeHom) ≫ t⟩).down 0 = 1 := by
    intro A
    change teichmullerLift c (((discToTorus coeHom ≫ t).hom) (.single 1 1)) *
      teichmullerLift c (((discToTorus (-coeHom) ≫ t).hom) (.single 1 1)) = 1
    have exponent (g : ℚ≥0 →+ ℚ) :
        ((discToTorus g ≫ t).hom) (.single 1 1) = t.hom (.single (g 1) 1) := by
      change t.hom (AddMonoidAlgebra.mapDomain g (.single 1 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single]
    erw [exponent, exponent, ← _root_.map_mul (teichmullerLift c), ← _root_.map_mul t.hom]
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have exponents : (coeHom : ℚ≥0 →+ ℚ) 1 + (-(coeHom : ℚ≥0 →+ ℚ)) 1 = 0 := by simp
    rw [exponents, ← AddMonoidAlgebra.one_def, _root_.map_one, _root_.map_one]

private lemma lineDiscCoordinates_mulMu_twist (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt.obj c) :
    let A := lineDiscCoordinates (p := p) (k := k)
    (1 - mulMu c 1) * (A c ⟨discToTorus coeHom ≫ charTwist epsPow (.id ℚ) ≫ t⟩).down 0 =
      (A c ⟨discToTorus coeHom ≫ t⟩).down 0 := by
  intro A
  let θ : monoidAlg ℚ ⟶ tilt.obj c := t
  have pointValue :
      ((discToTorus coeHom ≫ charTwist epsPow (.id ℚ) ≫ θ).hom)
          (.single 1 1) =
        algebraMap OFlat (tilt.obj c) epsTilt * θ.hom (.single (1 : ℚ) 1) := by
    change θ.hom ((charTwist epsPow (.id ℚ)).hom
      (AddMonoidAlgebra.mapDomain (coeHom : ℚ≥0 →+ ℚ) (.single 1 1))) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    simp only [charTwist, RingHom.toMonoidHom_eq_coe, AddMonoidHom.toMultiplicative_id,
      MonoidHom.CompTriple.comp_eq, ConcreteCategory.hom_ofHom, AddMonoidHom.coe_ofClass,
      eq_nnratCast, cast_one, AddMonoidAlgebra.lift_single, MonoidHom.mul_apply,
      MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply, epsPow_one,
      AddMonoidAlgebra.of_apply, toAdd_ofAdd, one_smul, map_mul, AlgHom.commutes]
  have untwistedValue :
      ((discToTorus coeHom ≫ θ).hom) (.single 1 1) =
        θ.hom (.single (1 : ℚ) 1) := by
    change θ.hom (AddMonoidAlgebra.mapDomain (coeHom : ℚ≥0 →+ ℚ) (.single 1 1)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl
  change (1 - mulMu c 1) * teichmullerLift c
    (((discToTorus coeHom ≫ charTwist epsPow (.id ℚ) ≫ θ).hom) (.single 1 1)) =
      teichmullerLift c (((discToTorus coeHom ≫ θ).hom) (.single 1 1))
  rw [pointValue, untwistedValue, _root_.map_mul, teichmullerLift_epsTilt, ← mul_assoc]
  have zero : mulMu c 1 * mulMu c 1 = 0 := by
    have product := mulMu_proj_mul c (mulMu c 1) 1
    erw [proj_mulMu, zero_mul, _root_.map_zero] at product
    exact product.symm
  have factor : (1 - mulMu c 1) * (1 + mulMu c 1) = 1 := by
    linear_combination -zero
  rw [factor, one_mul]

private noncomputable def lineStandardChartMap :
    affineSpace k 1 ⟶ reprBy (projSpace.stdChart k 1 0).R :=
  ⟨fun _ ↦ ↾(⟨ofHom <| aeval ·.down⟩), by
    intros; ext; congrm ⟨ofHom $((comp_aeval ..).symm)⟩⟩

private noncomputable def lineDiscProjectiveMap :
    twoDiscs (p := p) ⟶ genericOver ⋙ projSpace k 1 :=
  let b := lineDiscCoordinates (p := p) (k := k) ≫ whiskerRight proj _
  sigma.desc fun i ↦ b ≫ whiskerLeft _
    (lineStandardChartMap ≫ pointMap (projSpace.stdChart k 1 (i.down.rec 1 0)).point)

private lemma lineGluing_false (c : PadicTest) (t : (tilt ⋙ reprBy (pointOrTorus ⟨false⟩)).obj c) :
      gluing.app c (.of ⟨⟨false⟩, t⟩) =
        .of (⟨⟨false⟩, ⟨evalZero _⟩⟩ : twoDiscs.obj c) := by
    erw [freeAb.desc_of]
    exact congrArg FreeAddCommGroup.of (congrArg (fun x ↦
      (⟨⟨false⟩, ⟨x⟩⟩ : twoDiscs.obj c)) (evalZero_comp _))
private lemma lineGluing_true (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
      gluing.app c (.of ⟨⟨true⟩, t⟩) =
        .of (⟨⟨false⟩, ⟨discToTorus (-coeHom) ≫ t.down⟩⟩ : twoDiscs.obj c) -
        .of (⟨⟨true⟩, ⟨discToTorus coeHom ≫ t.down⟩⟩ : twoDiscs.obj c) := freeAb.desc_of ..

private noncomputable def lineDiscLiftMap :
    freeAb (twoDiscs (p := p)) ⟶ genericOver ⋙ freeAb.obj (projSpace k 1) :=
  let φ := lineDiscProjectiveMap (p := p) (k := k)
  freeAb.map φ - origin ⟨false⟩ _ ≫ freeAb.map φ
private noncomputable def lineDiscOrigin (c : PadicTest (p := p)) : twoDiscs.obj c :=
  ⟨⟨false⟩, ⟨evalZero _⟩⟩
private lemma lineDiscLift_generator (c : PadicTest)
    (t : twoDiscs.obj c) :
    let φ := lineDiscProjectiveMap (p := p) (k := k)
    (lineDiscLiftMap (p := p) (k := k)).app c (.of t) =
        .of (φ.app c t) - .of (φ.app c (lineDiscOrigin c)) := by
    intro φ
    change (freeAb.map φ).app c (.of t) -
      (freeAb.map φ).app c ((origin ⟨false⟩ _).app c (.of t)) = _
    let mapφ := (freeAb.map φ).app c
    have mapValue (q : twoDiscs.obj c) :
        mapφ (.of q) = .of (φ.app c q) := freeAb.map_of φ c q
    have baseValue : (origin ⟨false⟩ twoDiscs).app c (.of t) = .of (lineDiscOrigin c) :=
      freeAb.desc_of ..
    exact congrArg₂ (· - ·) (mapValue t)
      ((congrArg (fun x ↦ mapφ x) baseValue).trans (mapValue (lineDiscOrigin c)))
private lemma lineDiscLift_gluing : gluing ≫ lineDiscLiftMap (p := p) (k := k) = 0 := by
    let A := lineDiscCoordinates (p := p) (k := k)
    let b := A ≫ whiskerRight proj _
    let liftMap := lineDiscLiftMap (p := p) (k := k)
    have liftGenerator := lineDiscLift_generator (p := p) (k := k)
    have U := lineDiscCoordinates_inverse (p := p) (k := k)
    have glueFalse := lineGluing_false (p := p)
    have glueTrue := lineGluing_true (p := p)
    apply freeAb.hom_ext
    rintro c ⟨⟨_ | _⟩, t⟩
    · change liftMap.app c (gluing.app c (.of ⟨⟨false⟩, t⟩)) = 0
      erw [glueFalse c t, liftGenerator]
      exact sub_self _
    · change liftMap.app c (gluing.app c (.of ⟨⟨true⟩, t⟩)) = 0
      erw [glueTrue c t, _root_.map_sub, liftGenerator, liftGenerator]
      apply sub_eq_zero.2
      congr 1
      apply congrArg FreeAddCommGroup.of
      apply projSpace.mk_eq_mk_iff_cross_mul.2
      let neg := (b c ⟨discToTorus (-coeHom) ≫ t.down⟩).down
      let pos := (b c ⟨discToTorus coeHom ≫ t.down⟩).down
      have prod : pos 0 * neg 0 = 1 := by
        have h := congrArg (proj c).hom (U c t.down)
        erw [_root_.map_mul, _root_.map_one] at h
        exact h
      change (∀ i j, (aeval neg ∘ Fin.insertNth 1 (1 : MvPolynomial (Fin 1) k) X) i *
        (aeval pos ∘ Fin.insertNth 0 (1 : MvPolynomial (Fin 1) k) X) j =
        (aeval pos ∘ Fin.insertNth 0 (1 : MvPolynomial (Fin 1) k) X) i *
        (aeval neg ∘ Fin.insertNth 1 (1 : MvPolynomial (Fin 1) k) X) j)
      have negCoordinate :
          (aeval neg) (@Fin.insertNth 1 (fun _ ↦ MvPolynomial (Fin 1) k) 1 1 X 0) =
            neg 0 := by
        change (aeval neg) (X 0) = neg 0
        exact aeval_X _ _
      have opposite : neg 0 * pos 0 = 1 := (mul_comm _ _).trans prod
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Function.comp_apply,
          Fin.insertNth_zero', Fin.mk_one, Fin.cons_one, aeval_X, Fin.cons_zero, map_one,
          Fin.insertNth_apply_same, mul_one, one_mul, negCoordinate, prod, opposite]

private noncomputable def lineDiscCoordinate (c : PadicTest)
    (t : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
    (unimodular (k := k) (d := 1)).toFunctor.obj (thickeningOver.obj c) :=
  ⟨lineDiscCoordinates c ⟨discToTorus coeHom ≫ t.down⟩,
    projSpace.span_eq_top_of_isUnit 0
      (.of_mul_eq_one _ (lineDiscCoordinates_inverse c t.down))⟩

private lemma lineDiscToda_thirdSquare
    (W : freeAb (tiltPointsSum pointOrTorus) ⟶ thickeningOver ⋙ freeAb unimodular.toFunctor)
    (Wtrue : ∀ (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c),
      W.app c (.of ⟨⟨true⟩, t⟩) = .of (lineDiscCoordinate c t))
    (ε : freeAb (tilt ⋙ reprBy (monoidAlg ℚ≥0)) ⟶ genericCoeff)
    (εgen : ∀ (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
      ε.app c (.of t) = ⟨(1 : genericAlg c)⟩) :
    oneSub (B := pointOrTorus) (fun ⟨i⟩ ↦
      i.rec (𝟙 (pointOrTorus ⟨false⟩)) (charTwist epsPow (.id ℚ))) ≫
        (-W ≫ whiskerLeft thickeningOver Gm.ofCoord) =
      gluing ≫ (projFirst (B := fun _ ↦ monoidAlg ℚ≥0) ≫ ε) ≫ oneSubMu := by
  have glueFalse := lineGluing_false (p := p)
  have glueTrue := lineGluing_true (p := p)
  let coordinate := lineDiscCoordinate (p := p) (k := k)
  let delta := oneSub (B := pointOrTorus) (fun ⟨i⟩ ↦
    i.rec (𝟙 (pointOrTorus ⟨false⟩)) (charTwist epsPow (.id ℚ)))
  let left := -W ≫ whiskerLeft thickeningOver Gm.ofCoord
  let right := projFirst (B := fun _ ↦ monoidAlg ℚ≥0) ≫ ε
  apply freeAb.hom_ext
  rintro c ⟨⟨_ | _⟩, t⟩
  · change left.app c (delta.app c (.of ⟨⟨false⟩, t⟩)) =
      oneSubMu.app c (right.app c (gluing.app c (.of ⟨⟨false⟩, t⟩)))
    let x : (tiltPointsSum pointOrTorus).obj c := ⟨⟨false⟩, t⟩
    have zero : delta.app c (.of x) = 0 := by
      erw [freeAb.desc_of]
      let y : (tiltPointsSum pointOrTorus).obj c :=
        ⟨⟨false⟩, ⟨(𝟙 (pointOrTorus ⟨false⟩)) ≫ t.down⟩⟩
      change FreeAddCommGroup.of x - FreeAddCommGroup.of y = 0
      have equal : y = x := congrArg (fun f : pointOrTorus ⟨false⟩ ⟶ tilt.obj c ↦
        (⟨⟨false⟩, ⟨f⟩⟩ : (tiltPointsSum pointOrTorus).obj c))
        (Category.id_comp t.down)
      rw [equal, sub_self]
    erw [zero, _root_.map_zero, glueFalse c t]
    change 0 = oneSubMu.app c (ε.app c ((projFirst (B := fun _ ↦ monoidAlg ℚ≥0)).app c
      (.of ⟨⟨false⟩, ⟨evalZero _⟩⟩)))
    erw [freeAb.desc_of, _root_.map_zero]
    exact (AddCommGrpCat.Hom.hom (oneSubMu.app c)).map_zero.symm
  · change left.app c (delta.app c (.of ⟨⟨true⟩, t⟩)) =
      oneSubMu.app c (right.app c (gluing.app c (.of ⟨⟨true⟩, t⟩)))
    let twisted : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c :=
      ⟨charTwist epsPow (.id ℚ) ≫ t.down⟩
    have deltaValue : delta.app c (.of ⟨⟨true⟩, t⟩) =
        .of ⟨⟨true⟩, t⟩ - .of ⟨⟨true⟩, twisted⟩ := freeAb.desc_of ..
    erw [deltaValue, glueTrue c t, _root_.map_sub, _root_.map_sub]
    change -(Gm.ofCoord.app (thickeningOver.obj c)) (W.app c (.of ⟨⟨true⟩, t⟩)) -
        -(Gm.ofCoord.app (thickeningOver.obj c)) (W.app c (.of ⟨⟨true⟩, twisted⟩)) = _
    erw [Wtrue c t, Wtrue c twisted, neg_sub_neg]
    let u : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c := ⟨discToTorus coeHom ≫ t.down⟩
    let v : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c := ⟨discToTorus (-coeHom) ≫ t.down⟩
    have rightFalse : right.app c (.of (⟨⟨false⟩, v⟩ : twoDiscs.obj c)) = 0 := by
      change ε.app c ((projFirst (B := fun _ ↦ monoidAlg ℚ≥0)).app c
        (.of ⟨⟨false⟩, v⟩)) = _
      erw [freeAb.desc_of, _root_.map_zero]
    have rightTrue : right.app c (.of (⟨⟨true⟩, u⟩ : twoDiscs.obj c)) =
        ⟨(1 : genericAlg c)⟩ := by
      change ε.app c ((projFirst (B := fun _ ↦ monoidAlg ℚ≥0)).app c
        (.of ⟨⟨true⟩, u⟩)) = _
      erw [freeAb.desc_of]
      exact εgen c u
    erw [rightFalse, rightTrue, zero_sub, _root_.map_neg]
    let unitOf (t : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
        (thickeningOver ⋙ forget₂ (CommAlg k) CommRingCat ⋙ Gm).obj c :=
      (Gm.ofCoord.app (thickeningOver.obj c)) (.of (coordinate c t))
    have addValue : (oneSubMu.app c) ⟨(1 : genericAlg c)⟩ + unitOf twisted = unitOf t := by
      apply Gm.ext.2
      change (1 - mulMu c _) *
          (Additive.toMul (unitOf twisted).down).val =
        (Additive.toMul (unitOf t).down).val
      unfold unitOf Gm.ofCoord
      erw [freeAb.desc_of, freeAb.desc_of, IsUnit.unit_spec, IsUnit.unit_spec]
      exact lineDiscCoordinates_mulMu_twist c t.down
    change unitOf twisted - unitOf t = -(oneSubMu.app c ⟨(1 : genericAlg c)⟩)
    rw [← addValue]
    abel

private lemma pullbackAlong_of_relative_chart {C : Type 1} [Category C]
    {B F M R U V : AbFunctor C} {n : ℕ}
    (sectionMap : M ⟶ U) (coordinateMap : U ⟶ M) (chartMap : U ⟶ V)
    (quotient : R ⟶ V) (j : B ⟶ M) (lift : B ⟶ R)
    (ξ : H V F n) (η : H M F n)
    (sectionIdentity : sectionMap ≫ coordinateMap = 𝟙 M)
    (agreement : H.map F chartMap n ξ = H.map F coordinateMap n η)
    (liftIdentity : lift ≫ quotient = j ≫ (sectionMap ≫ chartMap)) :
    pullbackAlong j η.toTotalH = pullbackAlong lift (H.map F quotient n ξ).toTotalH := by
  have localComparison : H.map F (sectionMap ≫ chartMap) n ξ = η := by
    rw [H.map_comp, agreement, ← H.map_comp, sectionIdentity, H.map_id]
  have equality : H.map F j n η = H.map F lift n (H.map F quotient n ξ) := by
    rw [← localComparison, ← H.map_comp, ← liftIdentity, H.map_comp]
  simpa only [Abelian.Ext.toTotalH, homClass_comp_of] using
    (congrArg Abelian.Ext.toTotalH equality)

private lemma relative_pairRestrictBijective {V : CommAlg k ⥤ Type 1}
    {U : Subfunctor V} [hV : IsChartCovered 1 V] (hU : IsOpenSub U) :
    PairRestrictBijective (relFreeAb U) := by
  -- Two out of three in the sequence `0 → ℤ[U] → ℤ[V] → relFreeAb U → 0`: the property holds for
  -- `ℤ[V]`, and for `ℤ[U]` since `U` is again covered by charts.
  have hU_charts : IsChartCovered 1 U.toFunctor := hV.comap U.ι (by simpa using hU)
  have h_closed : IsClosedClass fun N : CommAlg k ⥤ AddCommGrpCat ↦ PairRestrictBijective N :=
    (Comparison.restrict HodgeTatePair.toTest genericCoeff).isClosedClass HodgeTatePair.toGeneric
  exact (h_closed.2 _ (relFreeAb.shortExact U).2 hU_charts.pairRestrictBijective).1
    hV.pairRestrictBijective

open projSpace in
private lemma lineCoordinate_cutsOutLocus :
    CutsOutLocus (projSpace k 1) (ComesFromPoints {affinePoint 0 0})
      (stdChart k 1 0).point X := by
  intro A point
  simp only [ComesFromPoints, Set.mem_singleton_iff, exists_eq_left]
  erw [mk_eq_mk_iff_cross_mul]
  simp only [Ideal.span_le]
  have coordinate : (⇑(ConcreteCategory.hom point) ∘ Fin.cons 1 X) 1 = point (X 0) := rfl
  constructor
  · intro h a b
    have vanishes : point (X 0) = 0 := h (Set.mem_range_self 0)
    fin_cases a <;> fin_cases b <;> simp only [Nat.reduceAdd, Fin.isValue, Fin.insertNth_zero',
      Fin.zero_eta, structureMap, ConcreteCategory.hom_ofHom, Fin.insertNth_zero_right,
      Fin.mk_one, Function.comp_apply, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, map_zero, mul_zero, Pi.single_eq_same, map_one,
      one_mul, mul_one, zero_mul]
    · exact (coordinate.trans vanishes).symm
    · exact coordinate.trans vanishes
  · intro h
    have corner : (⇑(ConcreteCategory.hom point) ∘ Fin.cons 1 X) 1 = 0 := by
      simpa [Fin.insertNth] using! h 1 0
    have vanishes : point (X 0) = 0 := coordinate.symm.trans corner
    rintro _ ⟨i, rfl⟩
    have index : i = 0 := Subsingleton.elim _ _
    subst i
    exact vanishes

open projSpace in
private lemma exists_relative_linePointClass :
    ∃ ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2,
      hodgeTateMap 1 (pointClass 1 (affinePoint (k := k) (d := 1) 0 0)) =
        restrictToPairs
          (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
            2 ξT) ∧
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ lineCoordinate_cutsOutLocus.preimage_fieldLocus_not.le))
          2
          (relFreeAb.shortExact (unimodular (k := k) (d := 1))
            |>.2
            |>.map_of_exact (restrictAlong genericOver)
            |>.extClass.comp
              (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
                shortExact_oneSubMu.2.extClass)
              rfl) := by
  -- The class of the point comes from a relative class `ξ` that equals `[dX / X]` on the chart.
  obtain ⟨ξ, ⟨_, _, hξ_local⟩, hξ_point⟩ :
      ∃ ξ : HodgeH (relFreeAb (offPoints {affinePoint 0 0})) 1,
        IsLocalSymbol ξ (stdChart k 1 0).point (ComesFromPoints {affinePoint 0 0}) X 1 ∧
        IsPointSum {affinePoint 0 0} 1 ξ :=
    (stdChart k 1 0).exists_isLocalSymbol lineCoordinate_cutsOutLocus
      ((mk_mem_stdChart_iff _).mpr isUnit_one)
  obtain ⟨ξT, hξ⟩ : ∃ ξT, hodgeTateMap 1 ξ = restrictToPairs (n := 1 + 1) ξT :=
    (relative_pairRestrictBijective
      isOpenSub_offPoints).exists_hodgeTateMap_eq 1 ξ
  refine ⟨ξT, ?_, ?_⟩
  · -- `ξ` has multiplicity `1` at the point, so it maps to the point class.
    have h_point : HodgeH.map (relFreeAb.π _) ξ = pointClass 1 (affinePoint 0 0) :=
      hξ_point.map_eq_smul_pointClass.trans (one_smul k _)
    rw [← h_point, hodgeTateMap_map, hξ, restrictToPairs_map]
  · -- `restrictToPairs` is injective on the chart. By `hξ` and `hodgeTateMap_symbolClass`, it sends
    -- the two sides of the goal to `λ₁` of the two sides of `hξ_local`.
    apply (relative_pairRestrictBijective
      (hV := .comap _ (EtaleChart.isOpenSub _))
      (isOpenSub_offPoints.preimage _)).injective_restrictToPairs
    apply_fun hodgeTateMap 1 at hξ_local
    rw [one_smul, hodgeTateMap_map, hodgeTateMap_map, hξ, hodgeTateMap_symbolClass] at hξ_local
    rw [restrictToPairs_map]
    exact hξ_local.trans (restrictToPairs_map _ _).symm

private noncomputable def lineDiscWmap (k : Type) [Field k] [EmbeddedInQpBar p k] :
    freeAb (tilt ⋙ reprBy (monoidAlg ℚ)) ⟶
      thickeningOver ⋙ freeAb (unimodular (k := k) (d := 1)).toFunctor :=
  let A := lineDiscCoordinates (p := p) (k := k)
  let coordinate := lineDiscCoordinate (p := p) (k := k)
  desc (fun c t ↦ .of (coordinate c t))
      (by intros; exact .symm congr(.of $(Subtype.ext (A.naturality_apply ..).symm)))

private noncomputable def lineDiscW (k : Type) [Field k] [EmbeddedInQpBar p k] :=
  projFirst (B := pointOrTorus) ≫ lineDiscWmap (p := p) k

private lemma lineDiscToda_firstSquare :
    let W := lineDiscW (p := p) k
    let b := lineDiscCoordinates (k := k) ≫ whiskerRight proj _
    let V := projFirst (B := fun _ ↦ monoidAlg ℚ≥0) ≫ freeAb.map b
    (-W ≫ whiskerRight proj (freeAb unimodular.toFunctor)) ≫
      whiskerLeft genericOver (freeAb.map unimodular.ι) = gluing ≫ V := by
  let Wmap := lineDiscWmap (p := p) k
  let W := lineDiscW (p := p) k
  let coordinate := lineDiscCoordinate (p := p) (k := k)
  have Wfalse (c : PadicTest) (t : (tilt ⋙ reprBy (pointOrTorus ⟨false⟩)).obj c) :
      W.app c (.of ⟨⟨false⟩, t⟩) = 0 := by
    change Wmap.app c (((projFirst (B := pointOrTorus)).app c) (.of ⟨⟨false⟩, t⟩)) = _
    erw [freeAb.desc_of, _root_.map_zero]
  have Wtrue (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
      W.app c (.of ⟨⟨true⟩, t⟩) = .of (coordinate c t) := by
    change Wmap.app c (((projFirst (B := pointOrTorus)).app c) (.of ⟨⟨true⟩, t⟩)) = _
    have projValue : (projFirst (B := pointOrTorus)).app c (.of ⟨⟨true⟩, t⟩) =
        .of t := freeAb.desc_of _ _ c _
    erw [projValue]
    unfold Wmap lineDiscWmap
    exact freeAb.desc_of _ _ c t
  dsimp only
  let b := lineDiscCoordinates (k := k) ≫ whiskerRight proj _
  let V := projFirst (B := fun _ ↦ monoidAlg ℚ≥0) ≫ freeAb.map b
  have glueFalse := lineGluing_false (p := p)
  have glueTrue := lineGluing_true (p := p)
  apply freeAb.hom_ext
  rintro c ⟨⟨_ | _⟩, t⟩
  · change (freeAb.map unimodular.ι).app (genericOver.obj c)
      (((freeAb unimodular.toFunctor).map (proj.app c)) (-W.app c (.of ⟨⟨false⟩, t⟩))) =
      V.app c (gluing.app c (.of ⟨⟨false⟩, t⟩))
    erw [Wfalse c t, neg_zero, glueFalse c t]
    erw [projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨false⟩, ⟨evalZero _⟩⟩]
  · change (freeAb.map unimodular.ι).app (genericOver.obj c)
      (((freeAb unimodular.toFunctor).map (proj.app c)) (-W.app c (.of ⟨⟨true⟩, t⟩))) =
      V.app c (gluing.app c (.of ⟨⟨true⟩, t⟩))
    erw [Wtrue c t, glueTrue c t, _root_.map_sub]
    let u : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c := ⟨discToTorus coeHom ≫ t.down⟩
    let v : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c := ⟨discToTorus (-coeHom) ≫ t.down⟩
    erw [projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨false⟩, v⟩,
      projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨true⟩, u⟩, zero_sub,
      _root_.map_neg, _root_.map_neg]
    congr 1

private noncomputable def linePointUnit {X : PadicTest ⥤ Type 1} : freeAb X ⟶ genericCoeff :=
  desc (fun c _ ↦ ⟨(1 : genericAlg c)⟩)
    (by intros; exact congrArg _ (map_one (genericAlg.map _).hom').symm)

private lemma tensorPoint_linePointUnit_mul :
    tensorPoint (linePointUnit (X := pointFunctor PadicTest)) genericCoeff ≫
      (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing = 𝟙 genericCoeff := by
  ext c ⟨a⟩
  let value : genericAlg.obj c := a
  change (LinearMap.mul' ℤ (ULift (genericAlg.obj c)))
    (⟨value⟩ ⊗ₜ[ℤ] (linePointUnit (X := pointFunctor PadicTest)).app c (.of ⟨⟩)) = ⟨value⟩
  have unitValue : (linePointUnit (X := pointFunctor PadicTest)).app c (.of ⟨⟩) =
      (1 : ULift (genericAlg.obj c)) := by
    unfold linePointUnit
    erw [desc_of]
    rfl
  rw [unitValue, LinearMap.mul'_apply, mul_one]

open projSpace in
private lemma lineDiscToda_relativePullback
    {B : AbFunctor PadicTest} (j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1)))
    (ξ : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2)
    (lift : let b := lineDiscCoordinates (k := k) ≫ whiskerRight proj (affineSpace k 1)
      ∀ (Q R : AbFunctor PadicTest) (g : freeAb twoDiscs ⟶ Q) (r : Q ⟶ R)
        (s : (genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))) ⟶ R),
        gluing ≫ g = 0 →
        oneSub (B := fun _ ↦ monoidAlg ℚ≥0)
          (charTwist epsPow <| cond ·.down (coeHom : ℚ≥0 →+ ℚ) (-coeHom)) ≫ g = 0 →
        g ≫ r = (projFirst ≫ freeAb.map b) ≫
          genericOver.whiskerLeft (relFreeAb.π unimodular) ≫ s →
        ∃ t, t ≫ r = j ≫ s)
    (agreement : H.map genericCoeff
        (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξ =
      H.map genericCoeff
        (genericOver.whiskerLeft
          (relFreeAb.map _ (lineCoordinate_cutsOutLocus (k := k)).preimage_fieldLocus_not.le)) 2
          (((relFreeAb.shortExact (unimodular (d := 1))).2.map_of_exact
            (restrictAlong genericOver)).extClass.comp
              (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
                shortExact_oneSubMu.2.extClass) rfl)) :
    ∃ j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1),
      pullbackAlong j
        (((relFreeAb.shortExact unimodular).2.map_of_exact
          (restrictAlong genericOver)).extClass.comp
          (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1 shortExact_oneSubMu.2.extClass)
          rfl).toTotalH =
        pullbackAlong j' (H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0}))) 2 ξ).toTotalH := by
  let b := lineDiscCoordinates (k := k) ≫ whiskerRight proj (affineSpace k 1)
  let T := lineStandardChartMap (k := k)
  let φ := lineDiscProjectiveMap (p := p) (k := k)
  let V := projFirst (B := fun _ ↦ monoidAlg ℚ≥0) ≫ freeAb.map b
  have hX := lineCoordinate_cutsOutLocus (k := k)
  have g := lineDiscCoordinates_invariant (p := p) (k := k)
  have m A ψ := @relFreeAb.mk_eq_zero _ _ _ (offPoints {affinePoint 0 0}) A _ ((offPoints _).map ψ
    (a := (stdChart k 1 1).point)
    fun K ψ h ⟨_, rfl, e⟩ ↦ by have := h.nontrivial; simpa using (mk_mem_stdChart_iff ..).1 ⟨_, e⟩)
  let liftMap := lineDiscLiftMap (p := p) (k := k)
  let basePoint := lineDiscOrigin (p := p)
  have liftGenerator := lineDiscLift_generator (p := p) (k := k)
  have gluingLift := lineDiscLift_gluing (p := p) (k := k)
  have twistLift : oneSub (B := fun _ ↦ monoidAlg ℚ≥0)
      (charTwist epsPow <| cond ·.down (coeHom : ℚ≥0 →+ ℚ) (-coeHom)) ≫ liftMap = 0 := by
    apply oneSub_comp_eq_zero_of_fixed
    rintro c ⟨⟨i⟩, t⟩
    erw [liftGenerator, liftGenerator]
    apply congrArg (fun a : FreeAddCommGroup ((projSpace k 1).obj (genericOver.obj c)) ↦
      a - .of (φ.app c (basePoint c)))
    apply congrArg FreeAddCommGroup.of
    cases i
    · exact congrArg (fun v : (genericOver ⋙ affineSpace k 1).obj c ↦
        (T ≫ pointMap (stdChart k 1 1).point).app (genericOver.obj c) v) (g c false t)
    · exact congrArg (fun v : (genericOver ⋙ affineSpace k 1).obj c ↦
        (T ≫ pointMap (stdChart k 1 0).point).app (genericOver.obj c) v) (g c true t)
  let sectionMap : relFreeAb (unimodular (k := k) (d := 1)) ⟶
      relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point)) :=
    relFreeAb.map T fun _ v l ↦ hX.preimage_fieldLocus_not.ge _
      (.trans (congrArg _ (congrArg _ (funext (aeval_X _)))) l)
  let chartMap :
      relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point)) ⟶
        relFreeAb (offPoints {affinePoint 0 0}) :=
    relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl
  have offChartClass (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c) :
      relFreeAb.mk (offPoints {affinePoint 0 0}) (φ.app c ⟨⟨false⟩, t⟩) = 0 := by
    exact m (genericOver.obj c) (T.app (genericOver.obj c) (b.app c t)).down
  have baseClass (c : PadicTest) :
      relFreeAb.mk (offPoints {affinePoint 0 0}) (φ.app c (basePoint c)) = 0 :=
    offChartClass c ⟨evalZero _⟩
  obtain ⟨j', hj⟩ := by
    refine lift _ _ liftMap (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
      (genericOver.whiskerLeft (sectionMap ≫ chartMap)) gluingLift twistLift
      (freeAb.hom_ext ?_)
    rintro c ⟨⟨_ | _⟩, t⟩
    · change (relFreeAb.π (offPoints {affinePoint 0 0})).app (genericOver.obj c)
        (liftMap.app c (.of ⟨⟨false⟩, t⟩)) =
        ((genericOver.whiskerLeft
          (relFreeAb.π unimodular ≫ sectionMap ≫ chartMap)).app c)
          (V.app c (.of ⟨⟨false⟩, t⟩))
      erw [liftGenerator, _root_.map_sub,
        projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨false⟩, t⟩, _root_.map_zero]
      exact sub_eq_zero.2 ((offChartClass c t).trans (baseClass c).symm)
    · change (relFreeAb.π (offPoints {affinePoint 0 0})).app (genericOver.obj c)
        (liftMap.app c (.of ⟨⟨true⟩, t⟩)) =
        ((genericOver.whiskerLeft
          (relFreeAb.π unimodular ≫ sectionMap ≫ chartMap)).app c)
          (V.app c (.of ⟨⟨true⟩, t⟩))
      erw [liftGenerator, _root_.map_sub,
        projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨true⟩, t⟩]
      change relFreeAb.mk (offPoints {affinePoint 0 0}) (φ.app c ⟨⟨true⟩, t⟩) -
        relFreeAb.mk (offPoints {affinePoint 0 0}) (φ.app c (basePoint c)) = _
      rw [baseClass, sub_zero]
      rfl
  let coordinateMap :
      relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point)) ⟶
        relFreeAb (unimodular (k := k) (d := 1)) :=
    relFreeAb.map (pointMap ⟨X⟩) hX.preimage_fieldLocus_not.le
  have sectionIdentity : sectionMap ≫ coordinateMap = 𝟙 _ :=
    relFreeAb.hom_ext fun _ _ ↦
      congrArg (relFreeAb.mk unimodular ⟨·⟩) (funext (aeval_X _))
  exact ⟨j', pullbackAlong_of_relative_chart (genericOver.whiskerLeft sectionMap)
    (genericOver.whiskerLeft coordinateMap) (genericOver.whiskerLeft chartMap)
    (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0}))) j j' ξ _
    (by rw [← whiskerLeft_comp, sectionIdentity]; rfl) agreement
    (by exact hj)⟩

private lemma tensorPoint_pullback_comp {N F : AbFunctor PadicTest} [HasFlatValues F]
    (x : TotalH N F) {one : freeAb (pointFunctor PadicTest) ⟶ F} {mult : abTensor F F ⟶ F}
    (unit : tensorPoint one F ≫ mult = 𝟙 F) :
    pullbackAlong (tensorPoint one N)
      (TotalH.comp (TotalH.map (abTensor.flip F) x) (TotalH.homClass mult)) = x := by
  calc
    _ = TotalH.comp (TotalH.map (𝟭 _) x) (pullbackAlong (tensorPoint one F) (.homClass mult)) :=
      (TotalH.comp_assoc_of_sq (naturality ..) _).symm
    _ = x := by
      rw [TotalH.map_id, ← homClass_comp, unit]
      exact comp_id

private lemma cup_pullback_eq_zero {N F B W V : AbFunctor PadicTest}
    [HasFlatValues N] [HasFlatValues F] {b n : ℕ} (μ : abTensor F F ⟶ F)
    (x : H N F n) (u : H W F b) (v : H V F b) (j : B ⟶ W) (j' : B ⟶ V)
    (h : pullbackAlong j u.toTotalH = pullbackAlong j' v.toTotalH)
    (zero : _root_.GRH.cup μ x v (add_comm b n) = 0) :
    pullbackAlong ((abTensor N).map j)
      (TotalH.comp (TotalH.map (abTensor N) u.toTotalH)
        (TotalH.comp (TotalH.map (abTensor.flip F) x.toTotalH) (.homClass μ))) = 0 := by
  let Φ := abTensor N
  let m := TotalH.comp (TotalH.map (abTensor.flip F) x.toTotalH) (.homClass μ)
  calc
    _ = TotalH.comp (TotalH.map Φ (pullbackAlong j u.toTotalH)) m := by
      rw [TotalH.map_comp_assoc, map_homClass]
    _ = TotalH.comp (TotalH.map Φ (pullbackAlong j' v.toTotalH)) m :=
      congrArg (fun t ↦ TotalH.comp (TotalH.map Φ t) m) h
    _ = pullbackAlong (Φ.map j') (TotalH.comp (TotalH.map Φ v.toTotalH) m) := by
      rw [TotalH.map_comp_assoc, map_homClass]
    _ = pullbackAlong (Φ.map j') (_root_.GRH.cup μ x v (add_comm b n)).toTotalH :=
      congrArg _ ((comp_assoc_of_eq rfl _).trans (cup_of ..))
    _ = 0 := by
      rw [zero]
      exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- For k embedded in QBar_p, λ_1 of the class of [1:0] in ℙ¹ comes from a degree-2 class η on
p-adic tests such that x ↦ x × η has zero kernel on Ext^n(N, R[1/p]) for every flat-valued
abelian functor N and every n. -/
lemma projSpace.exists_hodgeTateMap_pointClass_line : ∃ η, hodgeTateMap 1 (pointClass 1
  (@affinePoint k _ 1 _ 0 0)) = restrictToPairs η ∧ ∀ {N n} [HasFlatValues N] (x : H N genericCoeff
  n), _root_.GRH.cup (genericAlg ⋙ forget₂ ..).mulPairing x η (add_comm 2 n) = 0 → x = 0 := by
  obtain ⟨ξT, pointClassComparison, agreement⟩ := exists_relative_linePointClass (k := k)
  refine ⟨_, pointClassComparison, fun {N n} _ x s ↦ ?_⟩
  let A := lineDiscCoordinates (p := p) (k := k)
  let b := A ≫ whiskerRight proj _
  have g := lineDiscCoordinates_invariant (p := p) (k := k)
  let coordinate := lineDiscCoordinate (p := p) (k := k)
  let Wmap := lineDiscWmap (p := p) k
  let W := lineDiscW (p := p) k
  have Wtrue (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
      W.app c (.of ⟨⟨true⟩, t⟩) = .of (coordinate c t) := by
    change Wmap.app c (((projFirst (B := pointOrTorus)).app c) (.of ⟨⟨true⟩, t⟩)) = _
    have projValue : (projFirst (B := pointOrTorus)).app c (.of ⟨⟨true⟩, t⟩) =
        .of t := freeAb.desc_of _ _ c _
    erw [projValue]
    unfold Wmap lineDiscWmap
    exact freeAb.desc_of _ _ c t
  let ε {X : PadicTest ⥤ Type 1} : freeAb X ⟶ genericCoeff := linePointUnit
  have relativeExact := (relFreeAb.shortExact (unimodular (k := k) (d := 1))).2.map_of_exact
    (restrictAlong genericOver)
  obtain ⟨_, _, j, _, _, J, I⟩ :=
    toda_squares (oneSub_comp_gluing epsPow) (origin ⟨true⟩) (origin_comp_oneSub_eq_zero epsPow)
      relativeExact shortExact_oneSubMu.2 (projFirst ≫ freeAb.map b)
      (-W ≫ whiskerLeft _ Gm.ofCoord) (projFirst ≫ ε) (whiskerLeft _ Gm.ofCoord)
      (-W ≫ whiskerRight proj _)
      (lineDiscToda_firstSquare (p := p) (k := k))
      (oneSub_comp_eq_zero_of_fixed _ _ (by
        intro c t
        rcases t with ⟨⟨i⟩, t⟩
        cases i
        · exact (projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c
            ⟨⟨false⟩, ⟨charTwist epsPow (-NNRat.coeHom) ≫ t.down⟩⟩).trans
              (projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨false⟩, t⟩).symm
        · exact (projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c
            ⟨⟨true⟩, ⟨charTwist epsPow NNRat.coeHom ≫ t.down⟩⟩).trans
              ((congrArg FreeAddCommGroup.of (g c true t)).trans
                (projFirst_map_generator (B := fun _ ↦ monoidAlg ℚ≥0) b c ⟨⟨true⟩, t⟩).symm)))
      (lineDiscToda_thirdSquare W Wtrue ε (fun c t ↦ freeAb.desc_of _ _ c t))
      (by
        as_aux_lemma =>
          apply freeAb.hom_ext
          rintro c ⟨⟨_ | _⟩, t⟩ <;> simp [W, lineDiscW, lineDiscWmap])
  obtain ⟨j', q⟩ := lineDiscToda_relativePullback j ξT (by exact J) agreement
  let multiplication : abTensor genericCoeff genericCoeff ⟶ genericCoeff :=
    (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing
  let m := TotalH.comp (TotalH.map (abTensor.flip genericCoeff) x.toTotalH)
    (.homClass multiplication)
  have productZero := cup_pullback_eq_zero multiplication x _ _ j j' q s
  have tensorUnit : tensorPoint (ε (X := pointFunctor PadicTest)) genericCoeff ≫
      multiplication = 𝟙 genericCoeff := tensorPoint_linePointUnit_mul
  have vanishing : pullbackAlong (tensorPoint (ε (X := pointFunctor PadicTest)) N) m = 0 := by
    have acyclic := subsingleton_coker_gluing isCohomEquiv_gluing_generic N
    have cancel := (I PadicTest (abTensor N) genericCoeff acyclic).1 _
      (tensorPoint (𝟙 _) N) m 0 (productZero.trans (map_zero _).symm)
    exact cancel.trans (map_zero _)
  have equal := tensorPoint_pullback_comp x.toTotalH tensorUnit
  exact DirectSum.of_injective n (equal.symm.trans (vanishing.trans (map_zero _).symm))

end GRH
