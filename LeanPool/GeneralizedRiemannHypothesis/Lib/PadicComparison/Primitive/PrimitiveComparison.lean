/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.AlgebraicGeometry.PointsPi
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.SmoothBaseChange.SmoothBaseChange

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Primitive comparison and finiteness of mod p cohomology for smooth proper varieties. -/

@[expose] public section

namespace GRH

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor


open CategoryTheory TensorProduct Functor AlgebraTensorModule AlgebraicGeometry TotalH Function
  PadicTest Abelian.Ext ConcreteCategory Comparison DirectSum ULift CommRingCat Over
variable {p} [ThePrime p] {M} {R : CommRingCat} (Ω) [Field.{0} Ω] [Algebra R Ω] [Algebra Ω ℂ_[p]]

/-- Valuative criterion in a p-adic test: for Y proper over R and a p-adic test with ring S,
given a map Spec S → Spec R, restriction from the points of Y over R in S to those in S[1/p]
is bijective. -/
lemma PadicTest.bijective_generic_points {Y : Over (Spec R)} [IsProper Y.hom] (c :
  PadicTest) {a b r w} : Bijective ((uliftYoneda.{1} Y).map (.op (X := .mk b) (Y := .mk a) ⟨Spec.map
  (ofHom (algebraMap c.ProdRing c.GenericRing)), r,
  w⟩)) := have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  ⟨fun x y h ↦ down_injective
    (OverMorphism.ext (up.inj ((isProperOver_pointsToBase Y.hom).ext_of_jointly_injective
    _ (c.eq_zero_of_algebraMap_genericRing · <| · ()) fun _ ↦ congr(⟨$(h).down.left⟩)))), fun z ↦ by
    have H i := (CommSq.mk ((ofHom_comp ..).symm.trans (congr(ofHom $(IsLocalization.Away.lift_comp
      (S := c.GenericRing) (g :=
      (algebraMap _ (FractionRing (c.Cell i))).comp (Pi.evalRingHom _ i)) (p : c.ProdRing)
      (by simp [-map_natCast, IsCell.p_ne_zero]))).symm.trans (ofHom_comp ..)))).op.map Scheme.Spec
    have l i := ((UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1 ⟨_, _, _, _,
      (H i).horiz_comp ⟨z.down.w.trans w.symm⟩⟩).exists_lift.some
    refine (pointsPi_surjective (of <| c.Cell ·) _ (l · |>.l)).elim fun x e ↦ ⟨⟨homMk x
      (pointsPi_injective _ _ (funext fun i ↦ by
      simpa [pointsPi, ← congrFun e] using (l i).fac_right))⟩,
      down_injective (OverMorphism.ext
      (up.inj ((isProperOver_pointsToBase Y.hom).ext_of_jointly_injective _ (fun t h ↦
      ?_) fun i ↦ down_injective (((H i).w_assoc x).trans (congrFun e i ▸ (l i).fac_left :)))))⟩
    obtain ⟨r, u, rfl⟩ := exists_associated_localization t
    simp_all [← funext_iff, ← Pi.zero_def, (u.isUnit.map _).ne_zero]⟩

/-- For a scheme Y over R, the map Y(S) → Y(S[1/p]), natural in the p-adic test S; the hypothesis
`he` says that R → Ω → ℂ_p agrees with R → O_C → ℂ_p. -/
noncomputable def toGenericPoints [Algebra R OC] (he : ∀ r, algebraMap Ω ℂ_[p] (algebraMap R Ω r) =
  algebraMap R OC r) Y : testPoints Y ⟶ genericTestOver Ω ⋙ ObjectProperty.ι _ ⋙ algPointsOf Ω R
  Y := whiskerRight (H := _ ⋙ restrictAlg .. ⋙ restrictAlg R Ω) ⟨fun c ↦
  CommAlg.homOfRingHom _ (he · ▸ c.structMap_coe _ |>.symm), by
  intros; ext; symm; apply mapGeneric_algebraMap⟩ (algPointsOf R R Y)


private lemma isGood_freeAb_offClosedFibre {C : Type 1} [Category.{0, 1} C] {ℓ : ℕ}
    [InvertsPrime Ω ℓ] {g : C ⥤ TestOver Ω} (D : ComparedTheory g)
    {X : TestOver Ω ⥤ Type 1} :
    D.IsGood (freeAb X) ↔ D.IsGood (relFreeAb (offClosedFibre X)) := by
  have maximal : IsLocalRing.maximalIdeal Ω = (⊥ : Ideal Ω) :=
    IsLocalRing.maximalIdeal_eq_bot
  have empty : D.IsGood (freeAb (offClosedFibre X).toFunctor) :=
    (D.isGood_iff_of_isCohomEquiv (freeAb.map (Subfunctor.ι ⊥)) fun chart z ↦
      (z (U := .whisker (Y := (offClosedFibre X).toFunctor) ⊥ _) fun c y _ m ↦ by
        have top : Ideal.map (algebraMap Ω (chart.obj c).obj) (IsLocalRing.maximalIdeal Ω) = ⊤ :=
            y.property
        rw [maximal, Ideal.map_bot] at top
        exact (m.out.1 (eq_top_mono bot_le top)).elim).isCohomEquiv).1
      (D.isClosedClass_isGood.1 _ (freeAb.hom_ext nofun))
  exact D.isClosedClass_isGood.2 _ (relFreeAb.shortExact _).2 empty

private noncomputable def tilt_representable_iso [IsAlgClosed Ω] :
    tilt ⋙ reprBy (.of OFlat OFlat) ≅ genericTestOver Ω ⋙ reprBy (.ofSelf Ω) := by
  let toPoint : tilt ⋙ reprBy (.of OFlat OFlat) ⟶ pointFunctor PadicTest :=
    ⟨fun _ ↦ ↾fun _ ↦ ⟨⟩, by intros; rfl⟩
  have pointwise (c : PadicTest) : Bijective (toPoint.app c) := by
    constructor
    · intro a b _
      exact congrArg ULift.up (CommAlgCat.isInitialSelf.hom_ext a.down b.down)
    · rintro ⟨⟩
      exact ⟨⟨_root_.GRH.structureMap⟩, rfl⟩
  exact isoOfAppBijective toPoint pointwise ≪≫
    isoWhiskerLeft _ (isoOfAppBijective _ pointMap_ofSelf_bijective).symm

private noncomputable def primitive_base_iso [IsAlgClosed Ω] :
    CommAlgCat.of OFlat OFlat ≅ (TestOver.toTest Ω ⋙ oFlatLocConst).obj (.ofSelf Ω) :=
  CommAlgCat.isoMk (.ofBijective _ (Algebra.TensorProduct.includeLeft_bijective
    ((bijective_const_of_isDomain (B := .of Ω)).of_comp_left up_injective)))

private lemma mapped_composite_class {I J} [Category I] [Category J]
    (F : AbFunctor I ⥤ AbFunctor J) [IsExactFunctor F]
    {A B C : AbFunctor I} {D : AbFunctor J} (f : A ⟶ B) (g : B ⟶ C) (h : F.obj C ⟶ D) :
    homClass (F.map (f ≫ g) ≫ h) =
      comp (map F (homClass f)) (comp (map F (homClass g)) (homClass h)) := by
  rw [map_homClass, map_homClass, ← homClass_comp, ← homClass_comp, F.map_comp, Category.assoc]

private lemma lerayHirsch_of_sum_equiv {I J β} [Category I] [Category J]
    (F : AbFunctor I ⥤ AbFunctor J) [IsExactFunctor F]
    {N A B C : AbFunctor I} {D : AbFunctor J} (m : β → (A ⟶ B)) (g : B ⟶ C)
    (h : F.obj C ⟶ D) (θ : β → H (F.obj A) D 0)
    (coefficient : ∀ i, θ i = mk₀ (F.map (m i ≫ g) ≫ h))
    (e : (β →₀ TotalH N A) ≃+ TotalH N C)
    (push : ∀ i n (x : H N A n), e (.single i (.of _ n x)) =
      comp (comp (.of _ n x) (homClass (m i))) (homClass g)) :
    (lerayHirsch θ N).toAddMonoidHom =
      (mapThenComp F (homClass h)).comp e.toAddMonoidHom := by
  ext i n x : 3
  change lerayHirsch θ N (.single i (.of _ n x)) =
    mapThenComp F (homClass h) (e (.single i (.of _ n x)))
  rw [lerayHirsch_single, push, coefficient]
  change TotalH.comp (TotalH.map F (.of _ n x)) (homClass (F.map (m i ≫ g) ≫ h)) = _
  rw [mapped_composite_class]
  simp only [mapThenComp, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.flip_apply]
  erw [TotalH.map_comp_assoc, TotalH.map_comp_assoc]

omit [ThePrime p] [Algebra Ω ℂ_[p]] in
private lemma primitive_target_flatBaseChange (Y : Over (Spec R))
    [IsProper Y.hom] :
    FP (freeAb (ObjectProperty.ι (fun A : CommAlg Ω ↦ IsTest A) ⋙ algPointsOf Ω R Y)) :=
  (isAffinelyCovered_algPoints (ι := ObjectProperty.ι (fun A : CommAlg Ω ↦ IsTest A))
    (fun c ↦ c.property.isComparableRing) Y).hasFlatBaseChange

omit [ThePrime p] [Algebra Ω ℂ_[p]] in
private lemma primitive_source_flatBaseChange (Y : Over (Spec R))
    [IsProper Y.hom] :
    FP (freeAb (testIncl ⋙ geomPoints R Ω Y)) := by
  intro S T L _ _ _ _ _ _ _ _ Φ n
  exact (bijective_iff_of_comm_sq (baseChangeMap_pull (𝟙 _) _)
      (map_bijective bijective_id (isBijective_algToBaseChange Ω Y (moduleCoeff Φ) n))
      (by simpa using! isBijective_algToBaseChange ..)).2
    (primitive_target_flatBaseChange Ω Y ..)

omit [ThePrime p] [Algebra Ω ℂ_[p]] in
private lemma finite_primitive_component {prime : ℕ} [InvertsPrime Ω prime] (Y : Over (Spec R))
    (n : ℕ)
    (h : Finite (TotalH (freeAb (ObjectProperty.ι (fun A : CommAlg Ω ↦ IsTest A) ⋙
      algPointsOf Ω R Y)) (locConstAlong (𝟭 (TestOver Ω))))) :
    Finite (H (freeAb (testIncl ⋙ geomPoints R Ω Y)) (locConstCoeff ⟨ZMod prime⟩) n) :=
  (isBijective_algToBaseChange Ω Y (locConstCoeff ⟨ZMod prime⟩) n).finite_iff.2
    (h.of_injective _ (of_injective n))

private noncomputable def primitive_generic_points_iso [Algebra R OC]
    (he : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r)
    (Y : Over (Spec R)) [IsProper Y.hom] :=
  isoOfAppBijective (toGenericPoints Ω he Y) (·.bijective_generic_points)

/-- Primitive comparison. Let Ω be algebraically closed, Y proper with `IsCharted` over Ω, and
B ↦ B ⊗ M satisfy `IsAcyclicOnPerfect` (acyclic for tilting at every perfect O^♭-algebra). Then
ℤ[Y_Ω] satisfies `FP`, each Hⁿ(Y_Ω, 𝔽_p) is finite, and `primitiveMap` ⊗ M is bijective on
cohomology along Y(S) → Y_Ω(S[1/p]).

Known result: Primitive comparison theorem and period isomorphism. -/
lemma finite_and_primitive_comparison [IsAlgClosed Ω] (ac : IsAcyclicOnPerfect (moduleCoeff
  (tensorCoeff M))) Y [IsCharted Y Ω] [IsProper Y.hom] : let X := testIncl ⋙ geomPoints R Ω Y; FP
    (freeAb X) ∧ (∀ n, Finite (H (freeAb X) (locConstCoeff ⟨ZMod p⟩) n)) ∧
  ∀ [Algebra R OC] he, CoeffCompBij primitiveMap (freeAbMap (Y :=
    X) (toGenericPoints Ω he Y ≫ whiskerLeft _ (whiskerLeft _ (algToBaseChange Ω Y))))
    (tensorCoeff M) := by
  have := InvertsPrime.mk (NeZero.nat_of_neZero (algebraMap Ω ℂ_[p])).out.isUnit
  let := Module.restrictScalars (ZMod p) OFlat M
  let γ := isoWhiskerRight (NatIso.ofComponents (fun _ ↦ ((cancelBaseChange ..).symm ≪≫ₗ
    TensorProduct.comm ..).toModuleIso) fun _ ↦ ModuleCat.hom_ext tmul_ext :
    asModules (TestOver.toTest Ω ⋙ testIncl ⋙ locConstAlg) ⋙ tensorWith .. ≅ (_ ⋙ oFlatLocConst) ⋙
    tensorCoeff M) (moduleCoeff (𝟭 _))
  let b := Module.Free.chooseBasis (ZMod p) M
  let c : Comparison (TestOver.toTest Ω ⋙ oFlatLocConst ⋙ moduleCoeff (tensorCoeff M)) _ :=
    ⟨genericTestOver .., whiskerRight primitiveMap (moduleCoeff _)⟩
  let θ i := mk₀ (whiskerLeft _ (tensorWith.mk _ (b i) _ ≫ γ.hom) ≫ c.coeffHom)
  let D :=
    ComparedTheory.mk _ _ θ (hasLineFormula_tiltTheory _ ac) (hasLineFormula_locallyConstant Ω)
           -- M ⊗ L is a sum of copies of L
  have i {Y Y'} (h : FP (freeAb Y)) (u : Y' ≅ _ ⋙ Y) : IsLerayHirschBasis D.b (freeAb Y) ↔
    c.IsBijective (freeAbMap u.hom) := by
    let E := ((equivFinsuppOfBasisLeft b).symm ≪≫ₗ directSumRight ..).toAddEquiv.trans
      (congrAddEquiv (.trans (.ofBijective _ (h ..)) <| .ofBijective _ <|
      H.push_bijective_of_isIso γ.isIso_hom ·))
    have isomorphism : IsIso (freeAbMap u.hom) := (freeAb.mapIso u).isIso_hom
    erw [← bijective_total_iff_isBijective, (IsCohomEquiv.of_isIso _).bijective_totalH.of_comp_iff',
      ← E.bijective.of_comp_iff]
    refine .of_eq congr(Bijective $((?_ : (lerayHirsch ..).toAddMonoidHom =
      (mapThenComp ..).comp E.toAddMonoidHom)))
    let m index := tensorWith.mk OFlat (b index)
      (asModules (TestOver.toTest Ω ⋙ testIncl ⋙ locConstAlg))
    let Ψ : AbFunctor (TestOver Ω) ⥤ AbFunctor PadicTest := restrictAlong c.φ
    have coefficient index : θ index = mk₀ (Ψ.map (m index ≫ γ.hom) ≫ c.coeffHom) := rfl
    refine (lerayHirsch_of_sum_equiv (N := freeAb Y) Ψ m γ.hom c.coeffHom θ coefficient E ?_)
    intro index degree value
    simp only [← lof_eq_of (ZMod p), AddEquiv.trans_apply, AddEquiv.coe_mk, AddHom.toFun_eq_coe,
      LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap, LinearEquiv.invFun_eq_symm,
      LinearEquiv.trans_symm, LinearEquiv.symm_symm, Equiv.coe_fn_mk, LinearEquiv.trans_apply,
      equivFinsuppOfBasisLeft_symm_apply, tmul_zero, Finsupp.sum_single_index,
      directSumRight_tmul_lof, E]
    erw [DirectSum.map_of, ← of_comp_homClass, ← of_comp_homClass, DirectSum.lof_eq_of]
    rfl
  have k := D.mem_of_isClosedClass_of_isCharting D.isClosedClass_isGood
    (isGood_freeAb_offClosedFibre Ω D) ‹IsCharted ..›.exists_isCharting
    ⟨(i (hasFlatBaseChange_reprFunctor _) (tilt_representable_iso Ω)).2
      (.transfer (ac _) (bijective_of_isIso ((moduleCoeff _).map (primitive_base_iso Ω).hom))
    (by intros; erw [← (moduleCoeff
    _).map_comp_apply, ← map_comp_apply, CommAlgCat.isInitialSelf.hom_ext (_ ≫ _)]; rfl)),
    .of_surjective _ ((sectionEquiv ..).surjective.comp
    (bijective_const_of_isDomain (B := .of Ω)).2)⟩
  obtain ⟨basis, finite⟩ := k
  refine ⟨primitive_source_flatBaseChange Ω Y, ?_, ?_⟩
  · exact fun n ↦ finite_primitive_component Ω Y n finite
  · intro algebra e
    let u := primitive_generic_points_iso Ω e Y
    have target := (i (primitive_target_flatBaseChange Ω Y) u).1 basis
    have baseChange := isBijective_algToBaseChange Ω Y (oFlatLocConst ⋙ moduleCoeff (tensorCoeff M))
    exact baseChange.trans target
      (by
        apply freeAb.hom_ext
        intro test point
        let f := (ObjectProperty.ι (fun A : CommAlg Ω ↦ IsTest A)).whiskerLeft (algToBaseChange Ω Y)
        change (freeAb.map f).app ((genericTestOver Ω).obj test)
            ((freeAb.map u.hom).app test (.of point)) =
          (freeAb.map (toGenericPoints Ω e Y ≫ (genericTestOver Ω).whiskerLeft f)).app test
            (.of point)
        erw [freeAb.map_of])

end GRH
