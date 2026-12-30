/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Places.DecompositionLocal
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProjectiveLine.NormalizationPullback
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.ChartedSchemes
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Primitive.PrimitivePeriods

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Smooth base change, stating that restriction to the generic fibre is bijective on
cohomology. Here it is proved for schemes covered by finitely many pieces étale over tori, not
assumed proper, over the valuation ring of a place above p of an algebraic closure of Q, with
constant coefficients F_ℓ and ℓ invertible. It is deduced from proper base change and duality on
products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2 (1973); Stacks Project Tag
0EYQ; for the route through the class of the diagonal Zavyalov, Poincaré duality in abstract
6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv 2410.08200).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Duality comparison globalised; smooth schemes over valuation rings keep cohomology on the
generic fibre. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry ObjectProperty Function Ideal nonZeroDivisors Algebra
  PrimeSpectrum CommRingCat Set Localization TensorProduct IsSmoothAt Comparison


section

variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A}
  (D : ComparedTheory g)

lemma ComparedTheory.mem_of_isClosedClass_of_isCharting [PreValuationRing A] {P} (c : IsClosedClass
  P) (b : ∀ {X}, P (freeAb X) ↔ D.IsGood (relFreeAb (offClosedFibre X))) {k} [CommRing k] [Algebra k
  A] {X} (T : ∃ V, @IsCharting k _ X V) (h : P (freeAb (reprBy (.ofSelf A)))) : P (freeAb ((ι _ ⋙
  restrictAlg k A) ⋙ X)) := T.elim fun V T ↦ b.2 ((D.isGood_iff_of_locally_bijective (V.whisker _).ι
  (T.1.whisker _ · · · · |>.imp (by simp; tauto))).1 (b.1 (T.2 _ (c.comap (restrictAlong _)) fun e
  _ ↦ ((c.comap (restrictAlong _)).of_bijective _ (pointMap_algBaseChange_unit_bijective _) (by
  choose a n d _ _ k using (exists_isStandardEtale_mvPolynomial (R := A) (p := @asIdeal (A ⊗[k] e.R)
    _ ·))
  have ⟨s, e⟩ := finite_cover_nhds (isOpen_basicOpen.mem_nhds ∘' n)
  exact b.2 ((D.isGood_iff_of_locally_bijective (⨆ p : s, testUnitLocus (a p)).ι fun c φ m M ↦
    (iUnion₂_eq_univ_iff.1 e (comap φ.down.hom'.toRingHom ⟨m, M.isPrime⟩)).elim fun _ ↦
      (⟨_, ·.2, by aesop⟩)).1
    (b.1 (c.freeAb_iSup {testUnitLocus (a p * f) | (p) (f)} (fun
      | _, ⟨p, f, rfl⟩ => ((fun x ↦ (k p).of_isLocalizationAway (Sₛ := Away x) x)
        (algebraMap _ _ f)).nonempty_standardEtalePresentation.elim fun P ↦ ⟨(c.iff_of_isIso
    (freeAb.map ((testUnitLocus.nonempty_iso_away _).some.inv ≫ (ι _).whiskerLeft (reprMap
    (CommAlgCat.isoMk ((P.equivRing.trans P.equivAwayAdjoinRoot).restrictScalars A)).hom) ≫
    (testUnitLocus.nonempty_iso_away _ _).some.hom))).1 (b.2 (D.isGood_standard_etale
    (b.1 (c.of_bijective _ pointMap_ofSelf_bijective h)) _ (MvPolynomial.finSuccEquiv ..))), fun _
    ⟨q, g, _⟩ ↦ ⟨p, f * a q * g, by aesop (add simp testUnitLocus)⟩⟩) (⟨·, 1, by simp⟩))))) :))))

end

variable {ℓ} [ThePrime ℓ] {R : CommRingCat} (A) [CommRing A] [Algebra R A] (Y : Over (Spec R))

/-- For Y over R, the map sending a point of Y over R in an A-algebra c to the point of the base
change Y_A given by it and the structure map A → c. -/
noncomputable def algToBaseChange : algPointsOf A R Y ⟶ forget₂ .. ⋙ geomPoints R A Y :=
  ⟨fun c ↦ ↾(⟨(⟨_⟩, ⟨ofHom _⟩), congr(⟨$(Spec.homEquiv.eq_symm_apply.1 ·.down.w)⟩)⟩), fun _ _ f ↦ by
  ext; exact baseChangeOf.ext rfl (f.hom'.commutes' · |>.symm)⟩

lemma isBijective_algToBaseChange F : (Comparison.restrict (TestOver.toTest A) F).IsBijective
  (freeAbMap (Y := testIncl ⋙ _) ((ι _).whiskerLeft (algToBaseChange A Y))) :=
  HasUnivPoints.isBijective fun c y ↦ by
    let algebra : Algebra A c.obj := y.val.2.down.hom'.toAlgebra
    let B : TestOver A := ⟨.of A c.obj, c.property⟩
    let x : (ι _ ⋙ algPointsOf A R Y).obj B :=
      ⟨Over.homMk _ (Spec.homEquiv.eq_symm_apply.2 congr($(y.property).down))⟩
    refine ⟨B, x, 𝟙 c, ?_, fun d z f k ↦ ?_, ?_⟩
    · have mapId : (testIncl ⋙ geomPoints R A Y).map (𝟙 c) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have projected : (algToBaseChange A Y).app (CommAlgCat.of A c.obj) x = y :=
        Subtype.ext (Prod.ext rfl rfl)
      exact projected.trans (congrArg
        (fun f : (testIncl ⋙ geomPoints R A Y).obj c ⟶ _ ↦ f y) mapId).symm
    · exact ⟨⟨CommAlg.homOfRingHom _ (congr($(k).val.2.down.hom' ·).symm)⟩,
        ⟨.symm congr(⟨$(k).val.1.down, _, _⟩), rfl⟩, by bound⟩
    · exact ConcreteCategory.bijective_of_isIso (F.map (𝟙 c))

private lemma maximalIdeal_le_radical_span {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) (a : A⁰) :
    IsLocalRing.maximalIdeal A ≤ radical (span {(a : A)}) := by
  obtain ⟨j, hj⟩ := exists_comap_intQpBar_eq hp
  have integers : (Valued.v.comap j).Integers A := hj ▸ Valuation.integer.integers _
  have power {r s : NNReal} (hr : 0 < r) (hs : s < 1) : ∃ n : ℕ, s ^ n ≤ r :=
    (exists_pow_lt_of_lt_one hr hs).imp fun _ ↦ le_of_lt
  intro b
  simp +contextual [radical, mem_span_singleton, integers.dvd_iff_le, isUnit_iff_dvd_one, power]

omit [ThePrime ℓ] in
private lemma offClosedFibre_comparison {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) [InvertsPrime A ℓ] {X : TestOver A ⥤ Type 1} :
    let κ := Comparison.restrict (TestOver.resScalars A Ω) (locConstAlong (𝟭 _))
    κ.IsBijective (𝟙 (TestOver.resScalars A Ω ⋙ freeAb X)) ↔
      IsCohomEquiv (locConstAlong (𝟭 (TestOver A))) (freeAb.map (offClosedFibre X).ι) := by
  dsimp only
  let κ := Comparison.restrict (TestOver.resScalars A Ω) (locConstAlong (𝟭 _))
  let u : TestOver.resScalars A Ω ⋙ X ⟶ κ.φ ⋙ (offClosedFibre X).toFunctor :=
    {app c := ↾fun y ↦ ⟨y, eq_top_of_isUnit_mem _ (mem_map_of_mem _
      ((A.valuation_lt_one_iff p).2 hp)) ((isUnit_of_invertible ↑p).map (algebraMap Ω c.obj))⟩}
  have universal : κ.HasUnivPoints u := by
    intro c y
    have unit (a : A⁰) : IsUnit (algebraMap A c.obj a) := by
      let map := algebraMap A c.obj
      have radicalLe : Ideal.map map (Ideal.radical (Ideal.span {(a : A)})) ≤
          Ideal.radical (Ideal.map map (Ideal.span {(a : A)})) :=
        map_radical_le (I := Ideal.span {(a : A)}) map
      have idealTop : Ideal.map map (Ideal.span {(a : A)}) = ⊤ := by
        apply Ideal.radical_eq_top.1
        exact eq_top_mono ((map_mono (maximalIdeal_le_radical_span hp a)).trans radicalLe)
            y.property
      rw [Ideal.map_span, Set.image_singleton] at idealTop
      exact Ideal.span_singleton_eq_top.1 idealTop
    obtain ⟨B, _, s, _, point, bijective⟩ := hasUnivPoints_structurePt A Ω c
      ⟨⟨CommAlg.homOfRingHom _ (IsLocalization.lift_eq unit)⟩⟩
    refine ⟨B, X.map s y.val, s, rfl, fun d z f e ↦ ?_, bijective⟩
    obtain ⟨g, ⟨-, composition⟩, unique⟩ :=
      point d ⟨⟩ f congr(⟨⟨CommAlgCat.ofHom $(IsLocalization.algHom_ext A⁰ (by ext))⟩⟩)
    obtain rfl : z = X.map f y.val := congrArg Subtype.val e
    refine ⟨g, ⟨?_, composition⟩, fun g' ⟨_, composition'⟩ ↦ unique g' ⟨rfl, composition'⟩⟩
    change X.map ((TestOver.resScalars A Ω).map g) (X.map s y.val) = X.map f y.val
    erw [← composition, CategoryTheory.Functor.map_comp_apply]
  exact (universal.isBijective.trans_iff (c := .id _)).trans isCohomEquiv_iff_isBijective.symm

/-- Let A be a valuation subring of Ω and an R-algebra, with a prime p in its maximal ideal and
ℓ invertible. If the R-scheme Y satisfies `IsCharted` over R, then pull-back Hⁿ(Y_A,
ℤ/ℓ) → Hⁿ(Y_Ω, ℤ/ℓ) is bijective for all n.

Known result: Smooth base change: restriction to the generic fibre is bijective on cohomology. -/
lemma isCohomEquiv_generic_fibre {A : ClosurePlace} {p : ℕ} [Fact p.Prime] (hp :
  A.valuation p < 1) (hℓ : IsUnit (ℓ : A)) [Algebra R A] Y [IsCharted Y R] :
  Components ⟨ZMod ℓ⟩ (Y := geomPoints R A Y) (baseChangeTransition _ (ofHom A.subtype) rfl) := by
  have inverts : InvertsPrime A ℓ := ⟨hℓ⟩
  let algebra : Algebra Ω ℂ_[ℓ] :=
    (.comp (algebraMap (PadicAlgCl ℓ) _) Classical.ofNonempty : Ω →+* ℂ_[ℓ]).toAlgebra
  have L := have : FaithfulSMul A ℂ_[ℓ] := A.faithfulSMul; hasLineFormula_locallyConstant A
  let κ := Comparison.restrict (TestOver.resScalars A Ω) (locConstAlong (𝟭 _))
  exact IsBijective.eqv ((@isBijective_algToBaseChange _ Ω _ (.compHom ..) Y _).trans_iff.1
    ((isBijective_algToBaseChange A Y (locConstCoeff _)).trans
    (ComparedTheory.mem_of_isClosedClass_of_isCharting ⟨_, Empty, nofun, L, L⟩ (κ.devissage (𝟭 _)
    (𝟙 _)).isClosedClass (@fun X ↦ (offClosedFibre_comparison hp (X := X)).trans
      ((relFreeAb.isCohomEquiv_iff_subsingleton _).trans
        ⟨fun _ ↦ ⟨Unique.bijective (B := TotalH (relFreeAb _) (locConstAlong ..)),
          .of_subsingleton⟩, fun h n ↦ ⟨fun _ _ ↦ DirectSum.of_injective _
            (h.1.2.subsingleton.allEq ..)⟩⟩))
      ‹IsCharted ..›.exists_isCharting
    (by simpa using! (κ.isBijective_of_repr (u := 𝟙 _) ⟨⟨structureMap⟩⟩ (((pointMap_ofSelf_bijective
    _).of_comp_iff' _).1 ∘' pointMap_ofSelf_bijective) (((@bijective_const_of_isDomain (.of A) _
    _).of_comp_iff _).1
      (bijective_const_of_isDomain (B := .of Ω))
  ))) :) rfl))

end GRH
