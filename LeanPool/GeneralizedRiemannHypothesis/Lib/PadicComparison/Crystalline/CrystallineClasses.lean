/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.PID
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.ToricTower.CrystallineLines

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Crystalline comparison, which says that p-adic étale cohomology with good
reduction is crystalline. Only crystallinity is proved here, with no filtration and no
identification with crystalline cohomology. The invariants come from p-complete torsion-free rings
modulo elements with divided powers, and they are compared on toric towers one coordinate at a time.
Source: Bhatt, Morrow, Scholze, Integral p-adic Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i)
(first: Faltings, Crystalline cohomology and p-adic Galois representations, 1989); for the site,
Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12; for the line lemma, Andreatta–Brinon, Acyclicité
géométrique de B_cris relatif, 2013, Comment. Math. Helv. 88.

This file: Crystalline comparison on charts étale over tori, by adjoining roots of coordinates.
Čech–Alexander flat base change; crystalline classes span period-ring cohomology. -/

@[expose] public section

namespace GRH

open Algebra.TensorProduct ULift TimesBNat CategoryTheory Comparison CommRingCat Envelope Fin
  IsDiscreteValuationRing LinearEquiv MvPolynomial RingHom Submodule TensorProduct
  CategoryTheory.Functor ObjectProperty Ideal.Quotient Module.Flat

variable {p : ℕ} [ThePrime p] {C C'} [Category C] [Category C'] {F F'} {c :
  @Comparison C C' _ _ F F'} {ψ : C ⥤ CommAlg OC} {ψ'} {η : ψ' ⟶ c.φ ⋙ ψ} {S : Type}

/-- Let t₁,…,t_n be unit-valued functions on U, and let T represent the points y of U with root
systems of all t_i(y). If root systems of units form lines (`RootSystemsAreLines`) on both
sides, bijectivity of the comparison on h_T implies it on U. -/
lemma Comparison.IsBijective.isBijectiveOn_of_rootSystems {n U T} (l : RootSystemsAreLines F ψ)
  (l' : RootSystemsAreLines F' ψ') (k : c.IsBijectiveOn η (reprBy T)) (t : Fin n → (U ⟶
  underlyingSet)) x (r : _ → _ →* T) (u : ∀ i A y, IsUnit (t i A y).down) (e : ∀ i,
  ⟨r i (.ofAdd 1)⟩ =
  t i T x) (H : ∀ (A : CommAlg _) y (s : _ → Multiplicative ℚ≥0 →* A), (∀ i, ⟨s i (.ofAdd 1)⟩ =
  t i A y) → ∃! f, pointMap x A f = y ∧ ∀ i, .comp f.down.hom (r i) =
  s i) : c.IsBijectiveOn η U := by
  induction n generalizing U with
  | zero =>
    exact (c.isClosedClass η).of_bijective (pointMap x) (by
      simp_all [AllBijective, Function.bijective_iff_existsUnique]) k
  | succ n ih =>
    let Y := fibreProd rootSystems.atOne (whiskerLeft _ (t 0))
    let a : Y ⟶ TimesBNat.fst _ ⋙ U := fibreProd.snd ..
    have line {D} [Category D] {G : AbFunctor D} {χ} (h : RootSystemsAreLines G χ) :
        IsLine G ((χ.prod _).whiskerLeft a) :=
      isBijective_of_fibres (χ.whiskerLeft _) (isPullback_fibreProd.map (restrictAlong _))
        (fun A y ↦ h A (t 0 (χ.obj A) y) (u 0 (χ.obj A) y))
    have comparison : c.IsBijectiveOn η (incl _ ⋙ Y) := by
      refine ih ((incl _).whiskerLeft a ≫ t ·.succ) ⟨(_, _), e 0⟩ _
        (fun i A y ↦ u i.succ A y.val.2) (tail e) ?_
      rintro A ⟨⟨⟨a⟩, y⟩, k⟩ s l
      convert H A y (cons a s) (cases k l) using 2
      erw [Subtype.ext_iff, Prod.mk_inj, up_inj, forall_fin_succ]
      tauto
    let extended : Comparison (TimesBNat.fst C ⋙ F) (TimesBNat.fst C' ⋙ F') :=
      ⟨c.φ.prod (𝟭 _), (TimesBNat.fst C').whiskerLeft c.coeffHom⟩
    have extendedComparison : extended.IsBijectiveOn (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _)) Y := by
      refine (forall_congr' ((extended.isClosedClass _).2 _ (shortExact_induced Y).2)).1 (·) ?_
      exact ((comparison.trans isBijective_induced) · |> (funext pull_trans).symm.subst |>
        ((isBijective_induced (X := ψ ⋙ _ ⋙ Y) _).of_comp_iff _).1)
    exact (line l').trans_iff.1 ((line l).trans extendedComparison rfl)

private lemma rootSystemsAreLines_padicTest [h : CrysPeriodAlgebra] :
    RootSystemsAreLines (crysThickening ⋙ crysPeriodCoeff) PadicTest.algFunctor := by
  intro c v hv
  obtain ⟨flat, line⟩ := c.isLine_rootSystems
    (isAcyclicAt_almostCoeff h.pFlat_smul_eq_zero) v hv
  let Y := rootSystemsAt PadicTest.algFunctor v
  have baseChange (G : CommAlg OFlat ⥤ ModuleCat Amax) :
      AllBijective (baseChangeMap Bcris Bcris (freeAb Y)
        ((TimesBNat.fst PadicTest ⋙ PadicTest.tilt) ⋙ G) ·) := by
    let Ψ := PadicTest.tilt ⋙ G
    let X : PadicTest ⥤ Type 1 := TimesBNat.incl PadicTest ⋙ Y
    let projection := SemiCartesianMonoidalCategory.fst
      (TimesBNat.fst PadicTest ⋙ X) TimesBNat.natWithShift
    have smaller : IsLine (moduleCoeff Ψ) projection :=
      TimesBNat.isBijective_induced (F := moduleCoeff Ψ) (X := X)
    have bigger : IsLine (moduleCoeff (Ψ ⋙ tensorWith Bcris Bcris)) projection :=
      TimesBNat.isBijective_induced (F := moduleCoeff (Ψ ⋙ tensorWith Bcris Bcris)) (X := X)
    have induced := (smaller.baseChangeMap_bijective_iff (T := Bcris) (M := Bcris)
      (β := 𝟙 (TimesBNat.fst PadicTest ⋙ Ψ)) flat).2
        ((coeffCompBij_id_iff_restrict (.refl _)).2 bigger)
    exact (Ten.devissage.isClosedClass.2 _ (shortExact_induced Y).2 induced).1 induced
  exact ((coeffCompBij_id_iff_restrict (.refl _)).1 (.periodAlg_of_almostCoeff
    (hasFlatBaseChange_reprFunctor _) h.toIsPeriodRingPair baseChange
    PadicTest.isPerfectTorsionFree_tilt
    (·.1.isPerfectTorsionFree_tilt) ((coeffCompBij_id_iff_restrict (.refl _)).2 line)) :)

/-- Crystalline comparison on a chart. Given `CrysPeriodAlgebra`, O_C an R-algebra, and B étale
over R[X_1,…,X_d] by X_i ↦ t_i with all t_i units, the functor D ↦ Hom_R(B, D) on
O_C-algebras satisfies `HasCrysComparison`.

Known result: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline. -/
lemma hasCrysComparison_chart [h : CrysPeriodAlgebra] {R} [CommRing R] [Algebra R OC] {d} {B :
  CommAlg R} (t : Fin d → B) (ht : Etale (polyEval t)) (hu : ∀ i, IsUnit (t i)) :
  HasCrysComparison (restrictAlg R _ ⋙ reprBy B) := by
  let G := Fin d → ℚ≥0
  let g := aeval (R := R) (AddMonoidAlgebra.of OC G <| Pi.single · 1)
  algebraize [g.toRingHom, polyEval t]
  have w x : g x ⊗ₜ 1 = 1 ⊗ₜ polyEval t x := tmul_one_eq_one_tmul x
  let e (A : CommAlg OC) := (AddMonoidAlgebra.lift OC A G).symm.trans (Pi.monoidHomMulEquiv (fun _ ↦
    Multiplicative _) _).toEquiv
  exact .isBijectiveOn_of_rootSystems rootSystemsAreLines_crysTest
    rootSystemsAreLines_padicTest (hasCrysComparison_of_etale G
    (.of _ (_ ⊗[MvPolynomial (Fin d) R] B))) (fun i ↦ {app _ := ↾(⟨·.down.hom' (t i)⟩)})
    ⟨CommAlg.homOfRingHom includeRight.toRingHom (by
        simpa using! C · |> w |>.symm)⟩ (e _ includeLeft)
    (fun i _ _ ↦ (hu i).map _) (up_inj.2 <| by simpa [g] using! w <| X ·) fun A ⟨y⟩ ↦ (e
    A).forall_congr_right.1 fun F k ↦
    ((isPushout_tensorProduct ..).exists_desc (ofHom F.toRingHom) (ofHom
    y.hom'.toRingHom) (by
      ext
      · rename_i c
        change F.toRingHom (g (C c)) = y.hom'.toRingHom (polyEval t (C c))
        rw [aeval_C, show polyEval t (C c) = algebraMap R B c by simp [polyEval]]
        exact (F.commutes' (algebraMap R OC c)).trans (y.hom'.commutes' c).symm
      · rename_i j
        change F.toRingHom (g (X j)) = y.hom'.toRingHom (polyEval t (X j))
        rw [show g (X j) = AddMonoidAlgebra.of OC G (Pi.single j 1) by simp [g],
          show polyEval t (X j) = t j by simp [polyEval]]
        exact up_inj.1 (k j))).rec fun x ⟨a, c⟩ ↦
        ⟨⟨CommAlg.homOfRingHom x.hom' (F.commutes' · ▸ congr($a
    _))⟩, ⟨congr(⟨CommAlg.homOfRingHom $(c).hom' _⟩), fun _ ↦ by ext; exact congr($a _)⟩, by
    rintro ⟨z⟩ ⟨⟨⟩, n⟩
    cases (e A).injective (a₁ := z.hom'.comp includeLeft) (funext n)
    exact (isPushout_tensorProduct ..).hom_ext a c ▸ rfl⟩

/-- For an algebra G over S/𝔡(S), the functor B ↦ Hom(G, B/𝔡(B)) on p-torsion-free p-complete
S-algebras has flat base change: its cohomology commutes with flat extension of the
coefficients. -/
lemma FP.pdReduction_reprBy [CommRing S] G :
  FP (freeAb.obj (pdReduction (.id (S ⧸ _)) ⋙ reprBy G)) := let L : CrysTest S ⥤ _ :=
    (.mk (fun B ↦ {x : ULift (G ⟶ _) × (G → B) // ∀ g, (x.2 g : _ ⧸ pdIdeal B) = x.1.down g})
        fun f ↦
    ↾fun x ↦ ⟨(⟨_ ≫ (pdReduction (.id _)).map f⟩, _),
        (congr((pdReduction _).map f $(x.property ·)))⟩)
  isClosedClass.of_bijective (Subfunctor.range (.mk fun _ ↦ ↾(·.val.1) : L ⟶ _)).ι (fun B ↦
    (Equiv.subtypeUnivEquiv
    fun y ↦ ⟨⟨(y, _), (Quot.out_eq <| y.down.hom' ·)⟩, rfl⟩).bijective) fun _ _ _ ↦ fun _ ↦ by
    refine Ten.devissage.bijective_range_of_cech _ fun m ↦ have hy :=
        ((eval₂Hom (G.algebra.algebraMap.comp (pdQuotientMk S))
            Prod.snd).liftOfSurjective_comp_apply
        (⟨.X ⟨0, ·⟩, by simp⟩) ⟨(pdQuotientMk _).comp _, fun _ ↦
        eq_zero_iff_mem.2 ∘ algebraMap_mem_pdIdeal S _⟩); Ten.devissage.isClosedClass.of_bijective
        (pointMap ⟨fun i ↦ ⟨(⟨CommAlg.homOfRingHom _ (Quot.ind (by simpa using! hy <| C ·))⟩, _),
        (.X ⟨i, ·⟩ |> hy |>.symm.trans (congrArg _ (by simp)))⟩, by tauto⟩) (fun B ↦
        .of_existsUnique _ fun e ↦ (Equiv.ulift.existsUnique_congr fun g ↦ ?_).2 (existsUnique_lift
        _ _ (aeval fun (i, g) ↦ (e.val i).val.2 g) fun f h ↦ ?_)) (Ten.freeAb_reprBy _)
    · have h : Function.Injective (·.val.2 : L B → _) := by
        rintro ⟨⟨⟨a⟩, x⟩, ha⟩ ⟨⟨⟨b⟩, _⟩, hb⟩ (rfl : x = _)
        obtain rfl : a = b := by
          ext g
          exact (ha g).symm.trans (hb g)
        rfl
      erw [Subtype.ext_iff]
      simp [← h.eq_iff, _root_.funext_iff, MvPolynomial.algHom_ext_iff]
      rfl
    · let reduction : G →+* B ⧸ pdIdeal B := (e.val 0).val.1.down.hom'.toRingHom
      let assignment : Fin (m + 1) × G → B := fun (i, g) ↦ (e.val i).val.2 g
      let projection : MvPolynomial (Fin (m + 1) × G) S →+* G :=
        eval₂Hom (G.algebra.algebraMap.comp (pdQuotientMk S)) Prod.snd
      have lift_reduction (i : Fin (m + 1)) (g : G) :
          (assignment (i, g) : B ⧸ pdIdeal B) = reduction g := by
        change ((e.val i).val.2 g : B ⧸ pdIdeal B) = _
        rw [(e.val i).property g]
        exact congrArg (fun a : ULift (G ⟶ (pdReduction (.id (S ⧸ pdIdeal S))).obj B) ↦
          a.down.hom' g) (e.property i 0)
      have evaluation (b : MvPolynomial (Fin (m + 1) × G) S) :
          (aeval assignment b : B ⧸ pdIdeal B) = reduction (projection b) := by
        induction b using MvPolynomial.induction_on with
        | C c =>
          rw [aeval_C, show projection (C c) = algebraMap (S ⧸ pdIdeal S) G (pdQuotientMk S c)
            by simp [projection]]
          exact ((e.val 0).val.1.down.hom'.commutes (pdQuotientMk S c)).symm
        | add a b ha hb =>
          rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
        | mul_X a v ha =>
          rw [show aeval assignment (a * X v) = aeval assignment a * assignment v by simp]
          rw [show projection (a * X v) = projection a * v.2 by simp [projection]]
          rw [_root_.map_mul, _root_.map_mul, ha, ← lift_reduction v.1 v.2]
      rw [← eq_zero_iff_mem]
      change (aeval assignment f : B ⧸ pdIdeal B) = 0
      rw [evaluation, show projection f = 0 from h, map_zero]

/-- Separating coordinate projections on the tensor scalars show that an independent
family stays independent under a comparison whose kernel all the projections annihilate. -/
private lemma linearIndependent_of_tensor_coordinates
    {R A M L T ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
    {vectors : κ → M} (independent : LinearIndependent R vectors)
    (baseChange : A ⊗[R] M ≃ₗ[A] L) (comparison : L →ₗ[A] T)
    (coord : ι → Module.Dual R A)
    (separate : ∀ {a}, (∀ j, coord j a = 0) → a = 0)
    (vanishes : ∀ j (x : comparison.ker),
      TensorProduct.lift (.lsmul R M ∘ₗ coord j) (baseChange.symm x.val) = 0) :
    LinearIndependent A (fun d ↦ comparison (baseChange (1 ⊗ₜ[R] vectors d))) := by
  refine linearIndependent_iff'.2 fun indices coefficients sumEq index mem ↦ ?_
  let vector : comparison.ker :=
    ⟨∑ d ∈ indices, coefficients d • baseChange (1 ⊗ₜ[R] vectors d),
      by
        simpa only [LinearMap.mem_ker, _root_.map_sum, _root_.map_smul] using sumEq⟩
  apply separate
  intro j
  refine linearIndependent_iff'.1 independent indices (coord j ∘ coefficients) ?_ index mem
  simpa [vector, smul_tmul'] using vanishes j vector

section CompletedBaseChange

variable {A : Type} [CommRing S] [CommRing A] [Algebra S A] [Module.Flat S A]

/-- Flat extension of scalars on crystalline test algebras followed by p-adic completion. -/
private noncomputable def completedBaseChange :
    CrysTest (p := p) S ⥤ CrysTest (p := p) A :=
  ObjectProperty.lift (IsCompleteTorsionFree ·.carrier) (ι _ ⋙ algBaseChange A ⋙ algCompletion A p)
    (isCompleteTorsionFree_completion fun _ _ e ↦ ·.property.isSMulRegular_natCast.lTensor _
        (mod_cast e))

/-- The canonical map from ordinary to completed base change. -/
private noncomputable def completedBaseChangeMap :
    (ι _ ⋙ algBaseChange A : CrysTest (p := p) S ⥤ CommAlg A) ⟶
      completedBaseChange (p := p) ⋙ ι _ :=
  (ι _ ⋙ algBaseChange A).whiskerLeft (algCompletion.of A p)

/-- The adjunction between completed base change and restriction of scalars on test algebras. -/
private noncomputable def completedBaseChangeAdjunction :
    completedBaseChange (p := p) (S := S) (A := A) ⊣ CrysTest.restrictScalars S := by
  let L := completedBaseChange (p := p) (S := S) (A := A)
  let o := completedBaseChangeMap (p := p) (S := S) (A := A)
  let E X Y : (L X ⟶ Y) ≃ (X ⟶ CrysTest.restrictScalars _ Y) := .trans (.mk _ .mk)
    (.trans (.ofBijective _ (isBijOnCompletion_completion.comp_bijective
        (o.app X) Y.property.complete))
    ((algBaseChangeAdj.homEquiv ..).trans (.mk (⟨·⟩) (·.hom))))
  exact .mkOfHomEquiv ⟨E, fun f ↦ (E ..).surjective.forall.2 fun g ↦ by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply]
    ext
    exact congrArg _ (o.naturality_apply f (1 ⊗ₜ _)), by tauto⟩

end CompletedBaseChange

variable {R} [CommRing S] [CommRing R] {r : R →+* _ ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V :
  Subfunctor X) [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax] (i :
  pdReduction ocToAmaxModPd ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙ pdReduction r)

/-- The comparison along the functor sending a p-adic test c to D = completed A_max ⊗ W(c^♭),
viewed over S, from coefficients D to B_max ⊗ D by x ↦ 1 ⊗ x. -/
noncomputable abbrev crysComparison :=
  Comparison.of (F := moduleCoeff (asModules (ι _))) (crysThickening ⋙ CrysTest.restrictScalars S :)
  (tensorWith.mk Bcris (1 : Bcris) (asModules (crysThickening ⋙ ι _)))

/-- The natural map V(c) → V(D/𝔡(D)) on p-adic tests c induced by `testToThickening`, D the
completion of A_max ⊗ W(c^♭) viewed over S. -/
noncomputable def toCrysPoints : PadicTest.algFunctor ⋙ restrictAlg R _ ⋙ V.toFunctor ⟶
  (crysThickening ⋙ CrysTest.restrictScalars _) ⋙ pdReduction r ⋙ V.toFunctor := whiskerRight
  (whiskerRight testToThickening (restrictAlg ..) ≫ crysThickening.whiskerLeft i) V.toFunctor

attribute [-instance] addCommGroupH

/-- Let S be a p-complete DVR, uniformiser p, r: R → S/𝔡(S) compatible with O_C → A_max/𝔡, V as
in `IsCharting`. If the period cohomology of V on p-adic tests is finite over B_max,
restrictions from H^n(V(D/𝔡), D), D over S, span it.

Known result: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline. -/
lemma span_range_crysComparison_pull_eq_top (_ : IsIso i) [IsDomain S] [IsDiscreteValuationRing S]
  (hS : IsCompleteTorsionFree S) (hV : IsCharting V) (hp : Irreducible (p : S)) (F : ∀ n,
  Module.Finite Bcris (H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R _ ⋙ V.toFunctor))
  (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bcris Bcris)) n)) n :
  span Bcris (.range (crysComparison.pull (freeAbMap (toCrysPoints V i)) n)) = ⊤ := by
  obtain ⟨_, ⟨l⟩⟩ :=
    isTorsionFree_of_dvd_pow h.isSMulRegular_natCast (associated_pow_irreducible · hp |>.imp fun _ ↦
    (·.dvd)), @Amax.nonempty_adicBasis _ _ S _ _ _ rfl hp.prime.isMaximal_span_singleton hS.complete
  algebraize [r, (algebraMap _ Bcris).comp (algebraMap S Amax)]
  let N := freeAb (pdReduction r ⋙ V.toFunctor)
  let L := completedBaseChange (p := p) (S := S) (A := Amax)
  let o := completedBaseChangeMap (p := p) (S := S) (A := Amax)
  let a := completedBaseChangeAdjunction (p := p) (S := S) (A := Amax)
  have triangle (Y : CrysTest Amax) :
      a.unit.app ((CrysTest.restrictScalars S).obj Y) ≫
        (CrysTest.restrictScalars S).map (a.counit.app Y) = 𝟙 _ := by
    have counit : (a.homEquiv ((CrysTest.restrictScalars S).obj Y) Y).symm (𝟙 _) =
        a.counit.app Y := by
      rw [a.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
    symm
    simpa only [Equiv.symm_apply_eq, a.homEquiv_unit, CategoryTheory.Functor.id_obj] using counit
  have hN : FP N := hV.2 _ (FP.isClosedClass.comap (restrictAlong _)) fun b _ ↦
    ((FP.isClosedClass.comap (restrictAlong (@pdReduction p _ S ..))).of_bijective _
    (pointMap_algBaseChange_unit_bijective b.R) (.pdReduction_reprBy _) :)
  have b : CoeffCompBij (Ψ := (L ⋙ ι _) ⋙ asModules (𝟭 _))
    (by exact crysThickening.whiskerLeft (whiskerRight a.counit (asModules (ι
    _)))) (freeAbMap (toCrysPoints V i)) _ := (isBijective_of_adj (F := crysPeriodCoeff) a).trans
    (((Comparison.restrict ..).isBijective_congr (show 𝟙 _ ≫ toCrysPoints V i = whiskerRight
    testToThickening _ ≫ crysThickening.whiskerLeft (whiskerRight i _) by simp [toCrysPoints]; rfl)
    (.of_isIso _) (.of_isIso _)).2 (by exact hV.2 _ ((isClosedClass (.restrict ..)
    testToThickening).comap (restrictAlong _)) (hasCrysComparison_chart _ ·.etale)))
  let θ n := ofBijective _ (hN ..) ≪≫ₗ ofBijective (pullₗ ..) (b n)
  let t n := ofBijective _ (hN _ Amax Amax (asModules (ι _)) n)
  let u := pullₗ (φ := 𝟭 _) (Φ := asModules (ι _) ⋙ tensorWith ..) (N :=
    N) (whiskerRight o (asModules (𝟭 _))) (𝟙 N)
  have vanishes n (divisible : Function.Surjective ((p : Amax) • · : (u n).ker → _))
      j (x : (u n).ker) :
      TensorProduct.lift
        (LinearMap.lsmul S (H N (moduleCoeff (asModules (ι _))) n) ∘ₗ l.coord j)
        ((t n).symm x.val) = 0 := by
    let coordinate := TensorProduct.lift
      (LinearMap.lsmul S (H N (moduleCoeff (asModules (ι _))) n) ∘ₗ l.coord j)
    have complete : IsDerivedComplete (p : S) (H N (moduleCoeff (asModules (ι _))) n) :=
      IsDerivedComplete.cohomology (fun D ↦ D.property.isDerivedComplete) N n
    -- A divisible kernel maps to zero in derived-complete cohomology.
    obtain ⟨_, equality⟩ := complete.exists_eq_of_approx hS.isDerivedComplete 0
      (fun z : (u n).ker ↦ coordinate ((t n).symm z.val))
      (fun z ↦ ⟨0, (divisible z).imp (fun y equation ↦ by
        simp [← equation, Nat.cast_smul_eq_nsmul, coordinate])⟩) x
    simpa only [LinearMap.zero_apply, coordinate] using equality.symm
  have finiteRank n (divisible : Function.Surjective ((p : Amax) • · : (u n).ker → _)) :
      Module.rank S (H N (moduleCoeff (asModules (ι _))) n) < Cardinal.aleph0 :=
    (exists_set_linearIndependent ..).elim fun s ⟨e, c⟩ ↦
      have := (F n).equiv (θ n).symm
      have independent : LinearIndependent Amax (fun d : s ↦ u n (t n (1 ⊗ₜ[S] d.val))) :=
        linearIndependent_of_tensor_coordinates c (t n) (u n) l.coord l.eq_zero_of_coord
          (vanishes n divisible)
      e.ge.trans_lt (linearIndependent_one_tmul (S := Bcris) independent).lt_aleph0_of_finite
  have bijective := hN.isBijective_of_isReductionMod hS h.isCompleteTorsionFree (·.property) hp
    (whiskerRight o (asModules (𝟭 _))) finiteRank (L · |>.property) (fun _ _ _ _ ↦ .comp_algebraMap)
        n
  refine (orderIsoMapComap
    ((t n ≪≫ₗ ofBijective (u n) bijective).baseChange .. ≪≫ₗ θ n)).symm.injective
    ((ker_mkQ _).symm.trans (LinearMap.ker_eq_top.2 ?_))
  ext z; exact (Quotient.mk_eq_zero _).2 (subset_span ⟨z, .symm (by
    simp only [pullₗ, pull_id_eq_push, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, mk_apply,
      LinearEquiv.coe_toLinearMap, trans_apply, baseChange_tmul, ofBijective_apply,
          baseChangeMap_tmul,
      LinearMap.coe_mk, AddHom.coe_mk, ← H.push_comp, Category.assoc, t, u, θ]
    exact (crysComparison.pull_push _ _ _ (by
      ext
      exact congr(⟨_ ⊗ₜ $(triangle _) _⟩)) ..).trans (Abelian.Ext.comp_mk₀_id _))⟩)

end GRH
