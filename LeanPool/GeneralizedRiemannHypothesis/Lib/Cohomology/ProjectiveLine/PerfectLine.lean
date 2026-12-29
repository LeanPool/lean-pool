/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Descent.AlmostAcyclic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.HodgeTatePairs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p coefficients)
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Perfected projective line from two perfect discs: tilted cohomology relative to infinity
vanishes. -/

@[expose] public section

namespace GRH

noncomputable section

open AddMonoidAlgebra CategoryTheory Comparison CommAlgCat Function H LinearEquiv NNRat
  TensorProduct PadicTest CategoryTheory.Functor MonoidalCategory


instance {C} [Category C] {F A : AbFunctor C} [HasFlatValues F] [HasFlatValues A] :
  HasFlatValues (abTensor F A) := have := @HasFlatValues.flat; ⟨fun _ ↦ .instTensorProduct⟩

variable {p} [ThePrime p] (S : Type) [AddCommMonoid S] (χ : Multiplicative ℚ →* OFlat) (g : ℚ≥0 →+
  ℚ) (a : ULift.{1} Bool) (B : ULift.{1} Bool → CommAlg OFlat) (ψ :
  _ ⥤ CommAlg OFlat := 𝟭 _) {b b' : CommAlg OFlat}

/-- For an additive commutative monoid S, the monoid algebra O^♭[S], as a commutative
O^♭-algebra. -/
abbrev monoidAlg := CommAlgCat.of OFlat OFlat[S]

/-- For a character χ of ℚ with values in O^♭ and an additive map f: S → ℚ, the O^♭-algebra
endomorphism T^s ↦ χ(f(s)) T^s of O^♭[S]. -/
def charTwist {S} [AddCommMonoid S] (f : S →+ ℚ) : monoidAlg S ⟶ monoidAlg S :=
  ofHom ((AddMonoidAlgebra.lift ..)
  ((algebraMap ..).toMonoidHom.comp (χ.comp f.toMultiplicative) * AddMonoidAlgebra.of ..))

/-- For an additive map g: ℚ≥0 → ℚ, the map of monoid algebras O^♭[ℚ≥0] → O^♭[ℚ] over O^♭
sending T^a to T^{g(a)}. -/
abbrev discToTorus : monoidAlg ℚ≥0 ⟶ monoidAlg ℚ := ofHom (mapDomainAlgHom _ _ g)

/-- Evaluation at T = 0: the O^♭-algebra map from O^♭[ℚ_{≥0}] to b sending T^0 to 1 and T^a to 0
for a > 0. -/
abbrev evalZero b : monoidAlg ℚ≥0 ⟶ b := ofHom
    ((AddMonoidAlgebra.lift ..) ⟨⟨(if · = 1 then 1 else 0), ite_eq_left rfl⟩, by aesop⟩)

/-- The O^♭-algebra O^♭[ℚ] (the torus with all roots of its coordinate) if the lifted Boolean a
is true, and O^♭ itself (a point) if it is false. -/
def pointOrTorus := cond a.down (monoidAlg ℚ) (.of _ OFlat)

/-- For O^♭-algebras B_i indexed by Bool and an endofunctor ψ of O^♭-algebras (default the
identity), the functor S ↦ ⊔_i Hom(ψ(B_i), S^♭) on p-adic tests. -/
abbrev tiltPointsSum := sigma fun a ↦ tilt ⋙ reprBy (ψ (B a))

/-- The functor S ↦ Hom(ψ(O^♭[ℚ≥0]), S^♭) ⊔ Hom(ψ(O^♭[ℚ≥0]), S^♭) on p-adic tests, ψ an
endofunctor of O^♭-algebras; for ψ the identity (default), two perfect discs. -/
abbrev twoDiscs := tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) ψ

/-- The map ℤ[torus ⊔ pt] → ℤ[`twoDiscs`] sending t to its inverse on line false minus t on line
true, and pt to the origin of the line false. -/
abbrev gluing : freeAb (tiltPointsSum pointOrTorus ψ) ⟶ freeAb (twoDiscs ψ) :=
  freeAb.desc (fun
    | _, ⟨⟨true⟩, t⟩ => .of ⟨⟨false⟩, ⟨ψ.map (discToTorus (-coeHom)) ≫ t.down⟩⟩ -
      .of ⟨⟨true⟩, ⟨ψ.map (discToTorus coeHom) ≫ t.down⟩⟩
    | _, ⟨⟨false⟩, t⟩ => .of ⟨⟨false⟩, ⟨ψ.map (evalZero _) ≫ t.down⟩⟩) (by bound)

@[simp] lemma evalZero_comp g : evalZero b ≫ g = evalZero b' := by aesop

variable (X : PadicTest ⥤ _ := pointFunctor _) {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b,
  B b ⟶ B b)

/-- For a set-valued functor X on p-adic tests, the morphism ℤ[X] → ℤ[V], V =
`twoDiscs`, sending every point to the origin T = 0 of the disc with index a. -/
abbrev origin : freeAb X ⟶ freeAb twoDiscs :=
  freeAb.desc (fun _ _ ↦ .of ⟨a, ⟨evalZero _⟩⟩) (by intros; congr; simp)

/-- The map ℤ[Hom(B_true, S^♭) ⊔ Hom(B_false, S^♭)] → ℤ[Hom(B_true, S^♭)] that keeps the points
of the first part and sends those of the second to 0. -/
abbrev projFirst : freeAb (tiltPointsSum B) ⟶ freeAb (tilt ⋙ reprBy (B ⟨true⟩)) := freeAb.desc
    (fun | _, ⟨⟨true⟩, t⟩ => .of t | _, ⟨⟨false⟩, _⟩ => 0) (by bound)

/-- For endomorphisms Δ_b of the O^♭-algebras B_b, the endomorphism 1 − Δ of the functor S ↦
ℤ[⊔_b Hom(B_b, S^♭)], sending [x] to [x] − [x∘Δ_b]. -/
abbrev oneSub : freeAb (tiltPointsSum B) ⟶ freeAb (tiltPointsSum B) :=
  freeAb.desc (fun _ x ↦ .of x - .of ⟨_, ⟨Δ _ ≫ x.2.down⟩⟩) (by bound)

@[simp] lemma charTwist_comp_evalZero : charTwist χ g ≫ evalZero b =
  evalZero b := by ext; simp_all [charTwist]

@[reassoc] lemma charTwist_comp_discToTorus : charTwist χ g ≫ discToTorus g =
  discToTorus g ≫ charTwist χ (.id _) := by ext; simp [charTwist]

private lemma oneSub_app_point (c : PadicTest) (x : (tiltPointsSum B).obj c) :
    (oneSub Δ).app c (.of x) = .of x - .of ⟨_, ⟨Δ _ ≫ x.2.down⟩⟩ := freeAb.desc_of ..

private lemma gluing_app_false {ψ : CommAlg OFlat ⥤ CommAlg OFlat} (c : PadicTest)
    (t : (tilt ⋙ reprBy (ψ.obj (pointOrTorus ⟨false⟩))).obj c) :
    (gluing ψ).app c (.of ⟨⟨false⟩, t⟩) =
      .of ⟨⟨false⟩, ⟨ψ.map (evalZero _) ≫ t.down⟩⟩ := freeAb.desc_of ..

private lemma gluing_app_true {ψ : CommAlg OFlat ⥤ CommAlg OFlat} (c : PadicTest)
    (t : (tilt ⋙ reprBy (ψ.obj (pointOrTorus ⟨true⟩))).obj c) :
    (gluing ψ).app c (.of ⟨⟨true⟩, t⟩) =
      .of ⟨⟨false⟩, ⟨ψ.map (discToTorus (-coeHom)) ≫ t.down⟩⟩ -
      .of ⟨⟨true⟩, ⟨ψ.map (discToTorus coeHom) ≫ t.down⟩⟩ := freeAb.desc_of ..

private def pointOrTorusTwist : (i : ULift.{1} Bool) → pointOrTorus i ⟶ pointOrTorus i
  | ⟨false⟩ => 𝟙 _
  | ⟨true⟩ => charTwist χ (.id _)

private def discTwist : ULift.{1} Bool → (monoidAlg ℚ≥0 ⟶ monoidAlg ℚ≥0)
  | ⟨false⟩ => charTwist χ (-coeHom)
  | ⟨true⟩ => charTwist χ coeHom

private lemma oneSub_comp_gluing_twists :
    oneSub (pointOrTorusTwist χ) ≫ gluing = gluing ≫ oneSub (discTwist χ) := by
  refine freeAb.hom_ext fun A x ↦ ?_
  change gluing.app A ((oneSub (pointOrTorusTwist χ)).app A (.of x)) =
    (oneSub (discTwist χ)).app A (gluing.app A (.of x))
  rcases x with ⟨⟨_ | _⟩, ⟨t⟩⟩
  · change (CommAlgCat.of OFlat OFlat ⟶ tilt.obj A) at t
    let pt : (tiltPointsSum pointOrTorus).obj A := ⟨⟨false⟩, ⟨t⟩⟩
    let origin : (tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) (𝟭 _)).obj A :=
      ⟨⟨false⟩, ⟨evalZero _ ≫ t⟩⟩
    have left : (oneSub (pointOrTorusTwist χ)).app A (.of pt) = 0 := by
      calc
        _ = .of pt - .of pt := by
          exact oneSub_app_point (pointOrTorusTwist χ) A pt |>.trans (by
            dsimp only [pt, pointOrTorusTwist]
            erw [Category.id_comp])
        _ = _ := sub_self _
    have image : gluing.app A (.of pt) = .of origin :=
      gluing_app_false (ψ := 𝟭 _) A ⟨t⟩
    have right : (oneSub (discTwist χ)).app A (.of origin) = 0 := by
      have fixed : (⟨origin.1, ⟨discTwist χ origin.1 ≫ origin.2.down⟩⟩ : _) = origin := by
        have eq_comp : discTwist χ ⟨false⟩ ≫ evalZero _ ≫ t = evalZero _ ≫ t := by
          change charTwist χ (-(coeHom : ℚ≥0 →+ ℚ)) ≫ evalZero _ ≫ t = _
          rw [← Category.assoc, charTwist_comp_evalZero]
        exact congrArg
          (fun m : monoidAlg ℚ≥0 ⟶ tilt.obj A ↦
            (⟨⟨false⟩, ⟨m⟩⟩ : (tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) (𝟭 _)).obj A))
          eq_comp
      exact (oneSub_app_point (discTwist χ) A origin).trans
        (sub_eq_zero.mpr (congrArg FreeAddCommGroup.of fixed.symm))
    change gluing.app A ((oneSub (pointOrTorusTwist χ)).app A (.of pt)) =
      (oneSub (discTwist χ)).app A (gluing.app A (.of pt))
    rw [left, image, right, _root_.map_zero]
  · change (monoidAlg ℚ ⟶ tilt.obj A) at t
    let pt : (tiltPointsSum pointOrTorus).obj A := ⟨⟨true⟩, ⟨t⟩⟩
    let twisted : (tiltPointsSum pointOrTorus).obj A :=
      ⟨⟨true⟩, ⟨charTwist χ (.id _) ≫ t⟩⟩
    have left : (oneSub (pointOrTorusTwist χ)).app A (.of pt) =
        .of pt - .of twisted := oneSub_app_point (pointOrTorusTwist χ) A pt
    have image (s : monoidAlg ℚ ⟶ tilt.obj A) :
        gluing.app A (.of ⟨⟨true⟩, ⟨s⟩⟩) =
          .of ⟨⟨false⟩, ⟨discToTorus (-coeHom) ≫ s⟩⟩ -
            .of ⟨⟨true⟩, ⟨discToTorus coeHom ≫ s⟩⟩ :=
      gluing_app_true (ψ := 𝟭 _) A ⟨s⟩
    change gluing.app A ((oneSub (pointOrTorusTwist χ)).app A (.of pt)) =
      (oneSub (discTwist χ)).app A (gluing.app A (.of pt))
    rw! (transparency := .all) [left, _root_.map_sub]
    dsimp only [pt, twisted]
    rw! (transparency := .all) [image, image, _root_.map_sub, oneSub_app_point, oneSub_app_point]
    simp only [discTwist, charTwist_comp_discToTorus_assoc]
    exact sub_sub_sub_comm ..

lemma oneSub_comp_gluing : oneSub (fun ⟨b⟩ ↦ b.rec (𝟙 _) (charTwist χ (.id _))) ≫ gluing =
    gluing ≫ oneSub (charTwist χ <| cond ·.down coeHom (-coeHom)) := by
  have left : (fun ⟨b⟩ ↦ b.rec (𝟙 _) (charTwist χ (.id _))) = pointOrTorusTwist χ := by
    funext ⟨b⟩
    cases b <;> rfl
  have right : (fun b : ULift.{1} Bool ↦
      charTwist χ (cond b.down (coeHom : ℚ≥0 →+ ℚ) (- (coeHom : ℚ≥0 →+ ℚ)))) = discTwist χ := by
    funext ⟨b⟩
    cases b <;> rfl
  rw [left, right]
  exact oneSub_comp_gluing_twists χ

private lemma of_mabs_eq_single_nnabs (s : Multiplicative ℚ) :
    of OFlat ℚ (mabs s) = single ((s.nnabs : ℚ≥0) : ℚ) (1 : OFlat) := rfl

instance : Mono gluing := by
  have epi : Epi (discToTorus coeHom) := by
    refine ⟨fun x y h ↦ hom_ext (algHom_ext' (MonoidHom.ext fun s ↦ ?_) (by ext))⟩
    apply (mabs_mem_iff (H := MonoidHom.eqLocus ..).1)
    change x (of OFlat ℚ (mabs s)) = y (of OFlat ℚ (mabs s))
    rw [of_mabs_eq_single_nnabs]
    simpa using congrArg (fun φ ↦ φ (single s.nnabs (1 : OFlat))) h
  refine (NatTrans.mono_iff_mono_app _).2 fun c ↦ ?_
  let reverse : FreeAddCommGroup ((twoDiscs (𝟭 _)).obj c) →+
      FreeAddCommGroup ((tiltPointsSum pointOrTorus (𝟭 _)).obj c) :=
    FreeAddCommGroup.lift fun ⟨⟨b⟩, ⟨t⟩⟩ ↦
      .of ⟨⟨false⟩, ⟨_root_.GRH.structureMap⟩⟩ -
        cond b (Function.extend (discToTorus coeHom ≫ ·)
          (.of ⟨⟨true⟩, ⟨·⟩⟩) 0 t) 0
  refine SplitMono.mono ⟨AddCommGrpCat.ofHom reverse, ?_⟩
  apply AddCommGrpCat.hom_ext
  apply FreeAddCommGroup.lift_ext
  intro point
  change reverse (gluing.app c (.of point)) = .of point
  rcases point with ⟨⟨_|_⟩, ⟨t⟩⟩
  · change (CommAlgCat.of OFlat OFlat ⟶ tilt.obj c) at t
    have underlying : t = _root_.GRH.structureMap := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
      change t.hom (algebraMap OFlat OFlat x) = algebraMap OFlat (tilt.obj c) x
      exact t.hom.commutes x
    have image : gluing.app c (.of ⟨⟨false⟩, ⟨t⟩⟩) =
        .of ⟨⟨false⟩, ⟨evalZero _ ≫ t⟩⟩ := gluing_app_false (ψ := 𝟭 _) c ⟨t⟩
    rw [image, underlying]
    dsimp only [reverse]
    rw! (transparency := .all) [FreeAddCommGroup.lift_apply_of]
    rfl
  · change (monoidAlg ℚ ⟶ tilt.obj c) at t
    have image : gluing.app c (.of ⟨⟨true⟩, ⟨t⟩⟩) =
        .of ⟨⟨false⟩, ⟨discToTorus (-coeHom) ≫ t⟩⟩ -
        .of ⟨⟨true⟩, ⟨discToTorus coeHom ≫ t⟩⟩ :=
      gluing_app_true (ψ := 𝟭 _) c ⟨t⟩
    rw! (transparency := .all) [image, reverse.map_sub]
    dsimp only [reverse]
    rw! (transparency := .all) [FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of]
    simp only [Bool.cond_false, Bool.cond_true, sub_zero,
      Function.Injective.extend_apply epi.left_cancellation, sub_sub_cancel]

private def pairProj (b : Bool) :
    ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶ ModuleCat.of OFlat (monoidAlg ℚ≥0) :=
  ModuleCat.ofHom (cond b (.snd ..) (.fst ..))

/-- The `O^♭`-linear maps that describe the gluing map in degree `0`. A pair `(y₀, y₁)` of
elements of `O^♭[ℚ≥0]` goes to the value `y₀(0)` in the ring `O^♭` of the point, and to
`y₀(T⁻¹) - y₁(T)` in the ring `O^♭[ℚ]` of the torus. -/
private def glueLinear : ∀ b : ULift.{1} Bool,
    ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶
      (asModules (𝟭 (CommAlg OFlat))) (pointOrTorus b)
  | ⟨false⟩ => pairProj false ≫ (asModules (𝟭 (CommAlg OFlat))).map (evalZero _)
  | ⟨true⟩ =>
    pairProj false ≫ (asModules (𝟭 (CommAlg OFlat))).map (discToTorus (-coeHom)) -
      pairProj true ≫ (asModules (𝟭 (CommAlg OFlat))).map (discToTorus coeHom)

/-- The map `(y₀, y₁) ↦ (y₀(0), y₀(T⁻¹) - y₁(T))` from pairs of elements of `O^♭[ℚ≥0]` to pairs
in `O^♭ × O^♭[ℚ]` is bijective. -/
private lemma bijective_glueLinear :
    Bijective fun x : monoidAlg ℚ≥0 × monoidAlg ℚ≥0 ↦
      (glueLinear ⟨false⟩ x, glueLinear ⟨true⟩ x) := by
  -- The inverse sends `(a, w)` to `(a + w₋, a - w₊)`, where `w₊` and `w₋(T⁻¹)` are the parts of
  -- `w` of exponent `≥ 0` and `< 0`.
  have {B : Type} [CommRing B] [Algebra OFlat B] :
      ZeroHomClass (OFlat[ℚ≥0] →ₐ[OFlat] B) OFlat[ℚ≥0] B :=
    RingHomClass.toAddMonoidHomClass.toZeroHomClass
  let split : (ℚ →₀ OFlat) →ₗ[OFlat] OFlat[ℚ≥0] × OFlat[ℚ≥0] :=
    Finsupp.linearCombination OFlat fun t : ℚ ↦
      if 0 ≤ t then (0, -single t.toNNRat 1) else (single (-t).toNNRat 1, 0)
  let glueInv : OFlat × OFlat[ℚ] →ₗ[OFlat] OFlat[ℚ≥0] × OFlat[ℚ≥0] :=
    .coprod (Algebra.linearMap OFlat _) (split ∘ₗ (coeffLinearEquiv OFlat).toLinearMap)
  refine (ofLinearMap (.prod (glueLinear ⟨false⟩).hom (glueLinear ⟨true⟩).hom) glueInv
    ?glue_comp_inv ?inv_comp_glue : (OFlat[ℚ≥0] × OFlat[ℚ≥0]) ≃ₗ[OFlat] OFlat × OFlat[ℚ]).bijective
  · -- The gluing maps after the inverse are the identity of `O^♭ × O^♭[ℚ]`: check it on `1` and on
    -- the monomials `T^t`, whose image under the inverse depends on the sign of `t`.
    dsimp +zetaDelta [glueLinear, pairProj, pointOrTorus, Bool.cond_true, Bool.cond_false]
    ext : 3
    · simp
    · simp
    · simp
      split_ifs with h_nonneg
      · simp_all [Rat.coe_toNNRat, ← single_neg]
      · simp_all [le_of_lt, Rat.coe_toNNRat]
  · -- The inverse after the gluing maps is the identity of `O^♭[ℚ≥0] × O^♭[ℚ≥0]`: check it on the
    -- monomials of each factor; for `T^a` in the first factor the case `a = 0` is done separately.
    dsimp +zetaDelta [glueLinear, pairProj, pointOrTorus, Bool.cond_true, Bool.cond_false]
    ext : 3
    · simp
      split_ifs with h_zero
      · simp_all [AddMonoidAlgebra.one_def, Prod.ext_iff]
      · simp_all
    · simp

private abbrev discCoefficients (N : ModuleCat OFlat) : AbFunctor (CommAlg OFlat) :=
  moduleCoeff (tensorCoeff N)

private abbrev discValues (c : PadicTest) (N : ModuleCat OFlat) : AbFunctor (ModuleCat OFlat) :=
  tensorWith (S := OFlat) OFlat (tilt c) ⋙ moduleCoeff (tensorRight N)

private abbrev underlyingModule : CommAlg OFlat ⥤ ModuleCat OFlat :=
  asModules (𝟭 (CommAlg OFlat))

private noncomputable def discSection (c : PadicTest) (N : ModuleCat OFlat) {X : ModuleCat OFlat}
    (B : ULift.{1} Bool → CommAlg OFlat) (f : ∀ b, X ⟶ underlyingModule.obj (B b))
    (x : (discValues c N).obj X) :
    freeAb (tiltPointsSum B (tensorLeft (tilt c))) ⟶ tilt ⋙ discCoefficients N :=
  freeAb.desc (fun _ t ↦ (discCoefficients N).map t.2.down ((discValues c N).map (f _) x))
    (by intro A B f t; exact (discCoefficients N).map_comp_apply ..)

private lemma discSection_app (c : PadicTest) (N : ModuleCat OFlat) {X : ModuleCat OFlat}
    (B : ULift.{1} Bool → CommAlg OFlat) (f : ∀ b, X ⟶ underlyingModule.obj (B b))
    (x : (discValues c N).obj X) (A : PadicTest)
    (t : (tiltPointsSum B (tensorLeft (tilt c))).obj A) :
    discSection c N B f x A (.of t) =
      (discCoefficients N).map t.2.down ((discValues c N).map (f t.1) x) := freeAb.desc_of ..

private abbrev discPair : ModuleCat OFlat :=
  ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0)

private abbrev discFamily (_ : ULift.{1} Bool) : CommAlg OFlat := monoidAlg ℚ≥0

private lemma projectionObject (b : ULift.{1} Bool) :
    underlyingModule.obj (discFamily b) = ModuleCat.of OFlat (monoidAlg ℚ≥0) := rfl

private noncomputable def discProjection (b : ULift.{1} Bool) :
    discPair ⟶ underlyingModule.obj (discFamily b) :=
  cast (congrArg (fun target : ModuleCat OFlat ↦ discPair ⟶ target)
    (projectionObject b).symm) (pairProj b.down)

private lemma discProjection_eq (b : ULift.{1} Bool) :
    discProjection b = pairProj b.down := by
  unfold discProjection
  rfl

private noncomputable def twoDiscSection (c : PadicTest) (N : ModuleCat OFlat)
    (x : (discValues c N).obj discPair) :
    freeAb (twoDiscs (tensorLeft (tilt c))) ⟶ tilt ⋙ discCoefficients N :=
  discSection c N (X := discPair) discFamily discProjection x

private noncomputable def pointTorusSection (c : PadicTest) (N : ModuleCat OFlat)
    (x : (discValues c N).obj discPair) :
    freeAb (tiltPointsSum pointOrTorus (tensorLeft (tilt c))) ⟶ tilt ⋙ discCoefficients N :=
  discSection c N (X := discPair) pointOrTorus glueLinear x

private abbrev discBase (c : PadicTest) : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt c)

private abbrev pointTorusFree (c : PadicTest) : AbFunctor PadicTest :=
  freeAb (tiltPointsSum pointOrTorus (discBase c))

private def sectionGluing (c : PadicTest) : pointTorusFree c ⟶ freeAb (twoDiscs (discBase c)) :=
  gluing (discBase c)

private abbrev sectionPoint (c A : PadicTest) (b : Bool) :=
  (discBase c).obj (pointOrTorus ⟨b⟩) ⟶ tilt.obj A

private def sectionGenerator (c A : PadicTest) (b : Bool) (t : sectionPoint c A b) :
    (pointTorusFree c).obj A :=
  .of ⟨⟨b⟩, ⟨t⟩⟩

private def sectionGluingAt (c A : PadicTest) (b : Bool) (t : sectionPoint c A b) :
    (freeAb (twoDiscs (discBase c))).obj A :=
  (sectionGluing c).app A (sectionGenerator c A b t)

private def discValueOnGenerator (c A : PadicTest) (N : ModuleCat OFlat)
    (value : (discValues c N).obj discPair) (b : Bool) (t : sectionPoint c A b) :
    (discCoefficients N).obj (tilt.obj A) :=
  (twoDiscSection c N value).app A (sectionGluingAt c A b t)

private def torusValueOnGenerator (c A : PadicTest) (N : ModuleCat OFlat)
    (value : (discValues c N).obj discPair) (b : Bool) (t : sectionPoint c A b) :
    (discCoefficients N).obj (tilt.obj A) :=
  (pointTorusSection c N value).app A (sectionGenerator c A b t)

private lemma twoDiscSection_eval (c A : PadicTest) (N : ModuleCat OFlat)
    (value : (discValues c N).obj discPair) (b : Bool)
    (t : (discBase c).obj (monoidAlg ℚ≥0) ⟶ tilt.obj A) :
    twoDiscSection c N value A (.of ⟨⟨b⟩, ⟨t⟩⟩) =
      (discCoefficients N).map t ((discValues c N).map (pairProj b) value) := by
  apply (discSection_app c N discFamily discProjection value A ⟨⟨b⟩, ⟨t⟩⟩).trans
  exact congrArg (fun (f : discPair ⟶ underlyingModule.obj (discFamily ⟨b⟩)) ↦
    (discCoefficients N).map t ((discValues c N).map f value)) (discProjection_eq ⟨b⟩)

private lemma pointTorusSection_eval (c A : PadicTest) (N : ModuleCat OFlat)
    (value : (discValues c N).obj discPair) (b : Bool) (t : sectionPoint c A b) :
    pointTorusSection c N value A (.of ⟨⟨b⟩, ⟨t⟩⟩) =
      (discCoefficients N).map t ((discValues c N).map (glueLinear ⟨b⟩) value) :=
  discSection_app c N _ _ value A ⟨⟨b⟩, ⟨t⟩⟩

private lemma discValues_map_comp (c A : PadicTest) (N : ModuleCat OFlat)
    (value : (discValues c N).obj discPair) {b b' : CommAlg OFlat} (g : b ⟶ b')
    (proj : discPair ⟶ underlyingModule.obj b) (t : (discBase c).obj b' ⟶ tilt.obj A) :
    (discCoefficients N).map ((discBase c).map g ≫ t) ((discValues c N).map proj value) =
      (discCoefficients N).map t ((discValues c N).map (proj ≫ underlyingModule.map g) value) := by
  erw [Functor.map_comp_apply, Functor.map_comp_apply]
  rfl

private lemma gluingSections_at_point {N : ModuleCat OFlat} (c A : PadicTest)
    (value : (discValues c N).obj discPair)
    (t : sectionPoint c A false) :
    discValueOnGenerator c A N value false t = torusValueOnGenerator c A N value false t := by
  let G := discCoefficients N
  let ψ := tensorLeft (tilt c)
  let L := underlyingModule
  let U : AbFunctor (ModuleCat OFlat) := discValues c N
  let discs := twoDiscSection c N value
  let torus := pointTorusSection c N value
  unfold discValueOnGenerator torusValueOnGenerator sectionGluingAt sectionGluing sectionGenerator
  change discs A ((gluing ψ).app A (.of ⟨⟨false⟩, ⟨t⟩⟩)) =
    torus A (.of ⟨⟨false⟩, ⟨t⟩⟩)
  calc
    _ = discs A (.of ⟨⟨false⟩, ⟨ψ.map (evalZero _) ≫ t⟩⟩) :=
      congrArg (discs A) (gluing_app_false (ψ := ψ) A ⟨t⟩)
    _ = G.map (ψ.map (evalZero _) ≫ t) (U.map (pairProj false) value) :=
      twoDiscSection_eval c A N value false _
    _ = G.map t (U.map (glueLinear ⟨false⟩) value) :=
      discValues_map_comp c A N value (evalZero (pointOrTorus ⟨false⟩)) (pairProj false) t
    _ = _ := (pointTorusSection_eval c A N value false t).symm

private lemma discValues_map_sub (c A : PadicTest) (N : ModuleCat OFlat)
    (value : (discValues c N).obj discPair) {b : CommAlg OFlat}
    (f g : discPair ⟶ underlyingModule.obj b) (t : (discBase c).obj b ⟶ tilt.obj A) :
    (discCoefficients N).map t ((discValues c N).map f value) -
      (discCoefficients N).map t ((discValues c N).map g value) =
        (discCoefficients N).map t ((discValues c N).map (f - g) value) := by
  rw [Functor.map_sub]
  change _ = (discCoefficients N).map t
    ((((discValues c N).map f).hom - ((discValues c N).map g).hom) value)
  rw [AddMonoidHom.sub_apply]
  exact (_root_.map_sub ((discCoefficients N).map t).hom _ _).symm

private lemma gluingSections_at_torus {N : ModuleCat OFlat} (c A : PadicTest)
    (value : (discValues c N).obj discPair)
    (t : sectionPoint c A true) :
    discValueOnGenerator c A N value true t = torusValueOnGenerator c A N value true t := by
  let G := discCoefficients N
  let ψ := tensorLeft (tilt c)
  let L := underlyingModule
  let U : AbFunctor (ModuleCat OFlat) := discValues c N
  let discs := twoDiscSection c N value
  let torus := pointTorusSection c N value
  unfold discValueOnGenerator torusValueOnGenerator sectionGluingAt sectionGluing sectionGenerator
  change discs A ((gluing ψ).app A (.of ⟨⟨true⟩, ⟨t⟩⟩)) =
    torus A (.of ⟨⟨true⟩, ⟨t⟩⟩)
  have pair := gluing_app_true (ψ := ψ) A ⟨t⟩
  rw [pair]
  erw [_root_.map_sub, twoDiscSection_eval, twoDiscSection_eval, pointTorusSection_eval]
  change G.map (ψ.map (discToTorus (-coeHom)) ≫ t) (U.map (pairProj false) value) -
    G.map (ψ.map (discToTorus coeHom) ≫ t) (U.map (pairProj true) value) =
      G.map t (U.map (pairProj false ≫ L.map (discToTorus (-coeHom)) -
        pairProj true ≫ L.map (discToTorus coeHom)) value)
  refine (congrArg₂ (· - ·) (discValues_map_comp c A N value _ _ t)
    (discValues_map_comp c A N value _ _ t)).trans ?_
  exact discValues_map_sub c A N value _ _ t

private lemma gluingSections_eq {N : ModuleCat OFlat} (c : PadicTest)
    (value : (discValues c N).obj discPair) :
    gluing (tensorLeft (tilt c)) ≫
      twoDiscSection c N value =
        pointTorusSection c N value := by
  refine freeAb.hom_ext ?_
  rintro A ⟨⟨_ | _⟩, ⟨t⟩⟩
  · exact gluingSections_at_point c A value t
  · exact gluingSections_at_torus c A value t

/-- Let N be an O^♭-module with B ↦ B ⊗ N satisfying `IsAcyclicOnPerfect`, and c a p-adic test. Then
source and target of `gluing`, base-changed to c^♭, satisfy `FP`, and
the map is bijective on all Ext^n(−, S ↦ S^♭ ⊗ N). -/
lemma isCohomEquiv_gluing_tilt {N} c : let G := moduleCoeff (tensorCoeff
    N); let ψ := tensorLeft (tilt c); IsAcyclicOnPerfect G → FP (freeAb (twoDiscs ψ)) ∧
      FP (freeAb (tiltPointsSum pointOrTorus ψ)) ∧ IsCohomEquiv (tilt ⋙ G) (gluing ψ) := by
  intro G ψ ac
  let L := asModules (𝟭 (CommAlg OFlat))
  let U := tensorWith (S := OFlat) _ (tilt c) ⋙ moduleCoeff (tensorRight N)
  let D := @discSection (p := p) _ c N
  have κ {X} B (h : ∀ b, _) f (e : Bijective fun x ↦ (f ⟨false⟩ x, f ⟨true⟩ x)) :
      Bijective (Abelian.Ext.mk₀ ∘ @D X B f) ∧ _ ∧ FP (freeAb (tiltPointsSum B ψ)) :=
    have u b : PerfectRing (ψ (B b)) p :=
      perfectRing_tensor p_eq_zero_of_algebra_oFlat ⟨_, c.isPerfectTorsionFree_tilt.1⟩ ⟨_, h b⟩
    have ⟨a, _⟩ := forall_and.1 (isBijective_reprBy_iff.1 <| @ac _ <| u ·)
    have := e.map_prod (U ⋙ forget _)
    ⟨(bijective_iff_of_comm_sq (fun _ ↦ by ext; simpa [H.map] using congrArg _ freeAb.hom_ext)
      (.comp (f := fun x b ↦ U.map (f b) x) (.piMap a) (by simp_all [bijective_iff_existsUnique,
      funext_iff])) (sigma_bijective ..)).2 (.piMap fun _ ↦ Abelian.Ext.mk₀_bijective ..), (· + 1 |>
      sigma_bijective (fun a ↦ tilt ⋙ reprBy (ψ (B a))) (tilt ⋙ G) |>.1.subsingleton), by
    (repeat intro); exact (bijective_iff_of_comm_sq (by induction · <;> simp_all [mapₗ, map_push,
      funext_iff]) ((ofBijective (.pi fun _ ↦ mapₗ ..) (sigma_bijective ..)).lTensor _ ≪≫ₗ piRight
      ..).bijective (sigma_bijective ..)).2 (.piMap fun x ↦
      hasFlatBaseChange_of_iso_reprBy homTiltIso.symm ..)⟩
  have pointPerfect (b : ULift.{1} Bool) : PerfectRing (pointOrTorus b) p := by
    rcases b with ⟨_ | _⟩
    · exact instPerfectRingOFlat
    · exact perfectRing_monoidAlgebra ℚ
  obtain ⟨⟨k, _, f⟩, l, _, f'⟩ :=
    κ (fun _ ↦ monoidAlg ℚ≥0) (by simp [perfectRing_monoidAlgebra]) (pairProj ·.down) bijective_id,
    κ pointOrTorus pointPerfect glueLinear bijective_glueLinear
  use f, f', Nat.rec ((k.of_comp_iff _).1 ?_) (by simp [bijective_iff_existsUnique, nontriviality])
  have projection : discProjection = (pairProj ·.down) := funext discProjection_eq
  have pullback : ⇑(H.map (tilt ⋙ G) (gluing ψ) 0) ∘ Abelian.Ext.mk₀ ∘
      D discFamily (pairProj ·.down) = Abelian.Ext.mk₀ ∘ D pointOrTorus glueLinear := by
    funext value
    have equality : gluing ψ ≫ D discFamily (pairProj ·.down) value =
        D pointOrTorus glueLinear value := by
      simpa only [twoDiscSection, pointTorusSection, projection] using
        gluingSections_eq (N := N) c value
    change H.map (tilt ⋙ G) (gluing ψ) 0 (Abelian.Ext.mk₀ (D discFamily (pairProj ·.down) value)) =
        _
    exact (Abelian.Ext.mk₀_comp_mk₀ ..).trans (congrArg Abelian.Ext.mk₀ equality)
  rw [pullback]
  exact l

/-- For every p-adic test c, the map ℤ[h_c]⊗ℤ[V'] → ℤ[h_c]⊗ℤ[V] induced by `gluing`
induces bijections on all Ext^n with coefficients `genericCoeff`, the functor R ↦ ℂ_p
⊗_{O_C} R^. -/
lemma isCohomEquiv_gluing_generic c : IsCohomEquiv genericCoeff (gluing (tensorLeft (tilt c))) :=
  have := IsLocalization.flat ℂ_[p] (.powers (p : OC))
  (isCohomEquiv_gluing_tilt c (isAcyclicAt_almostCoeff isPeriodRingPair_OC.pFlat_smul_eq_zero)).elim
    fun f ⟨g, e⟩ ↦
    ((coeffCompBij_id_iff_restrict (by exact exists_periodAlg_iso_genericAlg.choose)).1
    (.periodAlg_of_almostCoeff f isPeriodRingPair_OC (by clear f; tauto) isPerfectTorsionFree_tilt
    isPerfectTorsionFree_tilt ((coeffCompBij_id_iff_restrict (.refl _)).2 e.bij))).eqv

private lemma freeAb_prod_generator (X Y : PadicTest ⥤ Type 1) (A : PadicTest)
    (x : X.obj A) (y : Y.obj A) :
    freeAb.prod X Y A (.of (x, y)) = FreeAddCommGroup.of x ⊗ₜ[ℤ] FreeAddCommGroup.of y :=
  freeAb.desc_of ..

private lemma tensorInl_tensorLeft {A B D : CommAlg OFlat} (f : B ⟶ D) :
    tensorInl ≫ A ◁ f = (tensorInl : A ⟶ A ⊗ D) := by
  apply CommAlgCat.hom_ext
  ext x
  change Algebra.TensorProduct.map (AlgHom.id OFlat A) f.hom (x ⊗ₜ[OFlat] 1) = x ⊗ₜ[OFlat] 1
  simp

private lemma tensorInr_tensorLeft {A B D : CommAlg OFlat} (f : B ⟶ D) :
    tensorInr ≫ A ◁ f = f ≫ (tensorInr : D ⟶ A ⊗ D) := by
  apply CommAlgCat.hom_ext
  ext x
  change Algebra.TensorProduct.map (AlgHom.id OFlat A) f.hom (1 ⊗ₜ[OFlat] x) =
    1 ⊗ₜ[OFlat] f.hom x
  simp

private lemma tensorInl_whisker_comp {A B D C : CommAlg OFlat} (f : B ⟶ D)
    (g : A ⊗ D ⟶ C) :
    tensorInl ≫ (A ◁ f) ≫ g = tensorInl ≫ g :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (tensorInl_tensorLeft f))

private lemma tensorInr_whisker_comp {A B D C : CommAlg OFlat} (f : B ⟶ D)
    (g : A ⊗ D ⟶ C) :
    (tensorInr ≫ (A ◁ f)) ≫ g = f ≫ tensorInr ≫ g :=
  (congrArg (· ≫ g) (tensorInr_tensorLeft f)).trans (Category.assoc _ _ _)

private lemma abTensor_right_app_tmul (X : AbFunctor PadicTest) {Y Z : AbFunctor PadicTest}
    (f : Y ⟶ Z) (d : PadicTest) (x : X d) (y : Y d) :
    ((abTensor X).map f) d (x ⊗ₜ[ℤ] y) = x ⊗ₜ[ℤ] f d y := by
  change abTensorMap (𝟙 (X.obj d)) (f.app d) (x ⊗ₜ[ℤ] y) = _
  rw [show abTensorMap (𝟙 (X.obj d)) (f.app d) (x ⊗ₜ[ℤ] y) =
      (𝟙 (X.obj d)) x ⊗ₜ[ℤ] f d y from TensorProduct.map_tmul ..]
  rfl

private lemma tensorGluing_naturality {ι : Type 1} (c : ι → PadicTest)
    (v : let ψ (j : ι) := tensorLeft (tilt (c j)); ∀ (B : ULift.{1} Bool → CommAlg OFlat),
      freeAb (sigma fun j ↦ tiltPointsSum B (ψ j)) ⟶
        abTensor (freeAb (sigma fun j ↦ reprBy (c j))) (freeAb (tiltPointsSum B)))
    (v_apply : let ψ (j : ι) := tensorLeft (tilt (c j))
      ∀ (B : ULift.{1} Bool → CommAlg OFlat) (d : PadicTest) (j : ι)
      (b : ULift.{1} Bool) (t : (ψ j).obj (B b) ⟶ tilt.obj d),
      v B d (.of ⟨j, b, ⟨t⟩⟩) =
        FreeAddCommGroup.of ⟨j, ⟨tilt.preimage (tensorInl ≫ t)⟩⟩ ⊗ₜ[ℤ]
          FreeAddCommGroup.of ⟨b, ⟨tensorInr ≫ t⟩⟩) (j : ι) :
    let ψ (j : ι) := tensorLeft (tilt (c j))
    gluing (ψ j) ≫ freeAb.map (sigma.ι (fun k ↦ twoDiscs (ψ k)) j) ≫ v (fun _ ↦ monoidAlg ℚ≥0) =
      freeAb.map (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (ψ k)) j) ≫ v pointOrTorus ≫
        (abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing := by
  intro ψ
  refine freeAb.hom_ext ?_
  rintro A ⟨⟨β⟩, ⟨t⟩⟩
  let discs := fun _ : ULift.{1} Bool ↦ monoidAlg ℚ≥0
  let left := freeAb.map (sigma.ι (fun k ↦ twoDiscs (ψ k)) j)
  let right := freeAb.map (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (ψ k)) j)
  let tensor := (abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing
  change v discs A (left A ((gluing (ψ j)).app A (.of ⟨⟨β⟩, ⟨t⟩⟩))) =
    tensor A (v pointOrTorus A (right A (.of ⟨⟨β⟩, ⟨t⟩⟩)))
  cases β with
  | false =>
    have gluingValue := gluing_app_false (ψ := ψ j) A ⟨t⟩
    rw [gluingValue]
    have lhs := freeAb.map_of (sigma.ι (fun k ↦ twoDiscs (ψ k)) j) A
      ⟨⟨false⟩, ⟨(ψ j).map (evalZero _) ≫ t⟩⟩
    have rhs := freeAb.map_of (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (ψ k)) j) A
      ⟨⟨false⟩, ⟨t⟩⟩
    erw [lhs, rhs]
    change v discs A (.of ⟨j, ⟨false⟩, ⟨(ψ j).map (evalZero _) ≫ t⟩⟩) =
      tensor A (v pointOrTorus A (.of ⟨j, ⟨false⟩, ⟨t⟩⟩))
    erw [v_apply, v_apply]
    have leftRestriction := tensorInl_tensorLeft (A := tilt.obj (c j)) (evalZero
      (pointOrTorus ⟨false⟩))
    have rightRestriction := tensorInr_tensorLeft (A := tilt.obj (c j)) (evalZero
      (pointOrTorus ⟨false⟩))
    have tensorValue := abTensor_right_app_tmul (freeAb (sigma fun k ↦ reprBy (c k))) gluing A
      (FreeAddCommGroup.of ⟨j, ⟨tilt.preimage (tensorInl ≫ t)⟩⟩)
      (FreeAddCommGroup.of ⟨⟨false⟩, ⟨tensorInr ≫ t⟩⟩)
    erw [tensorValue, gluing_app_false A]
    simp [ψ, ← Category.assoc, leftRestriction, rightRestriction]; rfl
  | true =>
    have gluingValue := gluing_app_true (ψ := ψ j) A ⟨t⟩
    rw [gluingValue]
    have leftSub := _root_.map_sub (left.app A).hom
      (.of ⟨⟨false⟩, ⟨(ψ j).map (discToTorus (-coeHom)) ≫ t⟩⟩)
      (.of ⟨⟨true⟩, ⟨(ψ j).map (discToTorus coeHom) ≫ t⟩⟩)
    have rightValue := freeAb.map_of (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (ψ k)) j) A
      ⟨⟨true⟩, ⟨t⟩⟩
    erw [leftSub, _root_.map_sub (v discs |>.app A).hom, rightValue]
    have leftFalse := freeAb.map_of (sigma.ι (fun k ↦ twoDiscs (ψ k)) j) A
      ⟨⟨false⟩, ⟨(ψ j).map (discToTorus (-coeHom)) ≫ t⟩⟩
    have leftTrue := freeAb.map_of (sigma.ι (fun k ↦ twoDiscs (ψ k)) j) A
      ⟨⟨true⟩, ⟨(ψ j).map (discToTorus coeHom) ≫ t⟩⟩
    erw [leftFalse, leftTrue]
    change v discs A (.of ⟨j, ⟨false⟩, ⟨(ψ j).map (discToTorus (-coeHom)) ≫ t⟩⟩) -
      v discs A (.of ⟨j, ⟨true⟩, ⟨(ψ j).map (discToTorus coeHom) ≫ t⟩⟩) =
        tensor A (v pointOrTorus A (.of ⟨j, ⟨true⟩, ⟨t⟩⟩))
    erw [v_apply, v_apply, v_apply]
    have tensorValue := abTensor_right_app_tmul (freeAb (sigma fun k ↦ reprBy (c k))) gluing A
      (FreeAddCommGroup.of ⟨j, ⟨tilt.preimage (tensorInl ≫ t)⟩⟩)
      (FreeAddCommGroup.of ⟨⟨true⟩, ⟨tensorInr ≫ t⟩⟩)
    erw [tensorValue, gluing_app_true A]
    have leftNegative := tensorInl_whisker_comp (discToTorus (-coeHom)) t
    have leftPositive := tensorInl_whisker_comp (discToTorus coeHom) t
    have rightNegative := tensorInr_whisker_comp (discToTorus (-coeHom)) t
    have rightPositive := tensorInr_whisker_comp (discToTorus coeHom) t
    erw [leftNegative, leftPositive, rightNegative, rightPositive, tmul_sub]
    rfl

/-- If ℤ[h_c]⊗i induces bijections on all Ext^n(−, F) for every p-adic test c (i =
`gluing`), then Ext^n(S⊗coker i, F) = 0 for every flat S and every n. -/
lemma subsingleton_coker_gluing {F} (h : ∀ c, IsCohomEquiv F (gluing (tensorLeft (tilt c)))) S
    [HasFlatValues S] : ∀ n, Subsingleton (H (abTensor S (Limits.cokernel gluing)) F n) := by
  refine (isCohomEquiv_iff_subsingleton (.map ⟨ShortComplex.exact_cokernel _⟩ _)).1
    (IsBijective.eqv <| ((Comparison.id F).devissage (abTensor.flip _)
      (abTensor.flip.map _)).bijective_of_sigma_repr ?_ S)
  intro ι c n
  let ψ (j : ι) : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt (c j))
  -- A map out of `(c j)^♭ ⊗ B b` is sent to its two restrictions; `tilt` is fully faithful.
  let u (B : ULift.{1} Bool → CommAlg OFlat) :
      (sigma fun j ↦ tiltPointsSum B (ψ j)) ⟶ (sigma fun j ↦ reprBy (c j)) ⊗ tiltPointsSum B :=
    { app _ := ↾fun ⟨j, b, t⟩ ↦
        (⟨j, ⟨tilt.preimage (tensorInl ≫ t.down)⟩⟩, ⟨b, ⟨tensorInr ≫ t.down⟩⟩)
      naturality d d' f := by
        ext ⟨j, b, t⟩
        have h_restrict : tilt.preimage ((tensorInl ≫ t.down) ≫ tilt.map f) =
            tilt.preimage (tensorInl ≫ t.down) ≫ f := by
          rw [Functor.preimage_comp, Functor.preimage_map]
        exact Prod.ext (Sigma.ext rfl (heq_of_eq (congrArg ULift.up h_restrict))) rfl }
  have u_apply (B : ULift.{1} Bool → CommAlg OFlat) (d : PadicTest) (j : ι)
      (b : ULift.{1} Bool) (t : (ψ j).obj (B b) ⟶ tilt.obj d) :
      u B d ⟨j, b, ⟨t⟩⟩ =
        (⟨j, ⟨tilt.preimage (tensorInl ≫ t)⟩⟩, ⟨b, ⟨tensorInr ≫ t⟩⟩) := rfl
  have hu_bijective (B : ULift.{1} Bool → CommAlg OFlat) (d : PadicTest) : Bijective (u B d) := by
    -- The inverse sends a pair of maps to the induced map on the tensor product.
    let uInv : ((sigma fun j ↦ reprBy (c j)) ⊗ tiltPointsSum B).obj d →
        (sigma fun j ↦ tiltPointsSum B (ψ j)).obj d :=
      fun (⟨j, ⟨f⟩⟩, ⟨b, ⟨t⟩⟩) ↦
        ⟨j, b, ⟨ofHom (Algebra.TensorProduct.productMap (tilt.map f).hom t.hom)⟩⟩
    refine bijective_iff_has_inverse.mpr
      ⟨uInv, fun ⟨j, b, ⟨t⟩⟩ ↦ ?_, fun ⟨⟨j, ⟨f⟩⟩, b, ⟨t⟩⟩ ↦ ?_⟩
    · -- An algebra map out of `(c j)^♭ ⊗ B b` is determined by its two restrictions.
      have h_product :
          Algebra.TensorProduct.productMap (t.hom.comp Algebra.TensorProduct.includeLeft)
            (t.hom.comp Algebra.TensorProduct.includeRight) = t.hom :=
        Algebra.TensorProduct.ext (Algebra.TensorProduct.productMap_left ..)
          (Algebra.TensorProduct.productMap_right ..)
      rw [u_apply]
      have assembled :
          ofHom (Algebra.TensorProduct.productMap (t.hom.comp Algebra.TensorProduct.includeLeft)
            (t.hom.comp Algebra.TensorProduct.includeRight)) = t := by
        exact CommAlgCat.hom_ext h_product
      have left : tilt.map (tilt.preimage (tensorInl ≫ t)) = tensorInl ≫ t :=
        Functor.map_preimage tilt _
      dsimp only [uInv]
      rw [left]
      exact congrArg (fun f : (ψ j).obj (B b) ⟶ tilt.obj d ↦
        (⟨j, b, ⟨f⟩⟩ : (sigma fun j ↦ tiltPointsSum B (ψ j)).obj d)) assembled
    · let assembled : (ψ j).obj (B b) ⟶ tilt.obj d :=
        ofHom (Algebra.TensorProduct.productMap (tilt.map f).hom t.hom)
      change u B d ⟨j, b, ⟨assembled⟩⟩ = _
      rw [u_apply]
      have left : tensorInl ≫ assembled = tilt.map f :=
        CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
      have right : tensorInr ≫ assembled = t :=
        CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
      rw [left, right, Functor.preimage_map]
  -- So the cohomology of `ℤ[⊔ h_{c j}] ⊗ ℤ[⊔ Hom(B b, –^♭)]` is the product over `j` of that of
  -- the `ℤ[⊔ Hom((c j)^♭ ⊗ B b, –^♭)]`.
  let v (B : ULift.{1} Bool → CommAlg OFlat) :
      freeAb (sigma fun j ↦ tiltPointsSum B (ψ j)) ⟶
        abTensor (freeAb (sigma fun j ↦ reprBy (c j))) (freeAb (tiltPointsSum B)) :=
    freeAb.map (u B) ≫ freeAb.prod _ _
  have v_apply (B : ULift.{1} Bool → CommAlg OFlat) (d : PadicTest) (j : ι)
      (b : ULift.{1} Bool) (t : (ψ j).obj (B b) ⟶ tilt.obj d) :
      v B d (.of ⟨j, b, ⟨t⟩⟩) =
        FreeAddCommGroup.of ⟨j, ⟨tilt.preimage (tensorInl ≫ t)⟩⟩ ⊗ₜ[ℤ]
          FreeAddCommGroup.of ⟨b, ⟨tensorInr ≫ t⟩⟩ := by
    let X := sigma fun k ↦ reprBy (c k)
    let Y := tiltPointsSum B
    have generator := (freeAb.map_of (u B) d ⟨j, b, ⟨t⟩⟩).trans
      (congrArg FreeAddCommGroup.of (u_apply B d j b t))
    exact (congrArg (freeAb.prod X Y d ·) generator).trans
      (freeAb_prod_generator X Y d _ _)
  have hv_bijective (B : ULift.{1} Bool → CommAlg OFlat) : Bijective fun x j ↦
      map F (freeAb.map (sigma.ι (fun j ↦ tiltPointsSum B (ψ j)) j)) n (map F (v B) n x) :=
    have hv_eqv : IsCohomEquiv F (v B) :=
      (IsCohomEquiv.of_bijective (hu_bijective B)).comp_iff.2 (.of_isIso _)
    (sigma_bijective ..).comp (hv_eqv n)
  have h_square := tensorGluing_naturality c v v_apply
  refine (bijective_iff_of_comm_sq (fun x ↦ ?_) (hv_bijective _) (hv_bijective _)).2
    (.piMap fun j ↦ h (c j) n)
  ext j
  simpa [← H.map_comp, ψ] using congrArg (fun φ ↦ map F φ n x) (h_square j)

end

end GRH
