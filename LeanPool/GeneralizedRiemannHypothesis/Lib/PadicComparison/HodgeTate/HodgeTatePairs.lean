/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Unitization
public import Mathlib.RingTheory.LocalRing.Pullback
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Duality.Contraction
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.GenericFibreTests

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Tests with affine spaces of lifts modulo ξ², contraction class and its powers. -/

@[expose] public section

namespace GRH

noncomputable section

section

open CategoryTheory TensorProduct Functor Ideal PadicTest MonoidalCategory Quotient Submodule ZMod
variable {p} [ThePrime p] (c : PadicTest) (I :
  Ideal c.GenericRing) {S X} [CommRing S] [AddCommMonoid X]

instance (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive :=
  instAdditiveComp ..

/-- For submodules κ(d, f) of X indexed by maps of tests f: c → d, the submodule of y such that,
for some a ∈ I, y ∈ κ(d, f) whenever f makes 1 − a a unit. -/
def PadicTest.nearZeros [Module S X] (κ : ∀ {d}, (c ⟶ d) → Submodule S X) : Submodule S X :=
  ⟨⟨⟨{y | ∃ a ∈ I, ∀ d f, IsUnit (mapGeneric f (1 - a)) → y ∈ @κ d f}, fun ⟨a, _⟩ ⟨b, _⟩ ↦
  ⟨1 - (1 - a) * (1 - b), by simp_all [← eq_zero_iff_mem, add_mem]⟩⟩, by aesop⟩, by aesop⟩

variable (Ω) [CommRing.{0} Ω] [Algebra Ω ℂ_[p]]

/-- The functor sending a p-adic test with ring R to R[1/p], a test over Ω with algebra
structure through Ω → ℂ_p. -/
def genericTestOver : PadicTest ⥤ TestOver Ω :=
  ObjectProperty.lift _ (genericAlg ⋙ restrictAlg ..) (·.isTest.localization)

end

open AddCommGrpCat thickeningOver CategoryTheory CliffordAlgebra ExteriorAlgebra HodgeTest TotalH


/-- A pair (S, M) of a p-adic test S and the free module M = T^n over T = S[1/p], given by S and
the rank n. -/
structure HodgeTatePair {p k} [Field k] [EmbeddedInQpBar p k] where
  /-- The p-adic test that supplies the base ring. -/
  test : PadicTest
  /-- The rank of the free module over the generic ring of the test. -/
  rank : ℕ

seal thickeningOver PadicTest.genericAlg

variable {p k} [Field k] [EmbeddedInQpBar p k] (X : HodgeTatePair) (t : k)

/-- For a pair (S,M), the k-algebra T = S[1/p]. -/
abbrev HodgeTatePair.GenericRing := genericOver X.test

/-- A map of p-adic test pairs consists of the underlying test map and a semilinear map to
the scalar and vector components of the target. -/
abbrev HodgeTatePair.hom (X Y : HodgeTatePair) :=
  Σ f : X.test ⟶ Y.test,
    (Fin X.rank → X.GenericRing) →ₛₗ[((genericOver.map f).hom : X.GenericRing →+* Y.GenericRing)]
      Y.GenericRing × (Fin Y.rank → Y.GenericRing)

/-- Compose maps of p-adic test pairs by transporting the first scalar component and applying
the second map to the vector component. -/
def HodgeTatePair.compHom {X Y Z : HodgeTatePair} (f : X.hom Y) (g : Y.hom Z) :
    X.hom Z := by
  refine ⟨f.1 ≫ g.1, {
    toFun := fun m ↦
      let y := g.2 (f.2 m).2
      (genericOver.map g.1 (f.2 m).1 + y.1, y.2)
    map_add' := ?_
    map_smul' := ?_
  }⟩
  · intro a b
    apply Prod.ext
    · simp only [map_add, Prod.fst_add, Prod.snd_add]
      abel
    · simp only [map_add, Prod.snd_add]
  · intro r m
    have scalar :
        genericOver.map (f.1 ≫ g.1) r = genericOver.map g.1 (genericOver.map f.1 r) := by
      rw [Functor.map_comp]
      rfl
    let a : Y.GenericRing := genericOver.map f.1 r
    let b : Z.GenericRing := genericOver.map g.1 a
    have first : (f.2 (r • m)).1 = a * (f.2 m).1 :=
      congrArg Prod.fst (f.2.map_smulₛₗ r m)
    have second : (f.2 (r • m)).2 = a • (f.2 m).2 :=
      congrArg Prod.snd (f.2.map_smulₛₗ r m)
    have outer : g.2 (a • (f.2 m).2) = b • g.2 (f.2 m).2 :=
      g.2.map_smulₛₗ a (f.2 m).2
    apply Prod.ext
    · change genericOver.map g.1 (f.2 (r • m)).1 + (g.2 (f.2 (r • m)).2).1 =
        genericOver.map (f.1 ≫ g.1) r *
          (genericOver.map g.1 (f.2 m).1 + (g.2 (f.2 m).2).1)
      rw [first, second, outer, map_mul, scalar, mul_add]
      rfl
    · change (g.2 (f.2 (r • m)).2).2 =
        genericOver.map (f.1 ≫ g.1) r • (g.2 (f.2 m).2).2
      rw [second, outer, scalar]
      rfl

@[simp] lemma HodgeTatePair.compHom_fst {X Y Z : HodgeTatePair}
    (f : X.hom Y) (g : Y.hom Z) : (compHom f g).1 = f.1 ≫ g.1 := rfl

@[simp] lemma HodgeTatePair.compHom_snd_apply {X Y Z : HodgeTatePair}
    (f : X.hom Y) (g : Y.hom Z) (m : Fin X.rank → X.GenericRing) :
    (compHom f g).2 m =
      (genericOver.map g.1 (f.2 m).1 + (g.2 (f.2 m).2).1, (g.2 (f.2 m).2).2) := rfl

@[simps] instance HodgeTatePair.instCategory : Category HodgeTatePair := by
  refine @Category.mk _ {
    Hom := HodgeTatePair.hom
    id _ := ⟨𝟙 _, ⟨(0, ·), by simp⟩, by simp⟩
    comp := HodgeTatePair.compHom
  } ?_ ?_ ?_
  · intros
    exact congr(⟨_, $(by
      ext <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, Prod.mk.eta]
        <;> rfl')⟩)
  · intros
    exact congr(⟨_, $(by
      ext <;> simp only [CategoryTheory.Functor.map_id, CommAlgCat.hom_id, AlgHom.coe_id,
        id_eq, LinearMap.coe_mk, AddHom.coe_mk, add_zero, Prod.mk.eta] <;> rfl')⟩)
  · intro W X Y Z f g h
    exact congr(⟨_, $(by
      apply LinearMap.ext
      intro m
      change (HodgeTatePair.compHom (HodgeTatePair.compHom f g) h).2 m =
        (HodgeTatePair.compHom f (HodgeTatePair.compHom g h)).2 m
      rw [compHom_snd_apply (compHom f g) h m, compHom_snd_apply f (compHom g h) m,
        compHom_snd_apply f g m, compHom_snd_apply g h (f.2 m).2]
      simp [Functor.map_comp, add_assoc])⟩)

/-- The forgetful functor from pairs (S,M) to p-adic tests, sending (f,φ) to f. -/
def HodgeTatePair.toTest : HodgeTatePair ⥤ PadicTest := .mk test (·.1)

/-- The functor (S,M) ↦ (T,M) to the tests of Hodge cohomology, sending (f,φ) to the ring map
induced by f and the second component of φ. -/
def HodgeTatePair.toHodgeTest : HodgeTatePair ⥤ HodgeTest k := by refine ⟨(⟨·.GenericRing, _⟩),
  (⟨_, .snd .. ∘ₛₗ ·.2⟩), ?_, ?_⟩ <;> intros <;> apply HodgeTest.hom_ext <;> aesop

/-- For a pair (S,M), the k-algebra B_S ×_T (T ⊕ M), with B_S as in `thickeningOver` and T ⊕ M the
trivial square-zero extension. -/
abbrev HodgeTatePair.PairRing :=
  (thickeningOver.proj X.test).hom'.pullback (TrivSqZeroExt.fstHom k _ (Fin X.rank → X.GenericRing))

/-- The functor (S,M) ↦ B_{S,M} = B_S ×_T (T ⊕ M) to k-algebras; a morphism (f,(φ₀,φ₁)) acts by
(b,m) ↦ (f(b) + μφ₀(m), φ₁(m)). -/
def HodgeTatePair.pairAlg : HodgeTatePair ⥤ CommAlg k := by
  refine ⟨(.of k ·.PairRing), @fun X _ f ↦ CommAlgCat.ofHom (by
    have e (x : X.PairRing) := x.property ▸ thickeningOver.proj.naturality_apply f.1 x.val.1
    refine .codRestrict (.prod {
      toFun := fun x : X.PairRing ↦
        thickeningOver.map f.1 x.val.1 + thickeningOver.mulMu _ (f.2 x.val.2.snd).1
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_
      } (((toHodgeTest ⋙ sqZeroExt).map f).hom'.comp (.pullbackSnd ..))) _ fun x ↦
      (map_add ..).trans
      ((add_eq_left.2 (proj_mulMu ..)).trans (e x))
    all_goals as_aux_lemma =>
      intros
      first
      | solve
          | simp [*, add_mul, mul_add, ← mulMu_proj_mul _, proj_mulMu,
              TrivSqZeroExt.algebraMap_eq_inl', mul_comm (mulMu _ _)]
      | simp [*, add_mul, mul_add, ← mulMu_proj_mul _, proj_mulMu, mul_comm (mulMu _ _)]
        abel), ?_, ?_⟩
  · intro X
    ext : 4 <;> (simp; rfl)
  · intro X Y Z f g
    ext x : 4
    · change thickeningOver.map (f.1 ≫ g.1) x.val.1 +
          mulMu Z.test ((compHom f g).2 x.val.2.snd).1 =
        thickeningOver.map g.1
            (thickeningOver.map f.1 x.val.1 + mulMu Y.test (f.2 x.val.2.snd).1) +
          mulMu Z.test (g.2 (f.2 x.val.2.snd).2).1
      rw [compHom_snd_apply]
      simp [Functor.map_comp, ← map_mulMu, add_assoc]
    · change ((toHodgeTest ⋙ sqZeroExt).map (f ≫ g)) x.val.2 =
        ((toHodgeTest ⋙ sqZeroExt).map g) (((toHodgeTest ⋙ sqZeroExt).map f) x.val.2)
      rw [Functor.map_comp]
      rfl

/-- The natural projection of k-algebras B_S ×_T (T ⊕ M) → T ⊕ M. -/
def HodgeTatePair.toSqZero :
  pairAlg ⟶ toHodgeTest ⋙ sqZeroExt where app _ := CommAlgCat.ofHom (.pullbackSnd ..)

/-- The natural map of k-algebras B_S ×_T (T ⊕ M) → T. -/
def HodgeTatePair.toGeneric : pairAlg ⟶ toTest ⋙ genericOver := toSqZero ≫ {app _ := baseProj _}

/-- The functor sending a pair (S,M) to the abelian group ⋀_T M, the restriction of the
coefficients of Hodge cohomology. -/
abbrev HodgeTatePair.formCoeff := toHodgeTest ⋙ hodgeCoeff

/-- The coefficient functor `genericCoeff` on p-adic tests, restricted to pairs along (S,M) ↦
S. -/
abbrev HodgeTatePair.scalarCoeff := toTest ⋙ genericCoeff

instance HodgeTatePair.instActF : CoeffAction k scalarCoeff :=
  ⟨.comp ⟨(restrictAlong _).mapEnd _, rfl, by tauto⟩ CoeffAction.act⟩

attribute [local simp] Algebra.algebraMap_eq_smul_one mul_add

/-- The cocycle from Λ = ⋀M to itself that assigns to a morphism (f,(φ₀,φ₁)) the contraction
with φ₀. -/
def HodgeTatePair.contractionCocycle : Cocycle formCoeff formCoeff :=
  ⟨(AddCommGrpCat.uliftFunctor.map <| ofHom <| contraction ·.2 |>.toAddMonoidHom), fun f
  g ↦ have components m := compHom_snd_apply f g m
  have h x : contraction _ x = exteriorMapSnd g.2 (contraction _ x) +
    contraction _ (exteriorMapSnd f.2 x) ∧ exteriorMapSnd (f ≫ g).2 x = exteriorMapSnd g.2
        (exteriorMapSnd f.2 x) := by
    induction x using left_induction with
    | algebraMap r =>
        simp only [comp_def, compHom_fst, Algebra.algebraMap_eq_smul_one, LinearMap.map_smulₛₗ,
          RingHom.coe_coe, contraction_one, smul_zero, map_zero, exteriorMap_smul, map_one,
          add_zero, Functor.map_comp, CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply,
          and_true]
        apply ((contraction (compHom f g).2).map_smulₛₗ r 1).trans
        rw [contraction_one, smul_zero]
    | add x y hx hy =>
        rcases hx with ⟨hx₁, hx₂⟩
        rcases hy with ⟨hy₁, hy₂⟩
        simp only [map_add, hx₁, hx₂, hy₁, hy₂, and_true]
        abel
    | ι_mul x m hx =>
        rcases hx with ⟨hx₁, hx₂⟩
        change contraction (compHom f g).2 x = _ at hx₁
        change exteriorMapSnd (compHom f g).2 x = _ at hx₂
        change contraction (compHom f g).2 (ExteriorAlgebra.ι _ m * x) = _ ∧
          exteriorMapSnd (compHom f g).2 (ExteriorAlgebra.ι _ m * x) = _
        constructor
        · rw [contraction_iota_mul (compHom f g).2 m x, hx₁, hx₂, components m]
          simp [mul_add, add_smul, exteriorMapSnd]
          abel
        · simp only [map_mul]
          rw [hx₂]
          congr 1
          simp only [exteriorMap_iota, LinearMap.comp_apply]
          apply congrArg (ExteriorAlgebra.ι _)
          have same := congrArg Prod.snd (components m)
          exact same
  ext (congrArg _ <| h ·.down |>.1)⟩

/-- For h ≥ 0, the element of total Ext(Λ,F) that is the h-th Yoneda power of the class of the
contraction cocycle, followed by the projection ε to degree zero. -/
def HodgeTatePair.contractionPow : ℕ → TotalH formCoeff scalarCoeff
  | 0 => .homClass ⟨fun X ↦ AddCommGrpCat.uliftFunctor.map (ofHom (@algebraMapInv _ _ (_ →
    X.GenericRing) ..).toAddMonoidHom), fun _ _ f ↦ ext (congr(⟨$(algebraMapInv_exteriorMap
    (toHodgeTest.map f).2 ·.down)⟩))⟩ | h + 1 => .comp contractionCocycle.cohomClass
        (contractionPow h)

/-- The natural map Λ ⊗ Λ → Λ given by the wedge product in ⋀_T M. -/
abbrev HodgeTatePair.wedgePairing : abTensor formCoeff formCoeff ⟶ formCoeff :=
  toHodgeTest.whiskerLeft exteriorAlg.mulPairing

lemma HodgeTatePair.act_comp_contractionPow h : comp (.homClass
  (toHodgeTest.whiskerLeft (End.asHom (CoeffAction.act t))))
  (contractionPow h) = t • contractionPow h := by
  induction h with
  | zero =>
    simp only [smul_eq_comp, contractionPow, ← homClass_comp]
    congr 1
    ext C x
    let form : ExteriorAlgebra C.GenericRing (Fin C.rank → C.GenericRing) := x.down
    change ULift.up (algebraMapInv (t • form)) = ULift.up (t • algebraMapInv form)
    exact congrArg ULift.up (algebraMapInv (R := C.GenericRing).map_smul_of_tower t _)
  | succ h ih =>
    let action : formCoeff ⟶ formCoeff :=
      toHodgeTest.whiskerLeft (End.asHom (CoeffAction.act t))
    have commutes : comp contractionCocycle.cohomClass (.homClass action) =
        comp (.homClass action) contractionCocycle.cohomClass :=
      contractionCocycle.cohomClass_naturality contractionCocycle action action fun C _ f ↦
        ext fun x ↦ by
          let form : ExteriorAlgebra C.GenericRing (Fin C.rank → C.GenericRing) := x.down
          change ULift.up (contraction f.2 (t • form)) =
            ULift.up (t • contraction f.2 form)
          exact congrArg ULift.up (by simpa using! (contraction f.2).map_smul' (t • 1) form)
    rw [contractionPow, ← TotalH.comp_assoc_of_sq commutes, ih, comp_smul]

lemma HodgeTatePair.scaleModule_comp_contractionPow h : pullbackAlong
  (toHodgeTest.whiskerLeft (scaleModule t _)) (contractionPow h) = t ^ h • contractionPow h := by
  induction h with
  | zero =>
    simp only [contractionPow, ← homClass_comp, pow_zero, one_smul]
    congr 1
    ext C x
    exact congrArg ULift.up (algebraMapInv_exteriorMap (scaleModule t (𝟭 _) _).2 x.down)
  | succ h ih =>
    rw [contractionPow, ← TotalH.comp_assoc_of_sq (contractionCocycle.cohomClass_naturality ..),
      ← homClass_comp_homClass_comp, act_comp_contractionPow, comp_smul, ih, smul_smul, comp_smul,
      pow_succ']
    intro _ _ f
    have := f.2.map_smul' (t • 1)
    refine ext (congrArg _ <| (fun x ↦ ?_ : ∀ x, contraction f.2 (exteriorMap (t • .id) x) =
      t • exteriorMap (t • .id) (contraction f.2 x) ∧ exteriorMapSnd f.2 (exteriorMap (t • .id) x) =
      exteriorMap (t • .id) (exteriorMapSnd f.2 x)) ·.down |>.1)
    induction x using left_induction <;> simp_all [-LinearMap.map_smul_of_tower]; module

end

end GRH
