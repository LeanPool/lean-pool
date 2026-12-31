/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.HodgeTatePairs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Hodge–Tate map in weight h: definition, naturality, scaling, multiplicativity. -/

@[expose] public section

namespace GRH

open AddCommGrpCat CategoryTheory HodgeTatePair Finset TotalH TensorProduct

attribute [local simp] Functor.curryObj contractionPow H.smul_eq_push H.map H.push comp_assoc
  cup_comp_homClass_left

variable {p k} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)} {q h} (α :
  N' ⟶ N) (x : HodgeH N q) {n}

/-- For a functor N from k-algebras to abelian groups, the total cohomology of (S,M) ↦
N(B_{S,M}) with coefficients F on the category of pairs; the target of λ_h. -/
abbrev PairH N := TotalH (pairAlg ⋙ N) scalarCoeff

/-- The Hodge–Tate map λ_h: restrict a Hodge class along B_{S,M} → T ⊕ M, apply the h-th power
of the contraction class, and project ⋀M to degree zero. -/
noncomputable def hodgeTateMap (h : ℕ) : HodgeH N q →ₗ[k] PairH N :=
  ⟨⟨((Comparison.restrict toHodgeTest _).pull (Functor.whiskerRight
  toSqZero N) q · |>.toTotalH.comp (contractionPow h)), by simp⟩, by simp [← comp_smul,
  ← act_comp_contractionPow, comp_assoc_of_eq, of_comp_homClass, Comparison.pull]⟩

/-- For α: N' → N, the k-linear pull-back from total Ext(N∘B,F) to total Ext(N'∘B,F), where B is
(S,M) ↦ B_{S,M}. -/
noncomputable def PairH.map : PairH N →ₗ[k] PairH N' :=
  ⟨(pullbackAlong (pairAlg.whiskerLeft α)).toAddHom, comp_smul⟩

/-- The k-linear map from the degree-n cohomology of N(T) on p-adic tests to total Ext(N∘B,F):
restrict along B_{S,M} → T and include as the degree-n summand. -/
noncomputable def restrictToPairs : H (genericOver ⋙ N) genericCoeff n →ₗ[k] PairH N :=
  { toFun := Abelian.Ext.toTotalH ∘
      (Comparison.restrict toTest _).pull (Functor.whiskerRight toGeneric N) n
    map_add' := by simp
    map_smul' := by
      intro t y
      simp [smul_eq_comp, of_comp_homClass, Comparison.pull, H.map, H.push,
        Functor.mapExtAddHom, H.smul_eq_push, Abelian.Ext.mapExactFunctor_comp,
        Abelian.Ext.mapExactFunctor_mk₀]
      rfl }

lemma restrictToPairs_map x : restrictToPairs (.map _ (genericOver.whiskerLeft α) n x) = .map α
  (restrictToPairs x) := by simpa using! (Comparison.pull_comp_restrictAlong (.mk₀ α) ..).symm

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- The Hodge–Tate map λ_h is natural: for α: N' → N and a Hodge class x on N, λ_h(α^* x) = α^*
λ_h(x). -/
lemma hodgeTateMap_map : hodgeTateMap h (.map α x) = .map α (hodgeTateMap h x) := by
  simpa using! (comp_assoc_of_eq (Comparison.pull_comp_restrictAlong (.mk₀ α) ..) _).symm

/-- For t in k and a Hodge class x of any degree, the Hodge–Tate map in weight h satisfies
λ_h(s_t x) = t^h λ_h(x), where s_t is the scaling induced by (a, m) ↦ (a, tm). -/
lemma hodgeTateMap_scale t (x : HodgeH N q) : hodgeTateMap h (.scale t x) =
  t ^ h • hodgeTateMap h x := by
  erw [← comp_smul, ← scaleModule_comp_contractionPow, ← (x.mapExactFunctor_restrictAlong_id ▸
    mapExactFunctor_naturality ((Functor.whiskeringLeft ..).map _) x :)]
  simp [hodgeTateMap, comp_assoc_of_eq, of_comp_homClass, Comparison.pull]; rfl

variable {a b} [HasFlatValues N] {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x :
  HodgeH N a) (y : HodgeH N' b) (e : b + a = n)

/-- For y in total Ext(L,F), the k-linear map x ↦ x × y from total Ext(M,F) to total Ext(M ⊗
L,F): external product followed by multiplication in F. -/
noncomputable def HodgeTatePair.cross (y : TotalH L scalarCoeff) :
  TotalH M scalarCoeff →ₗ[k] TotalH (abTensor M L) scalarCoeff where
  toFun x := (x.cup y).comp (.homClass
    (toTest.whiskerLeft (PadicTest.genericAlg ⋙ forget₂ ..).mulPairing))
  map_add' := by simp [TotalH.cup, TotalH.comp_assoc]
  map_smul' := by
    intro t x
    simp only [RingHom.id_apply, smul_eq_comp, cup_comp_homClass_left, TotalH.comp_assoc]
    repeat erw [← homClass_comp]
    refine congrArg (comp (x.cup y)) (congrArg TotalH.homClass ?_)
    exact abTensor_hom_ext fun _ _ _ ↦ congrArg _ (smul_mul_assoc ..)


private noncomputable def HodgeTatePair.tensorContraction :
    Cocycle (abTensor formCoeff formCoeff)
      (piAbFunctor fun _ : Bool ↦ abTensor formCoeff formCoeff) where
  component f := ofHom (.pi fun b ↦
    (cond b (abTensorMap (contractionCocycle.component f) (formCoeff.map f))
      (abTensorMap (formCoeff.map f) (contractionCocycle.component f))).hom)
  cocycle_comp f g := addCommGrp_tensor_hom_ext <| by
    intro a b
    ext j
    cases j
    · change formCoeff.map (f ≫ g) a ⊗ₜ[ℤ] contractionCocycle.component (f ≫ g) b =
        formCoeff.map g (formCoeff.map f a) ⊗ₜ[ℤ]
            formCoeff.map g (contractionCocycle.component f b) +
          formCoeff.map g (formCoeff.map f a) ⊗ₜ[ℤ]
            contractionCocycle.component g (formCoeff.map f b)
      erw [Functor.map_comp, contractionCocycle.cocycle_comp]
      simp [tmul_add]
    · change contractionCocycle.component (f ≫ g) a ⊗ₜ[ℤ] formCoeff.map (f ≫ g) b =
        formCoeff.map g (contractionCocycle.component f a) ⊗ₜ[ℤ]
            formCoeff.map g (formCoeff.map f b) +
          contractionCocycle.component g (formCoeff.map f a) ⊗ₜ[ℤ]
            formCoeff.map g (formCoeff.map f b)
      erw [Functor.map_comp, contractionCocycle.cocycle_comp]
      simp [add_tmul]

private lemma abTensorMap_tmul {A B A' B' : Ab} (f : A ⟶ A') (g : B ⟶ B')
    (u : A) (v : B) : abTensorMap f g (u ⊗ₜ[ℤ] v) = f u ⊗ₜ[ℤ] g v :=
  TensorProduct.map_tmul ..

private lemma HodgeTatePair.cup_comp_tensorContraction_true (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    (comp (.cup x.toTotalH y) tensorContraction.cohomClass).comp
        (.homClass (piAbFunctor.π _ true)) =
      .cup (x.toTotalH.comp contractionCocycle.cohomClass) y := by
  let split (c : HodgeTatePair) :
      contractionCocycle.extension.X₃.obj c ⟶ contractionCocycle.extension.X₂.obj c :=
    ofHom (.inr _ (formCoeff c))
  simp_rw [TotalH.cup, TotalH.map_comp, comp_assoc]
  erw [map_extClass contractionCocycle.shortExact_extension]
  refine congrArg (_ ∘ _) <| .trans (tensorContraction.cohomClass_comp_eq_extClass
    (S := contractionCocycle.extension.map (abTensor.flip formCoeff)) _ (𝟙 _)
      (piAbFunctor.π _ true) (fun c ↦ abTensorMap (split c) (𝟙 (formCoeff c))) ?_ ?_) id_comp
  · intro c
    apply addCommGrp_tensor_hom_ext
    intro u v
    change abTensorMap (contractionCocycle.extension.g.app c) (𝟙 (formCoeff c))
      (abTensorMap (split c) (𝟙 (formCoeff c)) (u ⊗ₜ[ℤ] v)) = u ⊗ₜ[ℤ] v
    erw [abTensorMap_tmul]
    rfl
  · intro c d f
    apply addCommGrp_tensor_hom_ext
    intro u v
    let F := formCoeff.map f
    change abTensorMap (contractionCocycle.extension.X₂.map f) F
      (abTensorMap (split c) (𝟙 (formCoeff c)) (u ⊗ₜ[ℤ] v)) =
      abTensorMap (contractionCocycle.extension.f.app d) (𝟙 (formCoeff d))
        (abTensorMap (contractionCocycle.component f) F (u ⊗ₜ[ℤ] v)) +
      abTensorMap (split d) (𝟙 (formCoeff d)) (abTensorMap F F (u ⊗ₜ[ℤ] v))
    repeat erw [abTensorMap_tmul]
    let pair := contractionCocycle.extension.X₂.obj d
    change ((F 0 + contractionCocycle.component f u, F u) : pair) ⊗ₜ[ℤ] F v =
      ((contractionCocycle.component f u, 0) : pair) ⊗ₜ[ℤ] F v +
        ((0, F u) : pair) ⊗ₜ[ℤ] F v
    rw [map_zero, zero_add, ← add_tmul, Prod.mk_add_mk, add_zero, zero_add]

private lemma HodgeTatePair.cup_comp_tensorContraction_false (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    (comp (.cup x.toTotalH y) tensorContraction.cohomClass).comp
        (.homClass (piAbFunctor.π _ false)) =
      (-1) ^ a • .cup x.toTotalH (y.comp contractionCocycle.cohomClass) := by
  let split (c : HodgeTatePair) :
      contractionCocycle.extension.X₃.obj c ⟶ contractionCocycle.extension.X₂.obj c :=
    ofHom (.inr _ (formCoeff c))
  simp_rw [TotalH.cup, TotalH.map_comp, comp_assoc]
  erw [← map_zsmul, map_extClass contractionCocycle.shortExact_extension,
    ← extClass_sign_comm (abTensor_shortExact contractionCocycle.shortExact_extension)]
  refine congrArg (_ ∘ _) <| .trans (tensorContraction.cohomClass_comp_eq_extClass
    (S := contractionCocycle.extension.map (abTensor formCoeff)) _ (𝟙 _)
      (piAbFunctor.π _ false) (fun c ↦ abTensorMap (𝟙 (formCoeff c)) (split c)) ?_ ?_) id_comp
  · intro c
    apply addCommGrp_tensor_hom_ext
    intro u v
    change abTensorMap (𝟙 (formCoeff c)) (contractionCocycle.extension.g.app c)
      (abTensorMap (𝟙 (formCoeff c)) (split c) (u ⊗ₜ[ℤ] v)) = u ⊗ₜ[ℤ] v
    erw [abTensorMap_tmul]
    rfl
  · intro c d f
    apply addCommGrp_tensor_hom_ext
    intro u v
    let F := formCoeff.map f
    change abTensorMap F (contractionCocycle.extension.X₂.map f)
      (abTensorMap (𝟙 (formCoeff c)) (split c) (u ⊗ₜ[ℤ] v)) =
      abTensorMap (𝟙 (formCoeff d)) (contractionCocycle.extension.f.app d)
        (abTensorMap F (contractionCocycle.component f) (u ⊗ₜ[ℤ] v)) +
      abTensorMap (𝟙 (formCoeff d)) (split d) (abTensorMap F F (u ⊗ₜ[ℤ] v))
    repeat erw [abTensorMap_tmul]
    let pair := contractionCocycle.extension.X₂.obj d
    change F u ⊗ₜ[ℤ] ((F 0 + contractionCocycle.component f v, F v) : pair) =
      F u ⊗ₜ[ℤ] ((contractionCocycle.component f v, 0) : pair) +
        F u ⊗ₜ[ℤ] ((0, F v) : pair)
    rw [map_zero, zero_add, ← tmul_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma HodgeTatePair.tensorContraction_comp_wedgePairing :
    (tensorContraction (p := p) (k := k)).cohomClass.comp (.homClass
        ((piAbFunctor.π _ false ≫
              abTensor.map (toHodgeTest.whiskerLeft (HodgeTest.scaleModule (-1 : k) _)) _ +
            piAbFunctor.π _ true) ≫ wedgePairing)) =
      pullbackAlong wedgePairing contractionCocycle.cohomClass :=
  tensorContraction.cohomClass_naturality contractionCocycle wedgePairing _
    fun (c d : HodgeTatePair) (_ : c ⟶ d) ↦ addCommGrp_tensor_hom_ext fun v w ↦
      congrArg _ (contraction_mul _ (neg_one_smul k) v.down w.down)

private lemma contraction_sign_smul {W : Type*} [AddCommMonoid W] [Module k W]
    (w : W) (n : ℕ) (p q r : k) : p • n • r • q • w = n • (p * q * r) • w := by
  simp only [← Nat.cast_smul_eq_nsmul k, smul_smul]
  exact congrArg (· • w) (by ring)

private lemma contractionPow_cup_term {a l j : ℕ} (x : H M formCoeff a)
    (y : TotalH L formCoeff) (jle : j ≤ l) :
    (-1 : k) ^ a • l.choose j • (-1 : k) ^ ((a + j) * (l - j)) •
      cross (comp y (comp contractionCocycle.cohomClass (contractionPow (l - j))))
        (comp (x.comp (.mk₀ (toHodgeTest.whiskerLeft
          (HodgeTest.scaleModule (-1 : k) hodgeCoeff))) (add_zero a)).toTotalH (contractionPow j)) =
    l.choose j • (-1 : k) ^ ((a + j) * (l + 1 - j)) •
      cross (comp y (contractionPow (l + 1 - j))) (comp x.toTotalH (contractionPow j)) := by
  have difference : l + 1 - j = l - j + 1 := by omega
  have sign : (-1 : k) ^ ((a + j) * (l - j + 1)) =
      (-1) ^ a * (-1) ^ j * (-1) ^ ((a + j) * (l - j)) := by ring
  let scale : formCoeff (p := p) (k := k) ⟶ formCoeff :=
    toHodgeTest.whiskerLeft (HodgeTest.scaleModule (-1 : k) hodgeCoeff)
  have scaleClass : (x.comp (.mk₀ scale) (add_zero a)).toTotalH =
      comp x.toTotalH (.homClass scale) := (comp_of _ _ _).symm
  have scaled :
      comp (comp x.toTotalH (.homClass scale)) (contractionPow j) =
        (-1 : k) ^ j • comp x.toTotalH (contractionPow j) := by
    rw [comp_assoc]
    erw [scaleModule_comp_contractionPow, comp_smul]
  rw [difference, sign, contractionPow, scaleClass, scaled, map_smul]
  exact contraction_sign_smul _ _ _ _ _

private lemma contractionPow_cup_succ_expansion (a l : ℕ) (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    comp (.cup x.toTotalH y) (pullbackAlong wedgePairing (contractionPow (l + 1))) =
      (-1 : k) ^ a • comp (.cup
        (x.comp (.mk₀ (toHodgeTest.whiskerLeft
          (HodgeTest.scaleModule (-1 : k) hodgeCoeff))) (add_zero a)).toTotalH
        (comp y contractionCocycle.cohomClass)) (pullbackAlong wedgePairing (contractionPow l)) +
      comp (.cup (x.comp contractionCocycle.shortExact_extension.extClass rfl).toTotalH y)
        (pullbackAlong wedgePairing (contractionPow l)) := by
  let E := tensorContraction (p := p) (k := k)
  have h b : (comp (.cup x.toTotalH y) E.cohomClass).comp (.homClass (piAbFunctor.π _ b)) =
      cond b (.cup (x.toTotalH.comp contractionCocycle.cohomClass) y)
        ((-1) ^ a • .cup x.toTotalH (y.comp contractionCocycle.cohomClass)) := by
    cases b
    · exact cup_comp_tensorContraction_false x y
    · exact cup_comp_tensorContraction_true x y
  let contracted : H M formCoeff (a + 1) :=
    x.comp contractionCocycle.shortExact_extension.extClass rfl
  have contracted_eq : comp x.toTotalH contractionCocycle.cohomClass = contracted.toTotalH :=
    comp_of _ _ rfl
  rw [contractionPow, ← TotalH.comp_assoc_of_sq tensorContraction_comp_wedgePairing]
  simp only [homClass, Preadditive.add_comp, Category.assoc, Abelian.Ext.mk₀_add, map_add,
    homClass_comp, ← comp_assoc, AddMonoidHom.add_apply, h, contracted_eq, Int.reduceNeg,
    cond_eq_ite, Bool.false_eq_true, ↓reduceIte, map_zsmul, AddMonoidHom.smul_apply,
    ← cup_comp_homClass_left, contracted]
  let scale : formCoeff (p := p) (k := k) ⟶ formCoeff :=
    toHodgeTest.whiskerLeft (HodgeTest.scaleModule (-1 : k) hodgeCoeff)
  have scaleClass : comp x.toTotalH (.homClass scale) =
      (x.comp (.mk₀ scale) (add_zero a)).toTotalH := comp_of _ _ _
  erw [scaleClass, comp_assoc]
  have associate := comp_assoc (x := .cup contracted.toTotalH y)
    (.homClass wedgePairing) (contractionPow l)
  dsimp only [contracted] at associate
  erw [associate]
  simp only [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- Binomial rule: for x in Ext^a(M,Λ) and y in total Ext(L,Λ), the wedge product x × y followed
by u_l = `contractionPow` l equals ∑_{h ≤ l} C(l,h)(−1)^{(a+h)(l−h)} (x·u_h) × (y·u_{l−h}). -/
lemma HodgeTatePair.contractionPow_cup l (x : H M _ a) (y : TotalH L _) :
  comp (.cup x.toTotalH y) (pullbackAlong wedgePairing (contractionPow l)) = ∑ h ∈ range (l +
  1), l.choose h • (-1 : k) ^ ((a + h) * (l - h)) • cross (comp y (contractionPow (l - h)))
  (comp x.toTotalH (contractionPow h)) := by
  induction l generalizing a y with
  | zero =>
    let project : formCoeff (p := p) (k := k) ⟶ scalarCoeff :=
      ⟨fun X ↦ AddCommGrpCat.uliftFunctor.map (ofHom
        (@ExteriorAlgebra.algebraMapInv X.GenericRing _ (Fin X.rank → X.GenericRing) _ _
          ).toAddMonoidHom), fun _ _ f ↦ ext
        (congr(⟨$(algebraMapInv_exteriorMap (toHodgeTest.map f).2 ·.down)⟩))⟩
    let multiply : abTensor scalarCoeff scalarCoeff ⟶ scalarCoeff :=
      toTest.whiskerLeft (PadicTest.genericAlg ⋙ forget₂ ..).mulPairing
    have degreeZero : contractionPow 0 = .homClass project := rfl
    simp only [degreeZero, zero_add, range_one, sum_singleton, zero_tsub, mul_zero, pow_zero,
      Nat.choose_self, one_smul]
    change comp (x.toTotalH.cup y) (pullbackAlong wedgePairing (.homClass project)) =
      comp ((comp x.toTotalH (.homClass project)).cup (comp y (.homClass project)))
        (.homClass multiply)
    rw [cup_comp_homClass_left, cup_comp_homClass_right, comp_assoc, comp_assoc]
    simp only [← homClass_comp]
    refine congrArg (comp (x.toTotalH.cup y)) (congrArg TotalH.homClass ?_)
    exact abTensor_hom_ext fun (X : HodgeTatePair (p := p) (k := k)) v w ↦ by
      let F := @ExteriorAlgebra.algebraMapInv X.GenericRing _ (Fin X.rank → X.GenericRing) _ _
      exact congrArg ULift.up (F.map_mul v.down w.down)
  | succ l ih =>
    let contracted : H M formCoeff (a + 1) :=
      x.comp contractionCocycle.shortExact_extension.extClass rfl
    have expanded := ih contracted y
    rw [contractionPow_cup_succ_expansion, ih]
    erw [expanded]
    rw [smul_sum, sum_choose_succ_nsmul fun _ _ ↦ _]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    · rw [comp_assoc]
      exact contractionPow_cup_term x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    · have contracted_eq : comp x.toTotalH contractionCocycle.cohomClass = contracted.toTotalH :=
        comp_of _ _ rfl
      erw [← contracted_eq]
      simp only [Nat.add_assoc a 1 j, Nat.add_comm 1 j, Nat.add_sub_add_right, contractionPow,
        comp_assoc]

/-- Product formula: for Hodge classes x of degree a and y, λ_l(x × y) = ∑_{h ≤ l}
C(l,h)(−1)^{(a+h)(l−h)} λ_h(x) × λ_{l−h}(y).

Known result: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. -/
lemma hodgeTateMap_cup l : hodgeTateMap l (N := abTensor N N')
  (_root_.GRH.cup exteriorAlg.mulPairing x
  y e) = ∑ h ∈ range (l + 1), (l.choose h • (-1 : k) ^ ((a + h) * (l - h)) • cross
  (hodgeTateMap (l - h) y)) (hodgeTateMap h x) := (comp_assoc_of_eq ((cup_of ..).trans
  (congrArg _ (Comparison.pull_cup (by simp) ..).symm)) _).symm.trans (contractionPow_cup ..)

end GRH
