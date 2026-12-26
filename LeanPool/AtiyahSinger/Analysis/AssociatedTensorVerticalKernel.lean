/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorFiberRestriction
public import LeanPool.AtiyahSinger.Geometry.AssociatedTensorSectionSmoothness
public import LeanPool.AtiyahSinger.Geometry.TensorSectionKernel

/-!
# The full associated vertical kernel with a fixed base coefficient

Public module ID: M0205.

Apply the supplied sphere operator to every whole-fiber restriction, leaving
the base bundle coefficient fixed. Given finite equivariant coordinates for
its full kernel, the kernel of this family operator is linearly equivalent to
smooth sections of the base bundle tensored with the associated kernel
representation. The equivalence retains the supplied coordinates and exact
base-first tensor evaluation at every associated point.

Source: the vertical-kernel step in SG III.13.6.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule
  associatedVectorTotalTopology tensorTopology continuousSMul_orthogonalSphere

private theorem tensorSectionOperator_eq_zero_of_comp
    (U : Type*) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {M V : Type*} [AddCommGroup V] [Module ℂ V] {E F : M → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    (X : Submodule ℂ (∀ x, E x)) (Y : Submodule ℂ (∀ x, F x))
    (L : X →ₗ[ℂ] Y) (s : V →ₗ[ℂ] X) (h : L.comp s = 0) (t : U ⊗[ℂ] V) :
    tensorSectionOperator U X Y L (tensorSectionEquiv U X ((s.lTensor U) t)) = 0 := by
  have ht : (L.lTensor U) ((s.lTensor U) t) = 0 := by
    change ((L.lTensor U).comp (s.lTensor U)) t = 0
    rw [← LinearMap.lTensor_comp, h, LinearMap.lTensor_zero, LinearMap.zero_apply]
  simp only [tensorSectionOperator, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ht, map_zero]

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℂ (F' y)] [TopologicalSpace (TotalSpace Unit F')]
  (A' : SmoothComplexBundleAtlas (n := r) F')

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "q" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (q z) ⊗[ℂ] D z


/-- Apply the original operator on every entire sphere fiber, with the base coefficient fixed. -/
def associatedSphereTensorVerticalFamilyOperator (L : A.smoothSections →ₗ[ℂ] A'.smoothSections) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (q : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections →ₗ[ℂ]
      ∀ p : P, dualTensorSections (E (projection p)) A'.smoothSections := by
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (q : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  exact LinearMap.pi fun p ↦ by
    let : FiniteDimensional ℂ (E (projection p)) :=
      VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E (projection p)
    exact (tensorSectionOperator (E (projection p)) A.smoothSections A'.smoothSections L).comp
      (associatedSphereTensorFiberRestriction (a := a) S E A σ hσ p)

variable (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

local notation "V" => Fin ρ.dimension → ℂ
local notation "C" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "K" => fun b : B ↦ E b ⊗[ℂ] C b

omit [IsManifold (𝓡 n) ∞ B] in
private theorem exists_associatedSphereFiber_representative (z : Z) (p : P)
    (hp : projection p = q z) :
    ∃ y : OrthogonalSphere r, associatedBundleMk G P (OrthogonalSphere r) p y = z := by
  obtain ⟨⟨p', y'⟩, hrep⟩ := Quotient.exists_rep z
  have hp' : projection p' = q z := congrArg q hrep
  let comparison := (S.toIsPrincipalBundle.existsUnique_smul p p' (hp.trans hp'.symm)).exists
  let g := comparison.choose
  have hg := comparison.choose_spec
  exact ⟨g • y', (associatedBundleMk_smul p g y').symm.trans
    ((congrArg (fun p' ↦ associatedBundleMk G P (OrthogonalSphere r) p' y') hg).trans hrep)⟩

/-- The full vertical kernel is linearly equivalent to the smooth tensor coefficient sections. -/
theorem exists_associatedSphereTensorVerticalKernelEquiv
    (L : A.smoothSections →ₗ[ℂ] A'.smoothSections) (e : V ≃ₗ[ℂ] L.ker)
    (he : ∀ (g : G) (y : OrthogonalSphere r) (v : V),
      (e (ρ.representation g v)).val.val (g • y) =
        σ.linearMap g y ((e v).val.val y)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (q : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∃ ev : Hom ((q : Z → B) *ᵖ C) D,
      (∀ (p : P) (y : OrthogonalSphere r) (v : V),
        ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
            (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
          associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((e v).val.val y)) ∧
      ∃ Φ : (tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
          (associatedOrthogonalRepresentationAtlas S ρ)).smoothSections ≃ₗ[ℂ]
          (associatedSphereTensorVerticalFamilyOperator (a := a) S E A σ hσ A' L).ker,
        ∀ u z, (Φ u).val.val z =
          TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (q z)) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (q : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (b : B) : FiniteDimensional ℂ (E b) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E b
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let R := associatedSphereTensorFiberRestriction (a := a) S E A σ hσ
  let TOp := associatedSphereTensorVerticalFamilyOperator (a := a) S E A σ hσ A' L
  let Op (p : P) := tensorSectionOperator (E (projection p)) A.smoothSections A'.smoothSections L
  have hOp (w : AT.smoothSections) (p : P) : TOp w p = Op p (R p w) := rfl
  let s : V →ₗ[ℂ] A.smoothSections := L.ker.subtype.comp e.toLinearMap
  have hs : Function.Injective s := Subtype.val_injective.comp e.injective
  have hzero : L.comp s = 0 := LinearMap.ext fun v ↦ (e v).property
  have hTensorZero (p : P) (t : E (projection p) ⊗[ℂ] V) :
      Op p (tensorSectionEquiv (E (projection p)) A.smoothSections
        ((s.lTensor (E (projection p))) t)) = 0 :=
    tensorSectionOperator_eq_zero_of_comp (E (projection p)) A.smoothSections
      A'.smoothSections L s hzero t
  let evaluation := exists_associatedSectionEvaluation S.toIsPrincipalBundle A σ ρ s
    (fun g y v ↦ he g y v)
  let ev := evaluation.choose
  have hev := evaluation.choose_spec.1
  let f (u : ∀ b, K b) (z : Z) : T z :=
    TensorProduct.map LinearMap.id (ev.linearMap z) (u (q z))
  let ec (p : P) : E (projection p) ⊗[ℂ] V ≃ₗ[ℂ] K (projection p) :=
    TensorProduct.congr (LinearEquiv.refl ℂ (E (projection p)))
      (LinearEquiv.ofBijective
        (associatedVectorFiberMk_isLinear S.toIsPrincipalBundle ρ.representation p rfl).mk'
        (associatedVectorFiberMk_bijective S.toIsPrincipalBundle ρ.representation p rfl))
  -- Tensor evaluation uses precisely the supplied finite kernel coordinates in each whole fiber.
  have hvalue (p : P) (t : E (projection p) ⊗[ℂ] V) (y : OrthogonalSphere r) :
      TensorProduct.map LinearMap.id
          (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)) (ec p t) =
        associatedSphereTensorFiberEquiv S E σ p y
          ((tensorSectionEquiv (E (projection p)) A.smoothSections
            ((s.lTensor (E (projection p))) t)).val y) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      change u ⊗ₜ[ℂ] ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        u ⊗ₜ[ℂ] associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((s v).val y)
      rw [hev]
    | add t t' ht ht' =>
      simp only [map_add, Submodule.coe_add, Pi.add_apply]
      refine ((TensorProduct.map LinearMap.id
        (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y))).map_add
          (ec p t) (ec p t')).trans (congrArg₂ (· + ·) ht ht')
  have hinjFiber (p : P) : Function.Injective (fun v : K (projection p) ↦
      fun y : OrthogonalSphere r ↦ TensorProduct.map LinearMap.id
        (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)) v) := by
    intro u v huv
    obtain ⟨t, rfl⟩ := (ec p).surjective u
    obtain ⟨t', rfl⟩ := (ec p).surjective v
    apply congrArg (ec p)
    apply Module.Flat.lTensor_preserves_injective_linearMap s hs
    apply (tensorSectionEquiv (E (projection p)) A.smoothSections).injective
    apply Subtype.ext
    funext y
    apply (associatedSphereTensorFiberEquiv S E σ p y).injective
    rw [← hvalue, ← hvalue]
    exact congrFun huv y
  have hinj : Function.Injective f := by
    intro u v huv
    funext b
    let p := (S.trivialization b).toPartialEquiv.symm (b, 1)
    have hp : projection p = b := (S.trivialization b).proj_symm_apply' (S.mem_baseSet b)
    have hAt (b' : B) (hp' : projection p = b') : u b' = v b' := by
      subst b'
      apply hinjFiber p
      funext y
      exact congrFun huv (associatedBundleMk G P (OrthogonalSphere r) p y)
    exact hAt b hp
  let F : AC.smoothSections →ₗ[ℂ] AT.smoothSections :=
    { toFun u := ⟨f u.val, (isSmoothSection_associatedTensorEvaluation_iff
        S E A σ hσ ρ s hs ev hev u.val).mpr u.property⟩
      map_add' u v := by
        apply Subtype.ext
        funext z
        exact map_add _ _ _
      map_smul' c u := by
        apply Subtype.ext
        funext z
        change TensorProduct.map LinearMap.id (ev.linearMap z) (c • u.val (q z)) =
          c • TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (q z))
        exact map_smul _ _ _ }
  have hmem (u : AC.smoothSections) : TOp (F u) = 0 := by
    funext p
    let t := (ec p).symm (u.val (projection p))
    have ht := (ec p).apply_symm_apply (u.val (projection p))
    have hR : R p (F u) = tensorSectionEquiv (E (projection p)) A.smoothSections
        ((s.lTensor (E (projection p))) t) := by
      apply Subtype.ext
      funext y
      apply (associatedSphereTensorFiberEquiv S E σ p y).injective
      rw [associatedSphereTensorFiberRestriction_apply]
      change TensorProduct.map LinearMap.id
        (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y))
          (u.val (projection p)) = _
      let evaluateFiber : K (projection p) →ₗ[ℂ]
          T (associatedBundleMk G P (OrthogonalSphere r) p y) :=
        TensorProduct.map LinearMap.id
          (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y))
      exact (congrArg evaluateFiber ht).symm.trans (hvalue p t y)
    exact (hOp (F u) p).trans ((congrArg (Op p) hR).trans (hTensorZero p t))
  have hlocal (w : AT.smoothSections) (hw : TOp w = 0) (p : P) :
      ∃ c : K (projection p), ∀ y : OrthogonalSphere r,
        TensorProduct.map LinearMap.id
            (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)) c =
          w.val (associatedBundleMk G P (OrthogonalSphere r) p y) := by
    let kernelCoordinates := exists_tensorSectionKernelEquiv
      (E (projection p)) A.smoothSections A'.smoothSections L
    let ek := kernelCoordinates.choose
    have hek := kernelCoordinates.choose_spec
    let wK : (Op p).ker := ⟨R p w, (hOp w p).symm.trans (congrFun hw p)⟩
    let tk := ek.symm wK
    let et := TensorProduct.congr (LinearEquiv.refl ℂ (E (projection p))) e
    let t := et.symm tk
    have ht : (s.lTensor (E (projection p))) t =
        (L.ker.subtype.lTensor (E (projection p))) tk := by
      dsimp only [s]
      rw [LinearMap.lTensor_comp_apply]
      change (L.ker.subtype.lTensor (E (projection p))) (et (et.symm tk)) = _
      rw [et.apply_symm_apply]
    have hvalues : (tensorSectionEquiv (E (projection p)) A.smoothSections
        ((L.ker.subtype.lTensor (E (projection p))) tk)).val = (R p w).val :=
      (hek tk).symm.trans (congrArg (fun v ↦ v.val.val) (ek.apply_symm_apply wK))
    refine ⟨ec p t, ?_⟩
    intro y
    rw [hvalue, ht, hvalues]
    exact associatedSphereTensorFiberRestriction_apply (a := a) S E A σ hσ p w y
  have hglobal (w : AT.smoothSections) (hw : TOp w = 0) :
      ∃ u : AC.smoothSections, F u = w := by
    let p (b : B) := (S.trivialization b).toPartialEquiv.symm (b, 1)
    have hp (b : B) : projection (p b) = b :=
      (S.trivialization b).proj_symm_apply' (S.mem_baseSet b)
    let c (b : B) := (hlocal w hw (p b)).choose
    have hc (b : B) := (hlocal w hw (p b)).choose_spec
    let transport : ∀ {b b' : B}, b = b' → K b ≃ₗ[ℂ] K b' := fun {b b'} h ↦ by
      subst b'
      exact LinearEquiv.refl ℂ (K b)
    let u (b : B) : K b := transport (hp b) (c b)
    have heq (z : Z) : f u z = w.val z := by
      let representative := exists_associatedSphereFiber_representative S z (p (q z)) (hp (q z))
      let y := representative.choose
      have hz := representative.choose_spec
      have hformula (z' : Z)
          (hz' : associatedBundleMk G P (OrthogonalSphere r) (p (q z)) y = z')
          (hpz : projection (p (q z)) = q z') :
          TensorProduct.map LinearMap.id (ev.linearMap z') (transport hpz (c (q z))) =
            w.val z' := by
        subst z'
        exact hc (q z) y
      exact hformula z hz (hp (q z))
    have hfu : f u = w.val := funext heq
    have hsmooth : AT.IsSmoothSection (f u) :=
      (congrArg AT.IsSmoothSection hfu).mpr w.property
    have hu : AC.IsSmoothSection u :=
      (isSmoothSection_associatedTensorEvaluation_iff S E A σ hσ ρ s hs ev hev u).mp hsmooth
    let coefficientSection : AC.smoothSections := ⟨u, hu⟩
    exact ⟨coefficientSection, Subtype.ext hfu⟩
  let Φ : AC.smoothSections →ₗ[ℂ] TOp.ker :=
    { toFun u := ⟨F u, hmem u⟩
      map_add' u v := Subtype.ext (F.map_add u v)
      map_smul' c u := Subtype.ext (F.map_smul c u) }
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro u v huv
      apply Subtype.ext
      apply hinj
      exact congrArg (fun w : TOp.ker ↦ w.val.val) huv
    · intro w
      let preimage := hglobal w.val w.property
      exact ⟨preimage.choose, Subtype.ext preimage.choose_spec⟩
  exact ⟨ev, hev, LinearEquiv.ofBijective Φ hΦ, fun _ _ ↦ rfl⟩

end AtiyahSinger
