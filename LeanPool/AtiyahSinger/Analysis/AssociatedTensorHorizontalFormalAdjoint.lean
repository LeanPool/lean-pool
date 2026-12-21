/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorBaseExtensionValue
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorSupportedHorizontalLift
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricL2
public import LeanPool.AtiyahSinger.Analysis.TensorSectionFormalAdjoint
public import LeanPool.AtiyahSinger.Geometry.AssociatedProductMeasureLocalIntegral
public import LeanPool.AtiyahSinger.Geometry.AtlasHermitianMetric
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Complete horizontal adjunction in the associated tensor bundle

Public module ID: M0166.

Given native PDOs in integral adjunction with a common output support,
their supplied normalized base-family lifts satisfy integral adjunction
in the associated tensor bundle. A common base plateau reduces the tensor
pairings to the native identity. The associated product measure and local
Fubini formula integrate over the base and then the sphere. The conclusion
uses whole-sphere families and complete operators on smooth sections.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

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

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

private theorem associatedSphereTensorCutoffBaseFamily_at_normalized
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B) (β : B → ℝ)
    (p : P) (y : OrthogonalSphere r)
    (hpb : projection p ∈ (S.trivialization b).baseSet)
    (hg : (S.trivialization b p).2 = 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    ∀ w : AT.smoothSections,
      associatedSphereTensorCutoffBaseFamily (a := a) S E A σ hσ b β y w (projection p) =
        (β (projection p) : ℂ) •
          ((TensorProduct.comm ℂ (F y) (E (projection p))).trans
            (associatedSphereTensorFiberEquiv S E σ p y)).symm
            (w.val (associatedBundleMk G P (OrthogonalSphere r) p y)) := by
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AT w
  have hnormalized (p : P) (hp : projection p ∈ (S.trivialization b).baseSet)
      (hg : (S.trivialization b p).2 = 1) :
      (S.trivialization b).toOpenPartialHomeomorph.symm (projection p, 1) = p := by
    have hsource := (S.trivialization b).mem_source.mpr hp
    have hpair : (projection p, 1) = S.trivialization b p :=
      Prod.ext ((S.trivialization b).proj_toFun p hsource).symm hg.symm
    rw [hpair]
    exact (S.trivialization b).toOpenPartialHomeomorph.left_inv hsource
  let transport : ∀ {x z : B}, x = z → E x ≃ₗ[ℂ] E z := fun {x z} h ↦ by
    subst z
    exact LinearEquiv.refl ℂ (E x)
  have hvalue (p' : P) (heq : projection p' = projection p) (hpp : p' = p) :
      TensorProduct.map (transport heq).toLinearMap LinearMap.id
        ((associatedSphereTensorFiberEquiv S E σ p' y).symm
          (w.val (associatedBundleMk G P (OrthogonalSphere r) p' y))) =
        (associatedSphereTensorFiberEquiv S E σ p y).symm
          (w.val (associatedBundleMk G P (OrthogonalSphere r) p y)) := by
    subst p'
    simp only [transport, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
  simp only [associatedSphereTensorCutoffBaseFamily, LinearMap.pi_apply, dite_eq_left hpb,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
    Submodule.subtype_apply]
  apply congrArg (fun t ↦ (β (projection p) : ℂ) •
    TensorProduct.comm ℂ (E (projection p)) (F y) t)
  exact hvalue _ _ (hnormalized p hpb hg)

variable {a' : ℕ} [T2Space B]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z

variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

variable [IsFiniteMeasure μ]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

-- Integrate the same supported horizontal lifts while retaining the original adjunction.
@[instance_reducible] private def tensorCoreOfCores {A B : Type*}
    [AddCommGroup A] [moduleA : Module ℂ A] [AddCommGroup B] [moduleB : Module ℂ B]
    (a : InnerProductSpace.Core ℂ A) (b : InnerProductSpace.Core ℂ B) :
    InnerProductSpace.Core ℂ (A ⊗[ℂ] B) := by
  let : NormedAddCommGroup A := a.toNormedAddCommGroup
  let : Module ℂ A := moduleA
  let : InnerProductSpace ℂ A := InnerProductSpace.ofCore a.toCore
  let : NormedAddCommGroup B := b.toNormedAddCommGroup
  let : Module ℂ B := moduleB
  let : InnerProductSpace ℂ B := InnerProductSpace.ofCore b.toCore
  let : NormedAddCommGroup (A ⊗[ℂ] B) := TensorProduct.instNormedAddCommGroup
  let : InnerProductSpace ℂ (A ⊗[ℂ] B) := TensorProduct.instInnerProductSpace
  exact InnerProductSpace.toCore (𝕜 := ℂ) (E := A ⊗[ℂ] B)

open Classical in
private theorem principal_chart_integrand_eq
    {B P K : Type*} [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace K] [One K]
    {projection : P → B} (t : Trivialization K projection) (F : P → ℂ) (f : B → ℂ)
    (hon : ∀ p, projection p ∈ t.baseSet → (t p).2 = 1 → F p = f (projection p))
    (hoff : ∀ x ∉ t.baseSet, f x = 0) (x : B) :
    (if x ∈ t.baseSet then F (t.toOpenPartialHomeomorph.symm (x, 1)) else 0) = f x := by
  classical
  by_cases hx : x ∈ t.baseSet
  · let p := t.toOpenPartialHomeomorph.symm (x, 1)
    have hpx : projection p = x := t.proj_symm_apply' hx
    have hg : (t p).2 = 1 := congrArg Prod.snd (t.apply_symm_apply' hx)
    exact (ite_eq_left hx).trans ((hon p (hpx.symm ▸ hx) hg).trans (congrArg f hpx))
  · exact (ite_eq_right hx).trans (hoff x hx).symm

private theorem paired_inner_of_unit_cutoff_left {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (d : InnerProductSpace.Core ℂ A) (c : InnerProductSpace.Core ℂ B) (e : A ≃ₗ[ℂ] B)
    (he : ∀ u v, c.inner (e u) (e v) = d.inner u v)
    (w : A) (v : B) (u : A) (cutoff : ℂ) (active : Prop)
    (hu : u = cutoff • e.symm v) (hone : active → cutoff = 1) (hzero : ¬active → w = 0) :
    c.inner (e w) v = d.inner w u := by
  classical
  by_cases h : active
  · rw [hu, hone h, one_smul]
    exact (congrArg (c.inner (e w)) (e.apply_symm_apply v).symm).trans (he w (e.symm v))
  · rw [hzero h, map_zero]
    let := c
    have hleft : c.inner 0 v = 0 := InnerProductSpace.Core.inner_zero_left v
    let := d
    exact hleft.trans (InnerProductSpace.Core.inner_zero_left u).symm

private theorem paired_inner_of_unit_cutoff_right {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (d : InnerProductSpace.Core ℂ A) (c : InnerProductSpace.Core ℂ B) (e : A ≃ₗ[ℂ] B)
    (he : ∀ u v, c.inner (e u) (e v) = d.inner u v)
    (v : B) (w u : A) (cutoff : ℂ) (active : Prop)
    (hu : u = cutoff • e.symm v) (hone : active → cutoff = 1) (hzero : ¬active → w = 0) :
    c.inner v (e w) = d.inner u w := by
  have h := paired_inner_of_unit_cutoff_left d c e he w v u cutoff active hu hone hzero
  exact (c.conj_inner_symm _ _).symm.trans
    ((congrArg star h).trans (d.conj_inner_symm _ _))

private theorem tensorCore_inner_eq_of_tmul {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (c : InnerProductSpace.Core ℂ C) (d : InnerProductSpace.Core ℂ (A ⊗[ℂ] B))
    (e : A ⊗[ℂ] B ≃ₗ[ℂ] C)
    (h : ∀ u v u' v', c.inner (e (u ⊗ₜ[ℂ] v)) (e (u' ⊗ₜ[ℂ] v')) =
      d.inner (u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] v')) :
    ∀ u v, c.inner (e u) (e v) = d.inner u v := by
  have hr (u v w : A ⊗[ℂ] B) : d.inner u (v + w) = d.inner u v + d.inner u w := by
    let := d
    exact InnerProductSpace.Core.inner_add_right u v w
  have hc (u v w : C) : c.inner u (v + w) = c.inner u v + c.inner u w := by
    let := c
    exact InnerProductSpace.Core.inner_add_right u v w
  intro u v
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | tmul a' b' => exact h a b a' b'
    | add v w hv hw => simp only [map_add, hr, hc, hv, hw]
  | add u v hu hv => simp only [map_add, c.add_left, d.add_left, hu, hv]

omit [SecondCountableTopology (AssociatedBundle G P (OrthogonalSphere r))] in
/-- The same supported horizontal lifts preserve the complete original native adjunction. -/
theorem associatedSphereTensorSupportedHorizontalLift_integral_adjoint {m : ℝ}
    (Q : PseudodifferentialOperator (n := n) (r := a) (q := a') E E' μ m)
    (J : PseudodifferentialOperator (n := n) (r := a') (q := a) E' E μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (hAdj : ∀ (u : smoothSections (n := n) (r := a) E)
      (v : smoothSections (n := n) (r := a') E'),
      (∫ x, h'.pairing x ((Q.toLinearMap u).val x) (v.val x) ∂μ) =
        ∫ x, h.pairing x (u.val x) ((J.toLinearMap v).val x) ∂μ)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (k : ∀ y, InnerProductSpace.Core ℂ (F y))
    (b : B) (K : Set B) (hKb : K ⊆ (S.trivialization b).baseSet)
    (β : B → ℝ) (hβ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ β)
    (hβsupport : tsupport β ⊆ (S.trivialization b).baseSet)
    (hβone : ∀ x ∈ K, β x = 1)
    (hQ : ∀ (u : smoothSections (n := n) (r := a) E) (x : B),
      x ∉ K → (Q.toLinearMap u).val x = 0)
    (hJ : ∀ (u : smoothSections (n := n) (r := a') E') (x : B),
      x ∉ K → (J.toLinearMap u).val x = 0) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI (y : OrthogonalSphere r) : FiniteDimensional ℂ (F y) :=
      .of_injective (A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec).toLinearMap
        (A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec).injective
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let R :=
      associatedSphereTensorCutoffBaseRestriction (a := a) S E A σ hσ b β hβ hβsupport
    let R' :=
      associatedSphereTensorCutoffBaseRestriction (a := a') S E' A σ hσ b β hβ hβsupport
    let V := fun y ↦
      tensorSectionOperator (F y) (smoothSections E) (smoothSections E') Q.toLinearMap
    let V' := fun y ↦
      tensorSectionOperator (F y) (smoothSections E') (smoothSections E) J.toLinearMap
    ∀ (H : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
      (H' : AT'.smoothSections →ₗ[ℂ] AT.smoothSections),
      (∀ w z, (H w).val z = associatedSphereTensorBaseExtension S E' σ b
        (fun y x ↦ (V y (R y w)).val x) z) →
      (∀ w z, (H' w).val z = associatedSphereTensorBaseExtension S E σ b
        (fun y x ↦ (V' y (R' y w)).val x) z) →
      ∀ (l : ContinuousHermitianMetric T) (l' : ContinuousHermitianMetric T'),
        AT.IsSmoothHermitianMetric l → AT'.IsSmoothHermitianMetric l' →
        (∀ (p : P) (y : OrthogonalSphere r) (u v : E (projection p)) (s t : F y),
          (l.toCore (associatedBundleMk G P (OrthogonalSphere r) p y)).inner
              (associatedSphereTensorFiberEquiv S E σ p y (u ⊗ₜ[ℂ] s))
              (associatedSphereTensorFiberEquiv S E σ p y (v ⊗ₜ[ℂ] t)) =
            h.pairing (projection p) u v * (k y).inner s t) →
        (∀ (p : P) (y : OrthogonalSphere r) (u v : E' (projection p)) (s t : F y),
          (l'.toCore (associatedBundleMk G P (OrthogonalSphere r) p y)).inner
              (associatedSphereTensorFiberEquiv S E' σ p y (u ⊗ₜ[ℂ] s))
              (associatedSphereTensorFiberEquiv S E' σ p y (v ⊗ₜ[ℂ] t)) =
            h'.pairing (projection p) u v * (k y).inner s t) →
        ∀ (s : AT.smoothSections) (t : AT'.smoothSections),
          (∫ z, (l'.toCore z).inner ((H s).val z) (t.val z)
            ∂associatedProductMeasure S.toIsPrincipalBundle μ ν hν) =
          ∫ z, (l.toCore z).inner (s.val z) ((H' t).val z)
            ∂associatedProductMeasure S.toIsPrincipalBundle μ ν hν := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let (y : OrthogonalSphere r) : FiniteDimensional ℂ (F y) :=
    .of_injective (A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec).toLinearMap
      (A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec).injective
  intro AT AT' R R' V V' H H' hH hH' l l' hl hl' hpair hpair' s t
  let e (p : P) (y : OrthogonalSphere r) :=
    (TensorProduct.comm ℂ (F y) (E (projection p))).trans
      (associatedSphereTensorFiberEquiv S E σ p y)
  let e' (p : P) (y : OrthogonalSphere r) :=
    (TensorProduct.comm ℂ (F y) (E' (projection p))).trans
      (associatedSphereTensorFiberEquiv S E' σ p y)
  have hreturn (p : P) (y : OrthogonalSphere r)
      (hpb : projection p ∈ (S.trivialization b).baseSet) (hg : (S.trivialization b p).2 = 1) :
      (H s).val (associatedBundleMk G P (OrthogonalSphere r) p y) =
        e' p y ((V y (R y s)).val (projection p)) :=
    (hH s _).trans (associatedSphereTensorBaseExtension_apply_mk S E' σ b p y hpb hg
      (fun y x ↦ (V y (R y s)).val x))
  have hreturn' (p : P) (y : OrthogonalSphere r)
      (hpb : projection p ∈ (S.trivialization b).baseSet) (hg : (S.trivialization b p).2 = 1) :
      (H' t).val (associatedBundleMk G P (OrthogonalSphere r) p y) =
        e p y ((V' y (R' y t)).val (projection p)) :=
    (hH' t _).trans (associatedSphereTensorBaseExtension_apply_mk S E σ b p y hpb hg
      (fun y x ↦ (V' y (R' y t)).val x))
  let c (y : OrthogonalSphere r) (x : B) := tensorCoreOfCores (k y) (h.toCore x)
  let c' (y : OrthogonalSphere r) (x : B) := tensorCoreOfCores (k y) (h'.toCore x)
  have hpure (y : OrthogonalSphere r) (x : B) (u v : F y) (a b : E x) :
      (c y x).inner (u ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] b) = (k y).inner u v * h.pairing x a b := rfl
  have hpure' (y : OrthogonalSphere r) (x : B) (u v : F y) (a b : E' x) :
      (c' y x).inner (u ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] b) = (k y).inner u v * h'.pairing x a b := rfl
  -- The same associated tensor metric agrees with each core on all actual tensors.
  have hp (p : P) (y : OrthogonalSphere r) := tensorCore_inner_eq_of_tmul
    (l.toCore (associatedBundleMk G P (OrthogonalSphere r) p y))
    (c y (projection p)) (e p y) (fun u v u' v' ↦ by
      change (l.toCore _).inner
        (associatedSphereTensorFiberEquiv S E σ p y (v ⊗ₜ[ℂ] u))
        (associatedSphereTensorFiberEquiv S E σ p y (v' ⊗ₜ[ℂ] u')) = _
      rw [hpair, hpure, mul_comm])
  have hp' (p : P) (y : OrthogonalSphere r) := tensorCore_inner_eq_of_tmul
    (l'.toCore (associatedBundleMk G P (OrthogonalSphere r) p y))
    (c' y (projection p)) (e' p y) (fun u v u' v' ↦ by
      change (l'.toCore _).inner
        (associatedSphereTensorFiberEquiv S E' σ p y (v ⊗ₜ[ℂ] u))
        (associatedSphereTensorFiberEquiv S E' σ p y (v' ⊗ₜ[ℂ] u')) = _
      rw [hpair', hpure', mul_comm])
  have hres (p : P) (y : OrthogonalSphere r)
      (hpb : projection p ∈ (S.trivialization b).baseSet)
      (hg : (S.trivialization b p).2 = 1) (w : AT.smoothSections) :
      (R y w).val (projection p) =
        (β (projection p) : ℂ) • (e p y).symm
          (w.val (associatedBundleMk G P (OrthogonalSphere r) p y)) :=
    associatedSphereTensorCutoffBaseFamily_at_normalized S E A σ hσ b β p y hpb hg w
  have hres' (p : P) (y : OrthogonalSphere r)
      (hpb : projection p ∈ (S.trivialization b).baseSet)
      (hg : (S.trivialization b p).2 = 1) (w : AT'.smoothSections) :
      (R' y w).val (projection p) =
        (β (projection p) : ℂ) • (e' p y).symm
          (w.val (associatedBundleMk G P (OrthogonalSphere r) p y)) :=
    associatedSphereTensorCutoffBaseFamily_at_normalized S E' A σ hσ b β p y hpb hg w
  have hzero (y : OrthogonalSphere r) (x : B) (hx : x ∉ K)
      (w : dualTensorSections (F y) (smoothSections E)) : (V y w).val x = 0 :=
    tensorSectionOperator_eq_zero_of_eval_eq_zero (smoothSections E) (smoothSections E')
      Q.toLinearMap x (fun v ↦ hQ v x hx) w
  have hzero' (y : OrthogonalSphere r) (x : B) (hx : x ∉ K)
      (w : dualTensorSections (F y) (smoothSections E')) : (V' y w).val x = 0 :=
    tensorSectionOperator_eq_zero_of_eval_eq_zero (smoothSections E') (smoothSections E)
      J.toLinearMap x (fun v ↦ hJ v x hx) w
  let f : C(Z, ℂ) := ⟨fun z ↦ (l'.toCore z).inner ((H s).val z) (t.val z),
    (AT'.contMDiff_pairing l' hl' (H s) t).continuous⟩
  let f' : C(Z, ℂ) := ⟨fun z ↦ (l.toCore z).inner (s.val z) ((H' t).val z),
    (AT.contMDiff_pairing l hl s (H' t)).continuous⟩
  have hbase : (associatedSphereTrivialization S b).baseSet = (S.trivialization b).baseSet :=
    (exists_associatedBundleTrivialization S.toIsPrincipalBundle
      (S.trivialization b) (S.equivariant b)).choose_spec.1
  have hfs (z : Z) (hz : πS z ∉ (S.trivialization b).baseSet) : f z = 0 := by
    have hzs : z ∉ (associatedSphereTrivialization S b).source := by
      simpa only [Bundle.Trivialization.mem_source, hbase] using hz
    change (l'.toCore z).inner ((H s).val z) (t.val z) = 0
    rw [hH]
    simp only [associatedSphereTensorBaseExtension, LinearMap.pi_apply, dite_eq_right hzs,
      LinearMap.zero_apply]
    let := l'.toCore z
    exact InnerProductSpace.Core.inner_zero_left _
  have hfs' (z : Z) (hz : πS z ∉ (S.trivialization b).baseSet) : f' z = 0 := by
    have hzs : z ∉ (associatedSphereTrivialization S b).source := by
      simpa only [Bundle.Trivialization.mem_source, hbase] using hz
    change (l.toCore z).inner (s.val z) ((H' t).val z) = 0
    rw [hH']
    simp only [associatedSphereTensorBaseExtension, LinearMap.pi_apply, dite_eq_right hzs,
      LinearMap.zero_apply]
    let := l.toCore z
    exact InnerProductSpace.Core.inner_zero_right _
  have hPairing (y : OrthogonalSphere r) :=
    tensorSectionOperator_integral_adjoint (F y) (smoothSections E) (smoothSections E')
      Q.toLinearMap J.toLinearMap μ (k y) h.toCore h'.toCore (c y) (c' y)
      (hpure y) (hpure' y) (h.integrable_pairing μ) (h'.integrable_pairing μ)
      hAdj (R y s) (R' y t)
  change (∫ z, f z ∂associatedProductMeasure S.toIsPrincipalBundle μ ν hν) =
    ∫ z, f' z ∂associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  -- The actual associated measure now integrates first on the original base in this chart.
  rw [integral_associatedProductMeasure_principal_chart S.toIsPrincipalBundle μ ν hν
    (S.trivialization b) f hfs,
    integral_associatedProductMeasure_principal_chart S.toIsPrincipalBundle μ ν hν
      (S.trivialization b) f' hfs']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hβeq (x : B) (hx : x ∈ K) : (β x : ℂ) = 1 := by
    simpa only [Complex.ofReal_one] using congrArg Complex.ofReal (hβone x hx)
  let chart := S.trivialization b
  let left (x : B) : ℂ := (c' y x).inner ((V y (R y s)).val x) ((R' y t).val x)
  let right (x : B) : ℂ := (c y x).inner ((R y s).val x) ((V' y (R' y t)).val x)
  let point (p : P) : Z := associatedBundleMk G P (OrthogonalSphere r) p y
  have hleftOn (p : P) (hpbase : projection p ∈ chart.baseSet) (hg : (chart p).2 = 1) :
      f (point p) = left (projection p) := by
    change (l'.toCore _).inner ((H s).val _) (t.val _) = _
    rw [hreturn p y hpbase hg]
    exact paired_inner_of_unit_cutoff_left _ _ (e' p y) (hp' p y) _ _ _ _
      (projection p ∈ K) (hres' p y hpbase hg t) (hβeq _)
      (fun hx ↦ hzero y _ hx (R y s))
  have hrightOn (p : P) (hpbase : projection p ∈ chart.baseSet) (hg : (chart p).2 = 1) :
      f' (point p) = right (projection p) := by
    change (l.toCore _).inner (s.val _) ((H' t).val _) = _
    rw [hreturn' p y hpbase hg]
    exact paired_inner_of_unit_cutoff_right _ _ (e p y) (hp p y) _ _ _ _
      (projection p ∈ K) (hres p y hpbase hg s) (hβeq _)
      (fun hx ↦ hzero' y _ hx (R' y t))
  have hleftOff (x : B) (hx : x ∉ chart.baseSet) : left x = 0 := by
    change (c' y x).inner ((V y (R y s)).val x) ((R' y t).val x) = 0
    rw [hzero y x (fun hk ↦ hx (hKb hk))]
    let := c' y x
    exact InnerProductSpace.Core.inner_zero_left _
  have hrightOff (x : B) (hx : x ∉ chart.baseSet) : right x = 0 := by
    let := c y x
    have hV := hzero' y x (fun hk ↦ hx (hKb hk)) (R' y t)
    exact (congrArg ((c y x).inner ((R y s).val x)) hV).trans
      (InnerProductSpace.Core.inner_zero_right _)
  have hleft := principal_chart_integrand_eq chart (f ∘ point) left hleftOn hleftOff
  have hright := principal_chart_integrand_eq chart (f' ∘ point) right hrightOn hrightOff
  exact (integral_congr_ae (Filter.Eventually.of_forall hleft)).trans
    ((hPairing y).trans (integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ (hright x).symm))))

end AtiyahSinger
