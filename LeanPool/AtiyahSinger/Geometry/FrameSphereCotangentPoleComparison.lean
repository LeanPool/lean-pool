/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCotangentSplitting
public import LeanPool.AtiyahSinger.Geometry.FrameSphereTangentParametrization
public import LeanPool.AtiyahSinger.Geometry.FrameSphereVerticalDerivative
public import LeanPool.AtiyahSinger.Geometry.FrameSphereVerticalMetric
public import LeanPool.AtiyahSinger.Geometry.SphereCotangentPoleCoordinates
public import LeanPool.AtiyahSinger.Geometry.TangentMusicalDiffeomorph

/-!
# The actual frame-sphere cotangent pole and normalized tangent coordinates

Public module ID: M1243.

For the supplied compatible metric and horizontal lift, the actual associated
inverse-dual cotangent pole equals the musical image of the original tangent
parametrization. The real coordinate is multiplied by two, while the vertical
coordinate is one half times the actual positive inverse-Riesz comparison.
Both corrections use the same original frame and depend on its actual point.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Topology
open scoped ContDiff

variable {n : ℕ} (r : ℕ)
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V (𝓡 n)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin r)) V]

attribute [local instance] orthogonalFrameTopology continuousSMul_orthogonalSphere
  verticalTangentTopology

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)

private theorem metric_horizontal_add_vertical
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : Y →L[ℝ] Y →L[ℝ] ℝ) (g : X →L[ℝ] X →L[ℝ] ℝ)
    (lift : X →L[ℝ] Y) (projection : Y →L[ℝ] X)
    (hcompat : ∀ v, h (lift v) = (g v).comp projection)
    (hsymm : ∀ v w, h v w = h w v)
    (hright : ∀ v, projection (lift v) = v)
    (ξ : X) (w : Y) (hkernel : projection w = 0) :
    (h (lift ξ + w)).comp lift = g ξ := by
  ext v
  have hhorizontal : h (lift ξ) (lift v) = g ξ v :=
    (DFunLike.congr_fun (hcompat ξ) (lift v)).trans (congrArg (g ξ) (hright v))
  have hvertical : h w (lift v) = 0 :=
    (hsymm w (lift v)).trans ((DFunLike.congr_fun (hcompat v) w).trans
      ((congrArg (g v) hkernel).trans ((g v).map_zero)))
  exact (DFunLike.congr_fun (h.map_add (lift ξ) w) (lift v)).trans
    ((congrArg₂ (· + ·) hhorizontal hvertical).trans (add_zero _))

private theorem metric_vertical_riesz
    {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (h : Y →L[ℝ] Y →L[ℝ] ℝ) (g : X →L[ℝ] X →L[ℝ] ℝ)
    (lift : X →L[ℝ] Y) (projection : Y →L[ℝ] X)
    (hcompat : ∀ v, h (lift v) = (g v).comp projection)
    (L : W ≃L[ℝ] projection.toLinearMap.ker) (C : W ≃L[ℝ] W)
    (hC : ∀ v w, h (L (C v)).val (L w).val = inner ℝ v w)
    (ξ : X) (w : W) (c : ℝ) (v : projection.toLinearMap.ker) :
    h (lift ξ + (L (c • C w)).val) v.val = inner ℝ (c • w) (L.symm v) := by
  obtain ⟨z, rfl⟩ := L.surjective v
  have hkernel : projection (L z).val = 0 := (L z).property
  have hh : h (lift ξ) (L z).val = 0 :=
    (DFunLike.congr_fun (hcompat ξ) (L z).val).trans
      ((congrArg (g ξ) hkernel).trans ((g ξ).map_zero))
  rw [map_add, add_apply, hh, zero_add, L.symm_apply_apply, L.map_smul]
  change h (c • (L (C w)).val) (L z).val = inner ℝ (c • w) z
  rw [map_smul, smul_apply, hC, real_inner_smul_left]
  rfl

private theorem frameSphereStereographic_symm_affine_eq
    (p : P) (u : R) (v : V p.1) :
    let := continuousSMul_orthogonalFrame r V (𝓡 n)
    let a := frameSphereStereographic (EB := E) r V
    let b := orthogonalSphereNormalizedChart r false
    let i : OrthogonalSphere r → Z := associatedBundleMk G P (OrthogonalSphere r) p
    (fun t : ℝ ↦ a.symm ⟨p.1, (2 : ℝ) • p.2 u + t • v⟩) =
      i ∘ b.symm ∘ (fun t : ℝ ↦ u + t • ((1 / 2 : ℝ) • p.2.symm v)) := by
  intro _ a b i
  funext t
  let z := u + t • ((1 / 2 : ℝ) • p.2.symm v)
  have hc := frameSphereStereographic_symm_two_smul (EB := E) r V p z
  have hvec : (2 : ℝ) • p.2 z = (2 : ℝ) • p.2 u + t • v := by
    change (2 : ℝ) • p.2 (u + t • ((1 / 2 : ℝ) • p.2.symm v)) = _
    rw [map_add, map_smul, map_smul, p.2.apply_symm_apply, smul_add, smul_smul, smul_smul]
    congr 1
    have hscalar : (2 : ℝ) * t * (1 / 2) = t := by ring
    rw [hscalar]
  rw [hvec] at hc
  exact hc

private theorem mfderiv_comp_affine_line
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (J : ModelWithCorners ℝ Y H) (f : X → N) (u v : X)
    (hf : MDifferentiableAt 𝓘(ℝ, X) J f u) :
    mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ f (u + t • v)) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = mfderiv 𝓘(ℝ, X) J f u v := by
  let l (t : ℝ) : X := u + t • v
  let dl : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hl₀ : l 0 = u := by simp [l]
  have hl : HasFDerivAt l dl 0 := dl.hasFDerivAt.const_add u
  have hf' : MDifferentiableAt 𝓘(ℝ, X) J f (l 0) := hl₀.symm ▸ hf
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, X)) (I'' := J) 0 hf'
    hl.hasMFDerivAt.mdifferentiableAt
  rw [hl₀, hl.hasMFDerivAt.mfderiv] at hc
  have hunit : dl ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = v := by
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  exact (DFunLike.congr_fun hc _).trans (congrArg (mfderiv 𝓘(ℝ, X) J f u) hunit)

private theorem heq_verticalCotangent_of_scaled_frame
    {B Y U V W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (K : B → Submodule ℝ Y)
    {x y : B} (hxy : x = y) (L : W ≃L[ℝ] K x) (e : V ≃L[ℝ] K y)
    (d : U ≃L[ℝ] V) (D : V →L[ℝ] U) (hD : ∀ z, D (d z) = z)
    (p : U ≃ₗᵢ[ℝ] W) (w : U) (c : ℝ)
    (hL : ∀ v, (L v).val = (e (d (c • p.symm v))).val) :
    HEq ((innerSL ℝ (c • p w)).comp L.symm.toContinuousLinearMap)
      (((innerSL ℝ w).comp D).comp e.symm.toContinuousLinearMap) := by
  subst y
  apply heq_of_eq
  ext v
  obtain ⟨u, rfl⟩ := L.surjective v
  have hvalue : L u = e (d (c • p.symm u)) := Subtype.ext (hL u)
  change inner ℝ (c • p w) (L.symm (L u)) = inner ℝ w (D (e.symm (L u)))
  rw [L.symm_apply_apply, hvalue, e.symm_apply_apply, hD, real_inner_smul_left,
    real_inner_smul_right]
  exact congrArg (c * ·) (by simpa only [p.apply_symm_apply] using p.inner_map_map w (p.symm u))

private theorem mfderiv_affine_composition_of_eq
    {V DomainModel F H K X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup DomainModel] [NormedSpace ℝ DomainModel]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace K Y]
    {I : ModelWithCorners ℝ DomainModel H} {J : ModelWithCorners ℝ F K}
    (curve : ℝ → Y) (f : V → X) (g : X → Y) (u v : V)
    (hcurve : curve = g ∘ f ∘ (fun t : ℝ ↦ u + t • v))
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f u) (hg : MDifferentiableAt I J g (f u)) :
    mfderiv 𝓘(ℝ, ℝ) J curve 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) =
      mfderiv I J g (f u) (mfderiv 𝓘(ℝ, V) I f u v) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : HasFDerivAt (fun t : ℝ ↦ u + t • v) L 0 := L.hasFDerivAt.const_add u
  have hzero : u + (0 : ℝ) • v = u := by simp
  have hunit : L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = v := one_smul ℝ v
  rw [hcurve]
  exact (mfderiv_comp_comp_apply _ f g hL hzero hf hg _).trans
    (congrArg (fun w ↦ mfderiv I J g (f u) (mfderiv 𝓘(ℝ, V) I f u w)) hunit)

private theorem frameSphere_cotangentPole_affineDerivative (p : P) (u : R) :
    let := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let J := 𝓘(ℝ, E × R)
    let a := frameSphereStereographic (EB := E) r V
    let b := orthogonalSphereNormalizedChart r false
    let i : OrthogonalSphere r → Z := associatedBundleMk G P (OrthogonalSphere r) p
    ∀ v : V p.1,
      mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ a.symm ⟨p.1, (2 : ℝ) • p.2 u + t • v⟩)
        0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) =
      mfderiv (𝓡 r) J i (b.symm u)
        (mfderiv (𝓡 r) (𝓡 r) b.symm u ((1 / 2 : ℝ) • p.2.symm v)) := by
  intro _ S _ _ J a b i v
  have hb := orthogonalSphereNormalizedChart_smooth r false
  let v₀ : R := (1 / 2 : ℝ) • p.2.symm v
  let l (t : ℝ) := u + t • v₀
  have hfun : (fun t : ℝ ↦ a.symm ⟨p.1, (2 : ℝ) • p.2 u + t • v⟩) =
      i ∘ b.symm ∘ l := frameSphereStereographic_symm_affine_eq r V p u v
  have hi := (smoothAssociatedSphereFiberInclusion S p).contMDiff
  exact mfderiv_affine_composition_of_eq _ b.symm i u v₀ hfun
    (hb.2.mdifferentiable (by simp) u) (hi.mdifferentiable (by simp) (b.symm u))

private theorem frameSphere_cotangentPole_verticalDerivative (p : P) (u : R) :
    let := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let x : TotalSpace R V := ⟨p.1, (2 : ℝ) • p.2 u⟩
    let b := orthogonalSphereNormalizedChart r false
    let y := b.symm u
    let L := (exists_frameSphere_verticalDerivativeEquiv (EB := E) r V).choose
    let eV := associatedSphereFiberTangentEquiv S p y
    ∀ v : V p.1, ((L x v).val : E × R) =
      ((eV (mfderiv (𝓡 r) (𝓡 r) b.symm u ((1 / 2 : ℝ) • p.2.symm v))).val : E × R) := by
  intro _ S _ _ x b y L eV v
  let d := mfderiv (𝓡 r) (𝓡 r) b.symm u ((1 / 2 : ℝ) • p.2.symm v)
  have he : ((eV d).val : E × R) =
      mfderiv (𝓡 r) 𝓘(ℝ, E × R) (associatedBundleMk G P (OrthogonalSphere r) p) y d :=
    associatedSphereFiberTangentEquiv_apply S p y d
  have hnative := frameSphere_verticalDerivativeEquiv_apply (EB := E) r V x v
  exact hnative.trans
    ((frameSphere_cotangentPole_affineDerivative (n := n) r V p u v).trans he.symm)

private theorem frameSphere_cotangentPole_verticalCovector (p : P) (u w : R) :
    let := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let x : TotalSpace R V := ⟨p.1, (2 : ℝ) • p.2 u⟩
    let b := orthogonalSphereNormalizedChart r false
    let y := b.symm u
    let L := (exists_frameSphere_verticalDerivativeEquiv (EB := E) r V).choose
    let eV := associatedSphereFiberTangentEquiv S p y
    HEq ((innerSL ℝ ((1 / 2 : ℝ) • p.2 w)).comp (L x).symm.toContinuousLinearMap)
      (((innerSL ℝ w).comp (mfderiv (𝓡 r) (𝓡 r) b y)).comp eV.symm.toContinuousLinearMap) := by
  intro _ S _ _ x b y L eV
  let I := 𝓡 n
  let J := 𝓘(ℝ, E × R)
  let q := smoothAssociatedSphereProjection S
  let a := frameSphereStereographic (EB := E) r V
  let i : OrthogonalSphere r → Z := associatedBundleMk G P (OrthogonalSphere r) p
  have hpoint : a.symm x = i y := frameSphereStereographic_symm_two_smul (EB := E) r V p u
  have hb := orthogonalSphereNormalizedChart_smooth r false
  have hbt : u ∈ b.target := by
    rw [(orthogonalSphereNormalizedChart_properties r false).2.1]
    trivial
  have hbd : b.MDifferentiable (𝓡 r) (𝓡 r) :=
    ⟨hb.1.mdifferentiableOn (by simp), (hb.2.mdifferentiable (by simp)).mdifferentiableOn⟩
  let db : R ≃L[ℝ] TangentSpace (𝓡 r) y := hbd.symm.mfderiv hbt
  have hL (v : V p.1) : (L x v).val =
      (eV (db ((1 / 2 : ℝ) • p.2.symm v))).val :=
    frameSphere_cotangentPole_verticalDerivative (n := n) r V p u v
  -- The inverse-dual pole uses the same scaled frame derivative.
  let D : TangentSpace (𝓡 r) y →L[ℝ] R := mfderiv (𝓡 r) (𝓡 r) b y
  have hderiv : D.comp db.toContinuousLinearMap = ContinuousLinearMap.id ℝ R :=
    hbd.comp_symm_deriv hbt
  have hD (v : R) : D (db v) = v := DFunLike.congr_fun hderiv v
  exact
    heq_verticalCotangent_of_scaled_frame (U := R) (V := R) (W := V p.1)
      (fun z : Z ↦ (mfderiv J I q z).toLinearMap.ker) hpoint (L x) eV db D hD p.2 w (1 / 2) hL

-- Retain the native vertical kernel, actual normalized chart and both original metrics.
/-- The associated cotangent pole is the musical tangent chart with the exact reciprocal
scale and the same positive inverse-Riesz vertical correction. -/
theorem frameSphere_cotangentPole_eq_musical_tangentParametrization
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ E (TangentSpace (𝓡 n) : B → Type _))
    (h : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      ContMDiffRiemannianMetric 𝓘(ℝ, E × R) ∞ (E × R)
        (TangentSpace 𝓘(ℝ, E × R) : Z → Type _)) :
    let := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    let := S.toIsPrincipalBundle
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let J := 𝓘(ℝ, E × R)
    let q := smoothAssociatedSphereProjection S
    let H' : SmoothHorizontalLift q := H
    let h' : ContMDiffRiemannianMetric J ∞ (E × R) (TangentSpace J : Z → Type _) := h
    let C := (exists_frameSphere_verticalRieszComparison r V h').choose
    let F := (exists_frameSphere_tangentParametrization r V H').choose
    let d := (exists_tangentMusical_diffeomorph h').choose
    let eCot := associatedSphereCotangentHomeomorph S H'
    let Q := PrincipalBundlePullback (cotangentProjection (n := n) (M := B))
      (orthogonalFrameProjection r V)
    (∀ (x : Z) (v : TangentSpace (𝓡 n) (q x)),
      h'.inner x (H'.lift x v) = (g.inner (q x) v).comp (mfderiv J (𝓡 n) q x)) →
    ∀ (p : P) (ξ : TangentSpace (𝓡 n) p.1) (z : EuclideanSpace ℂ (Fin r)),
      let u : V p.1 := p.2 (WithLp.toLp 2 (fun i ↦ (z i).re))
      let w : V p.1 := p.2 (WithLp.toLp 2 (fun i ↦ (z i).im))
      let x : TotalSpace R V := ⟨p.1, (2 : ℝ) • u⟩
      let pQ : Q := ⟨(⟨p.1, g.inner p.1 ξ⟩, p), rfl⟩
      eCot (associatedBundleMk G Q
          (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) pQ
          (orthogonalSphereCotangentChart r false z)) =
        d (F ⟨⟨p.1, ξ⟩, (2 : ℝ) • u, (1 / 2 : ℝ) • C x w⟩) := by
  classical
  intro _ S _ _ _ J q _ _ C F d eCot Q hcompat p ξ z _ _ x pQ
  let I := 𝓡 n
  let hq := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle q hq
  let := verticalTangentVectorBundle q hq
  let := verticalTangentContMDiffVectorBundle q hq
  let K := VerticalTangentFiber J I q
  let L := (exists_frameSphere_verticalDerivativeEquiv (EB := E) r V).choose
  let eSplit := H.cotangentSplitHomeomorph q hq
  let u : R := WithLp.toLp 2 (fun i ↦ (z i).re)
  let w : R := WithLp.toLp 2 (fun i ↦ (z i).im)
  let a := frameSphereStereographic (EB := E) r V
  let b := orthogonalSphereNormalizedChart r false
  let y := b.symm u
  let i : OrthogonalSphere r → Z := associatedBundleMk G P (OrthogonalSphere r) p
  have hpoint : a.symm x = i y := frameSphereStereographic_symm_two_smul (EB := E) r V p u
  let ν₀ : K (a.symm x) →L[ℝ] ℝ :=
    (innerSL ℝ ((1 / 2 : ℝ) • p.2 w)).comp (L x).symm.toContinuousLinearMap
  have hν := frameSphere_cotangentPole_verticalCovector (n := n) r V p u w
  -- Compatibility recovers the same base covector and cancels the mixed metric terms.
  let v₁ : V p.1 := (1 / 2 : ℝ) • C x (p.2 w)
  let horizontal : E × R := H.lift (a.symm x) ξ
  let vertical : E × R := (L x v₁).val
  let tangent : TangentBundle J Z :=
    ⟨a.symm x, horizontal + vertical⟩
  have hF : (F ⟨⟨p.1, ξ⟩, (2 : ℝ) • p.2 u, v₁⟩ : TangentBundle J Z) = tangent := by
    let radial : E × R := mfderiv 𝓘(ℝ, ℝ) J
      (fun t : ℝ ↦ a.symm ⟨p.1, (2 : ℝ) • p.2 u + t • v₁⟩) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
    have ht : (F ⟨⟨p.1, ξ⟩, (2 : ℝ) • p.2 u, v₁⟩ : TangentBundle J Z) =
        ⟨a.symm x, horizontal + radial⟩ :=
      (exists_frameSphere_tangentParametrization r V H).choose_spec
        (⟨p.1, ξ⟩ : TangentBundle I B) ((2 : ℝ) • p.2 u) v₁
    have hd := frameSphere_verticalDerivativeEquiv_apply (EB := E) r V x v₁
    exact ht.trans (congrArg (fun v : E × R ↦
      (⟨a.symm x, horizontal + v⟩ : TangentBundle J Z)) hd.symm)
  have hqpoint : q (a.symm x) = p.1 := by
    rw [hpoint]
    rfl
  have hsplit : eSplit (d tangent) =
      ⟨a.symm x, g.inner p.1 ξ, ν₀⟩ := by
    have hd : d tangent = ⟨tangent.proj, h.inner tangent.proj tangent.snd⟩ :=
      (exists_tangentMusical_diffeomorph h).choose_spec tangent
    have he : eSplit ⟨tangent.proj, h.inner tangent.proj tangent.snd⟩ =
        H.cotangentSplitMap q ⟨tangent.proj, h.inner tangent.proj tangent.snd⟩ :=
      (SmoothHorizontalLift.exists_cotangentSplitHomeomorph q hq H).choose_spec.1 _
    apply (congrArg eSplit hd).trans
    apply he.trans
    apply TotalSpace.ext
    · rfl
    · apply heq_of_eq
      apply Prod.ext
      · change (h.inner (a.symm x) (horizontal + vertical)).comp
          (H.lift (a.symm x)) = g.inner p.1 ξ
        have hbase := @metric_horizontal_add_vertical E (E × R) _ _ _ _ (h.inner (a.symm x))
          (g.inner (q (a.symm x))) (H.lift (a.symm x)) (mfderiv J I q (a.symm x))
          (hcompat (a.symm x)) (h.symm (a.symm x)) (fun v ↦ H.right_inv (a.symm x) v)
          ξ vertical (L x v₁).property
        let baseCovector (b : B) : E →L[ℝ] ℝ :=
          g.inner b (show TangentSpace I b from (show E from ξ))
        exact hbase.trans (congrArg baseCovector hqpoint)
      · ext η
        have hriesz := (exists_frameSphere_verticalRieszComparison r V h).choose_spec.1 x
        exact @metric_vertical_riesz E (E × R) (V p.1) _ _ _ _ _ _
          (h.inner (a.symm x)) (g.inner (q (a.symm x))) (H.lift (a.symm x))
          (mfderiv J I q (a.symm x)) (hcompat (a.symm x)) (L x) (C x) hriesz
          ξ (p.2 w) (1 / 2) η
  have hcot : eCot (associatedBundleMk G Q _ pQ
        (orthogonalSphereCotangentChart r false z)) = eSplit.symm
      ⟨associatedBundleMk G P (OrthogonalSphere r) p
          (orthogonalSphereCotangentChart r false z).proj,
        g.inner p.1 ξ,
        (associatedSphereCotangentRepresentative S p
          (orthogonalSphereCotangentChart r false z)).snd⟩ :=
    (exists_associatedSphereCotangentHomeomorph S H).choose_spec pQ
      (orthogonalSphereCotangentChart r false z)
  apply eSplit.injective
  change eSplit (eCot (associatedBundleMk G Q _ pQ
    (orthogonalSphereCotangentChart r false z))) =
      eSplit (d (F ⟨⟨p.1, ξ⟩, (2 : ℝ) • p.2 u, v₁⟩))
  have hleft := (congrArg eSplit hcot).trans (eSplit.apply_symm_apply _)
  have hright := (congrArg (fun v : TangentBundle J Z ↦ eSplit (d v)) hF).trans hsplit
  apply hleft.trans
  apply Eq.trans _ hright.symm
  rw [orthogonalSphereCotangentChart_apply]
  symm
  apply TotalSpace.ext
  · exact hpoint
  · have hprod {α β γ : Type} (a : α) {v : β} {w : γ} (hvw : HEq v w) :
        HEq (a, v) (a, w) := by
      cases hvw
      rfl
    exact hprod (g.inner p.1 ξ) hν

end AtiyahSinger
