/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.FrameSphereTangentNormalBundle
public import LeanPool.AtiyahSinger.Geometry.TubularNeighborhood

/-!
# A normalized tube for the original frame-sphere tangent embedding

Public module ID: M1253.

For a horizontal lift adapted to the south section, the actual horizontal-
plus-vertical parametrization is transported through its own ordered normal
derivative. The result is a tubular neighborhood of the
original tangent embedding, normalized on the prescribed quotient normal.
The same original normal isomorphism is used on both ordered factors.

The whole doubled bundle maps to the tangent vectors over the original south
chart, including rank zero. No cotangent metric comparison is asserted here.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Topology
open scoped ContDiff

private theorem contMDiff_pullback_diagonal_fiberMap
    {X Y E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]
    {A B : Y → Type*}
    [∀ y, AddCommGroup (A y)]
    [∀ y, AddCommGroup (B y)]
    [∀ x, TopologicalSpace (A x)] [∀ x, TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace V A)] [FiberBundle V A]
    [TopologicalSpace (TotalSpace W B)] [FiberBundle W B]
    (p : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) X Y ∞) (e : ∀ y, A y → B y)
    (he : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, V)) (𝓘(ℝ, F).prod 𝓘(ℝ, W)) ∞
      (fun z : TotalSpace V A ↦ (⟨z.proj, e z.proj z.snd⟩ : TotalSpace W B))) :
    let C := (p : X → Y) *ᵖ A
    let D := (p : X → Y) *ᵖ B
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V × V)) (𝓘(ℝ, E).prod 𝓘(ℝ, W × W)) ∞
      (fun z : TotalSpace (V × V) (C ×ᵇ C) ↦
        (⟨z.proj, e (p z.proj) z.snd.1, e (p z.proj) z.snd.2⟩ :
          TotalSpace (W × W) (D ×ᵇ D))) := by
  intro C D z
  let I := 𝓘(ℝ, E).prod 𝓘(ℝ, V × V)
  have ht : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun w : TotalSpace (V × V) (C ×ᵇ C) ↦ w.proj) z := Bundle.contMDiffAt_proj _
  have hb := p.contMDiff.contMDiffAt.comp z ht
  have hc := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt I I ∞ id z)).2
  have hfirst : ContMDiffAt I (𝓘(ℝ, F).prod 𝓘(ℝ, V)) ∞
      (fun w : TotalSpace (V × V) (C ×ᵇ C) ↦ (⟨p w.proj, w.snd.1⟩ : TotalSpace V A)) z :=
    Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨hb, (ContinuousLinearMap.fst ℝ V V).contDiff.contMDiff.contMDiffAt.comp z hc⟩
  have hsecond : ContMDiffAt I (𝓘(ℝ, F).prod 𝓘(ℝ, V)) ∞
      (fun w : TotalSpace (V × V) (C ×ᵇ C) ↦ (⟨p w.proj, w.snd.2⟩ : TotalSpace V A)) z :=
    Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨hb, (ContinuousLinearMap.snd ℝ V V).contDiff.contMDiff.contMDiffAt.comp z hc⟩
  have hu := he.contMDiffAt.comp z hfirst
  have hw := he.contMDiffAt.comp z hsecond
  exact Bundle.contMDiffAt_totalSpace_iff.mpr
    ⟨ht, (Bundle.contMDiffAt_totalSpace_iff.mp hu).2.prodMk_space
      (Bundle.contMDiffAt_totalSpace_iff.mp hw).2⟩

private def bundleDiffeomorph_of_fiberEquiv
    {X H V W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] [ChartedSpace H X] {A B : X → Type*}
    [∀ x, TopologicalSpace (A x)] [∀ x, TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace V A)] [FiberBundle V A]
    [TopologicalSpace (TotalSpace W B)] [FiberBundle W B]
    (e : ∀ x, A x ≃ B x)
    (hForward : ContMDiff (𝓘(ℝ, H).prod 𝓘(ℝ, V)) (𝓘(ℝ, H).prod 𝓘(ℝ, W)) ∞
      (fun z : TotalSpace V A ↦ (⟨z.proj, e z.proj z.snd⟩ : TotalSpace W B)))
    (hInverse : ContMDiff (𝓘(ℝ, H).prod 𝓘(ℝ, W)) (𝓘(ℝ, H).prod 𝓘(ℝ, V)) ∞
      (fun z : TotalSpace W B ↦ (⟨z.proj, (e z.proj).symm z.snd⟩ : TotalSpace V A))) :
    TotalSpace V A ≃ₘ⟮𝓘(ℝ, H).prod 𝓘(ℝ, V), 𝓘(ℝ, H).prod 𝓘(ℝ, W)⟯ TotalSpace W B where
  toFun z := ⟨z.proj, e z.proj z.snd⟩
  invFun z := ⟨z.proj, (e z.proj).symm z.snd⟩
  left_inv z := congrArg (TotalSpace.mk z.proj) ((e z.proj).symm_apply_apply z.snd)
  right_inv z := congrArg (TotalSpace.mk z.proj) ((e z.proj).apply_symm_apply z.snd)
  contMDiff_toFun := hForward
  contMDiff_invFun := hInverse

private def diffeomorphWithEqualModels {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I I' : ModelWithCorners ℝ E H} {J J' : ModelWithCorners ℝ F K}
    (hI : I = I') (hJ : J = J') (f : Diffeomorph I J M N ∞) :
    Diffeomorph I' J' M N ∞ where
  toEquiv := f.toEquiv
  contMDiff_toFun := hI ▸ hJ ▸ f.contMDiff_toFun
  contMDiff_invFun := hI ▸ hJ ▸ f.contMDiff_invFun

private def diffeomorphOfSmoothEquiv {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F K}
    (e : M ≃ N) (forward : ContMDiff I J ∞ e) (inverse : ContMDiff J I ∞ e.symm) :
    Diffeomorph I J M N ∞ where
  toEquiv := e
  contMDiff_toFun := forward
  contMDiff_invFun := inverse

private theorem radialCurve_eq_of_linearEquiv {E F X : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D : E → X) (F' : F → X) (e : E ≃ₗ[ℝ] F) (h : ∀ v, D v = F' (e v)) (v : E) :
    (fun t : ℝ ↦ D (t • v)) = fun t : ℝ ↦ F' (t • e v) := by
  funext t
  exact (h (t • v)).trans (congrArg F' (e.map_smul t v))

private theorem normalizedRadialValue {E F X : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D : E → X) (F' : F → X) (e : E ≃ₗ[ℝ] F)
    (rad : (ℝ → X) → E) (h : ∀ v, D v = F' (e v))
    (hr : ∀ w, rad (fun t : ℝ ↦ F' (t • w)) = e.symm w) (v : E) :
    rad (fun t : ℝ ↦ D (t • v)) = v :=
  (congrArg rad (radialCurve_eq_of_linearEquiv D F' e h v)).trans
    ((hr (e v)).trans (e.symm_apply_apply v))

private theorem mfderiv_radialCurve_of_eq {U Model H X : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (J : ModelWithCorners ℝ Model H) (f : U → X) (c : ℝ → X) (v : U)
    (hf : ContMDiff 𝓘(ℝ, U) J ∞ f) (hc : c = fun t ↦ f (t • v)) :
    mfderiv 𝓘(ℝ, ℝ) J c 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) =
      mfderiv 𝓘(ℝ, U) J f 0 ((NormedSpace.fromTangentSpace (0 : U)).symm v) := by
  let l : ℝ →L[ℝ] U := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, U)) (I'' := J) 0
    (hf.mdifferentiable (by simp) (l 0)) (l.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  rw [show l 0 = 0 from map_zero l, l.hasFDerivAt.hasMFDerivAt.mfderiv] at hchain
  have hd := DFunLike.congr_fun hchain ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
  change _ = mfderiv 𝓘(ℝ, U) J f 0 (l (1 : ℝ)) at hd
  rw [hc]
  exact hd.trans (congrArg (mfderiv 𝓘(ℝ, U) J f 0) (one_smul ℝ v))

attribute [local instance] normalBundleTopology

private def tubularNeighborhood_of_radialDerivative
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (U : TopologicalSpace.Opens N)
    (D : letI := normalBundleFiberBundle f hf
      letI := normalBundleVectorBundle f hf
      letI := normalBundleContMDiffVectorBundle f hf
      TotalSpace (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f)
        ≃ₘ⟮𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F), 𝓘(ℝ, F)⟯ U)
    (hzero : ∀ x : M, (D ⟨x, 0⟩ : N) = f x)
    (hradial : ∀ (x : M) (v : NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f x),
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun t : ℝ ↦ (D ⟨x, t • v⟩ : N)) 0
          ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) = v) :
    TubularNeighborhood f hf := by
  let := normalBundleFiberBundle f hf
  let := normalBundleVectorBundle f hf
  let := normalBundleContMDiffVectorBundle f hf
  refine ⟨U, D, hzero, fun x ↦ ?_⟩
  dsimp only
  intro v
  let B := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
  let V := NormalModel E F
  let b := trivializationAt V B x
  let c := b.continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt V B x)
  let d : V → N := fun u ↦ D ⟨x, c.symm u⟩
  have hd : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ d := by
    apply (contMDiff_subtype_val.comp D.contMDiff_toFun).comp
    intro u
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨contMDiffAt_const, ?_⟩
    apply contMDiffAt_id.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro u
    change (b ⟨x, c.symm u⟩).2 = u
    exact c.apply_symm_apply u
  have hcurve : (fun t : ℝ ↦ (D ⟨x, t • c.symm v⟩ : N)) = fun t : ℝ ↦ d (t • v) := by
    funext t
    change (D ⟨x, t • c.symm v⟩ : N) = (D ⟨x, c.symm (t • v)⟩ : N)
    rw [map_smul]
  exact (congrArg (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ
    (mfderiv_radialCurve_of_eq 𝓘(ℝ, F) d _ v hd hcurve)).symm.trans (hradial x (c.symm v))

variable (r : ℕ) {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  [IsManifold 𝓘(ℝ, EB) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V 𝓘(ℝ, EB)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ (EuclideanSpace ℝ (Fin r)) V]

attribute [local instance] orthogonalFrameTopology continuousSMul_orthogonalSphere
  verticalTangentTopology tangentBundleFullChartedSpace
  tangentBundle_full_isManifold

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)

/-- Derivative normalization of the tangent chart as a tubular neighborhood of the tangent map. -/
def HasFrameSphereTangentTubularNeighborhood
    (H : letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
      let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) : Prop :=
    letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let I := 𝓘(ℝ, EB)
    let J := 𝓘(ℝ, EB × R)
    let H' : SmoothHorizontalLift (smoothAssociatedSphereProjection S) := H
    let a := frameSphereStereographic (EB := EB) r V
    let j : ContMDiffMap I J B Z ∞ :=
      ⟨fun x ↦ a.symm ⟨x, 0⟩,
        (frameSphereStereographic_spec (EB := EB) r V).2.2.2.2.2.comp
          (contMDiff_zeroSection ℝ V)⟩
    let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := EB) r V
    let F := (exists_frameSphere_tangentParametrization (EB := EB) r V H).choose
    let e := (exists_frameSphere_normalEquiv (EB := EB) r V).choose
    ∀ (_hH : ∀ x : B, H'.lift (j x) = mfderiv I J j x),
      ∃ K : TangentNormalSplitting j hj,
        ∃ T : TubularNeighborhood (smoothTangentMap j) (isImmersion_smoothTangentMap j hj),
          ∀ (z : TangentBundle I B) (u w : V z.proj),
            (T.diffeomorph ⟨z, (K.equiv z).symm (e z.proj u, e z.proj w)⟩ :
              TangentBundle J Z) = F ⟨z, u, w⟩

-- Normalize the same whole chart by its actual radial derivative, in the original normal atlas.
/-- With a south-adapted horizontal lift, the tangent parametrization becomes a tube
through its ordered normal derivative. -/
theorem exists_frameSphere_tangentTubularNeighborhood
    (H : letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
      let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    HasFrameSphereTangentTubularNeighborhood r V H := by
  unfold HasFrameSphereTangentTubularNeighborhood
  classical
  intro S I J _ a j hj F e hH
  let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let IT := 𝓘(ℝ, EB × EB)
  let JT := 𝓘(ℝ, (EB × R) × (EB × R))
  have he := (exists_frameSphere_normalEquiv (EB := EB) r V).choose_spec
  have splitting := exists_frameSphere_tangentNormalSplitting (EB := EB) r V H hH
  have hzero (z : TangentBundle I B) :
      (F ⟨z, 0, 0⟩ : TangentBundle J Z) = smoothTangentMap j z := splitting.1 z
  let K : TangentNormalSplitting j hj := splitting.2.choose
  have hK (z : TangentBundle I B) (u w : V z.proj) :
      (K.equiv z).symm (e z.proj u, e z.proj w) =
        (LinearMap.range (mfderiv IT JT (smoothTangentMap j) z).toLinearMap).mkQ
          (mfderiv 𝓘(ℝ, ℝ) JT (fun t : ℝ ↦ (F ⟨z, t • u, t • w⟩ : TangentBundle J Z)) 0
            ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) := splitting.2.choose_spec z u w
  clear_value K
  clear splitting
  let prT : ContMDiffMap IT I (TangentBundle I B) B ∞ :=
    ⟨Bundle.TotalSpace.proj, (smoothTangentBundleProjection EB B).contMDiff⟩
  let Vt := (prT : TangentBundle I B → B) *ᵖ V
  let W := Vt ×ᵇ Vt
  let : FiberBundle (R × R) W := by
    change FiberBundle (R × R) (Vt ×ᵇ Vt)
    infer_instance
  let : VectorBundle ℝ (R × R) W := by
    change VectorBundle ℝ (R × R) (Vt ×ᵇ Vt)
    infer_instance
  let : ContMDiffVectorBundle ∞ (R × R) W IT := by
    change ContMDiffVectorBundle ∞ (R × R) (Vt ×ᵇ Vt) IT
    infer_instance
  let C := IT.prod 𝓘(ℝ, R × R)
  let fT := smoothTangentMap j
  let hfT := isImmersion_smoothTangentMap j hj
  let := normalBundleFiberBundle j hj.isImmersion
  let := normalBundleVectorBundle j hj.isImmersion
  let := normalBundleContMDiffVectorBundle j hj.isImmersion
  let := normalBundleFiberBundle fT hfT
  let := normalBundleVectorBundle fT hfT
  let := normalBundleContMDiffVectorBundle fT hfT
  let ν := NormalBundle I J j
  let νT := NormalBundle IT JT fT
  let N := NormalModel EB (EB × R)
  let NT := NormalModel (EB × EB) ((EB × R) × (EB × R))
  let νP := (prT : TangentBundle I B → B) *ᵖ ν
  -- Apply the same original normal isomorphism to both pulled factors.
  have hforward : ContMDiff C (IT.prod 𝓘(ℝ, N × N)) ∞
      (fun z : TotalSpace (R × R) W ↦
        (⟨z.proj, e z.proj.proj z.snd.1, e z.proj.proj z.snd.2⟩ :
          TotalSpace (N × N) (νP ×ᵇ νP))) :=
    contMDiff_pullback_diagonal_fiberMap prT (fun x u ↦ e x u) he.2.1
  have hinverse : ContMDiff (IT.prod 𝓘(ℝ, N × N)) C ∞
      (fun z : TotalSpace (N × N) (νP ×ᵇ νP) ↦
        (⟨z.proj, (e z.proj.proj).symm z.snd.1,
          (e z.proj.proj).symm z.snd.2⟩ : TotalSpace (R × R) W)) :=
    contMDiff_pullback_diagonal_fiberMap prT (fun x u ↦ (e x).symm u) he.2.2
  let dV := @bundleDiffeomorph_of_fiberEquiv
    (TangentBundle I B) (EB × EB) (R × R) (N × N) _ _ _ _ _ _ _ _ W (νP ×ᵇ νP) _ _ _ _ _ _
    (fun z ↦ (e z.proj).toEquiv.prodCongr (e z.proj).toEquiv) hforward hinverse
  let splitNormal := TangentNormalSplitting.totalHomeomorph j hj K
  let dK := diffeomorphOfSmoothEquiv (I := IT.prod 𝓘(ℝ, N × N)) (J := IT.prod 𝓘(ℝ, NT))
    splitNormal.symm.toEquiv K.contMDiff_invFun K.contMDiff_toFun
  let U : TopologicalSpace.Opens (TangentBundle J Z) :=
    ⟨Bundle.TotalSpace.proj ⁻¹' a.source,
      a.open_source.preimage (FiberBundle.continuous_proj (EB × R) (TangentSpace J))⟩
  have hIT : IT = I.tangent := modelWithCornersSelf_prod
  have hJT : JT = J.tangent := modelWithCornersSelf_prod
  let F' : TotalSpace (R × R) W ≃ₘ⟮C, JT⟯ U :=
    diffeomorphWithEqualModels (congrArg (·.prod 𝓘(ℝ, R × R)) hIT.symm) hJT.symm F
  let D : TotalSpace NT νT ≃ₘ⟮IT.prod 𝓘(ℝ, NT), JT⟯ U := dK.symm.trans (dV.symm.trans F')
  have hD (z : TangentBundle I B) (v : νT z) :
      (D ⟨z, v⟩ : TangentBundle J Z) =
        F ⟨z, (e z.proj).symm (K.equiv z v).1, (e z.proj).symm (K.equiv z v).2⟩ := rfl
  have hmapZero (z : TangentBundle I B) : (D ⟨z, 0⟩ : TangentBundle J Z) = fT z := by
    let k := (K.equiv z).trans ((e z.proj).prodCongr (e z.proj)).symm
    let Fz (u : V z.proj × V z.proj) : TangentBundle J Z := F ⟨z, u.1, u.2⟩
    have hD₀ : (D ⟨z, 0⟩ : TangentBundle J Z) = Fz (k 0) := hD z 0
    exact hD₀.trans ((congrArg Fz k.map_zero).trans (hzero z))
  have hradial (z : TangentBundle I B) (v : νT z) :
      (LinearMap.range (mfderiv IT JT fT z).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) JT (fun t : ℝ ↦ (D ⟨z, t • v⟩ : TangentBundle J Z)) 0
          ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) = v := by
    let ep := (e z.proj).prodCongr (e z.proj)
    let d : νT z → TangentBundle J Z := fun u ↦ D ⟨z, u⟩
    let f : (V z.proj × V z.proj) → TangentBundle J Z := fun u ↦ F ⟨z, u.1, u.2⟩
    let k := (K.equiv z).trans ep.symm
    have hd (u : νT z) : d u = f (k u) := hD z u
    let rad : (ℝ → TangentBundle J Z) → νT z := fun c ↦
      (LinearMap.range (mfderiv IT JT fT z).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) JT c 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))
    have hr (u : V z.proj × V z.proj) :
        rad (fun t : ℝ ↦ f (t • u)) = k.symm u := (hK z u.1 u.2).symm
    exact normalizedRadialValue d f k rad hd hr v
  let T := tubularNeighborhood_of_radialDerivative fT hfT U D hmapZero hradial
  refine ⟨K, T, ?_⟩
  intro z u w
  change (D ⟨z, (K.equiv z).symm (e z.proj u, e z.proj w)⟩ : TangentBundle J Z) =
    (F ⟨z, u, w⟩ : TangentBundle J Z)
  have hk := (K.equiv z).apply_symm_apply (e z.proj u, e z.proj w)
  have hu : (e z.proj).symm
      (K.equiv z ((K.equiv z).symm (e z.proj u, e z.proj w))).1 = u :=
    (congrArg (fun v : ν z.proj × ν z.proj ↦ (e z.proj).symm v.1) hk).trans
      ((e z.proj).symm_apply_apply u)
  have hw : (e z.proj).symm
      (K.equiv z ((K.equiv z).symm (e z.proj u, e z.proj w))).2 = w :=
    (congrArg (fun v : ν z.proj × ν z.proj ↦ (e z.proj).symm v.2) hk).trans
      ((e z.proj).symm_apply_apply w)
  have hp : ((e z.proj).symm
        (K.equiv z ((K.equiv z).symm (e z.proj u, e z.proj w))).1,
      (e z.proj).symm
        (K.equiv z ((K.equiv z).symm (e z.proj u, e z.proj w))).2) = (u, w) :=
    Prod.ext hu hw
  have hfinal := congrArg (fun v : V z.proj × V z.proj ↦
    (F ⟨z, v.1, v.2⟩ : TangentBundle J Z)) hp
  exact (hD z ((K.equiv z).symm (e z.proj u, e z.proj w))).trans hfinal

end AtiyahSinger
