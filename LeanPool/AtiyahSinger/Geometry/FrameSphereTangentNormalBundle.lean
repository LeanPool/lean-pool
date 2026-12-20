/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.BundleNormalDerivative
public import LeanPool.AtiyahSinger.Geometry.FrameSphereNormalBundle
public import LeanPool.AtiyahSinger.Geometry.FrameSphereTangentParametrization
public import LeanPool.AtiyahSinger.Geometry.TangentNormalSplittingCriterion

/-!
# The ordered normal derivative of the actual frame-sphere tangent chart

Public module ID: M1251.

The actual tangent parametrization, with a horizontal lift adapted to the
south section, has an invertible normal derivative. Its first component is
the original base normal derivative; on the second factor it is the original
vertical map. Exactness gives the required ordered splitting without removing
the lower-left term contributed by variation of the horizontal lift.

All maps, quotient normals, tangent models and radial curves are the specified
native ones. This is the normal comparison required by the frame-sphere tube;
the cotangent musical and pole comparisons are separate geometric comparisons.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Topology
open scoped ContDiff

attribute [local instance] tangentBundleFullChartedSpace tangentBundle_full_isManifold
  normalBundleTopology

private theorem contMDiff_tangentOpenDiffeomorphValue
    {E F K X N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [TopologicalSpace X] [ChartedSpace (ModelProd (ModelProd E E) K) X]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (U : TopologicalSpace.Opens (TangentBundle 𝓘(ℝ, F) N))
    (e : X ≃ₘ⟮(𝓘(ℝ, E)).tangent.prod 𝓘(ℝ, K), (𝓘(ℝ, F)).tangent⟯ U) :
    let : ChartedSpace (ModelProd (E × E) K) X :=
      inferInstanceAs (ChartedSpace (ModelProd (ModelProd E E) K) X)
    ContMDiff (𝓘(ℝ, E × E).prod 𝓘(ℝ, K)) 𝓘(ℝ, F × F) ∞
      (fun z ↦ (e z : TangentBundle 𝓘(ℝ, F) N)) := by
  intro _
  rw (occs := .pos [1]) [show 𝓘(ℝ, E × E) = (𝓘(ℝ, E)).tangent from modelWithCornersSelf_prod]
  rw (occs := .pos [1]) [show 𝓘(ℝ, F × F) = (𝓘(ℝ, F)).tangent from modelWithCornersSelf_prod]
  exact contMDiff_subtype_val.comp e.contMDiff_toFun

private theorem contMDiff_double_pullbackBundleMap
    {E F H K B X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace X] [ChartedSpace K X]
    (V W : B → Type*) [∀ b, TopologicalSpace (V b)] [∀ b, TopologicalSpace (W b)]
    [∀ b, Zero (V b)] [∀ b, Zero (W b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [TopologicalSpace (TotalSpace E W)] [FiberBundle E W]
    (pr : ContMDiffMap 𝓘(ℝ, K) 𝓘(ℝ, H) X B ∞)
    (e : ∀ b, V b → W b)
    (he : ContMDiff (𝓘(ℝ, H).prod 𝓘(ℝ, F)) (𝓘(ℝ, H).prod 𝓘(ℝ, E)) ∞
      (fun z : TotalSpace F V ↦ TotalSpace.mk' E z.proj (e z.proj z.snd))) :
    let J := 𝓘(ℝ, K)
    let VP := (pr : X → B) *ᵖ V
    let WP := (pr : X → B) *ᵖ W
    letI : ∀ x : X, Zero (((pr : X → B) *ᵖ V) x) := fun x ↦ inferInstanceAs (Zero (V (pr x)))
    letI : ∀ x : X, Zero (((pr : X → B) *ᵖ W) x) := fun x ↦ inferInstanceAs (Zero (W (pr x)))
    letI : ∀ x : X, TopologicalSpace (((pr : X → B) *ᵖ V) x) :=
      fun x ↦ inferInstanceAs (TopologicalSpace (V (pr x)))
    letI : ∀ x : X, TopologicalSpace (((pr : X → B) *ᵖ W) x) :=
      fun x ↦ inferInstanceAs (TopologicalSpace (W (pr x)))
    letI : FiberBundle F VP := FiberBundle.pullback (F := F) (E := V) pr
    letI : FiberBundle E WP := FiberBundle.pullback (F := E) (E := W) pr
    letI : FiberBundle (F × F) (VP ×ᵇ VP) := FiberBundle.prod F VP F VP
    letI : FiberBundle (E × E) (WP ×ᵇ WP) := FiberBundle.prod E WP E WP
    ContMDiff (J.prod 𝓘(ℝ, F × F)) (J.prod 𝓘(ℝ, E × E)) ∞
      (fun z : TotalSpace (F × F) (VP ×ᵇ VP) ↦
        (⟨z.proj, e (pr z.proj) z.snd.1, e (pr z.proj) z.snd.2⟩ :
          TotalSpace (E × E) (WP ×ᵇ WP))) := by
  intro J VP WP
  let : ∀ x : X, Zero (((pr : X → B) *ᵖ V) x) := fun x ↦ inferInstanceAs (Zero (V (pr x)))
  let : ∀ x : X, Zero (((pr : X → B) *ᵖ W) x) := fun x ↦ inferInstanceAs (Zero (W (pr x)))
  let : ∀ x : X, TopologicalSpace (((pr : X → B) *ᵖ V) x) :=
      fun x ↦ inferInstanceAs (TopologicalSpace (V (pr x)))
  let : ∀ x : X, TopologicalSpace (((pr : X → B) *ᵖ W) x) :=
      fun x ↦ inferInstanceAs (TopologicalSpace (W (pr x)))
  let : FiberBundle F VP := FiberBundle.pullback (F := F) (E := V) pr
  let : FiberBundle E WP := FiberBundle.pullback (F := E) (E := W) pr
  let : FiberBundle (F × F) (VP ×ᵇ VP) := FiberBundle.prod F VP F VP
  let : FiberBundle (E × E) (WP ×ᵇ WP) := FiberBundle.prod E WP E WP
  let I := 𝓘(ℝ, H)
  intro z
  have ht : ContMDiffAt (J.prod 𝓘(ℝ, F × F)) J ∞
      (fun w : TotalSpace (F × F) (VP ×ᵇ VP) ↦ w.proj) z :=
    Bundle.contMDiffAt_proj (VP ×ᵇ VP)
  have hb := pr.contMDiff.contMDiffAt.comp z ht
  have hc := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt (J.prod 𝓘(ℝ, F × F))
      (J.prod 𝓘(ℝ, F × F)) ∞ id z)).2
  have hfirst : ContMDiffAt (J.prod 𝓘(ℝ, F × F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w : TotalSpace (F × F) (VP ×ᵇ VP) ↦
        (⟨pr w.proj, w.snd.1⟩ : TotalSpace F V)) z := by
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    exact ⟨hb, (ContinuousLinearMap.fst ℝ F F).contDiff.contMDiff.contMDiffAt.comp z hc⟩
  have hsecond : ContMDiffAt (J.prod 𝓘(ℝ, F × F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w : TotalSpace (F × F) (VP ×ᵇ VP) ↦
        (⟨pr w.proj, w.snd.2⟩ : TotalSpace F V)) z := by
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    exact ⟨hb, (ContinuousLinearMap.snd ℝ F F).contDiff.contMDiff.contMDiffAt.comp z hc⟩
  have hu := he.contMDiffAt.comp z hfirst
  have hw := he.contMDiffAt.comp z hsecond
  apply (Bundle.contMDiffAt_totalSpace_iff (E := WP ×ᵇ WP)).mpr
  exact ⟨ht, (Bundle.contMDiffAt_totalSpace_iff.mp hu).2.prodMk_space
    (Bundle.contMDiffAt_totalSpace_iff.mp hw).2⟩

private theorem contMDiff_bundle_fiber_ray
    {H F X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace H X]
    (W : X → Type*) [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [TopologicalSpace (TotalSpace F W)]
    [FiberBundle F W] [VectorBundle ℝ F W] (z : X) (v : W z) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun t : ℝ ↦ TotalSpace.mk' F z (t • v)) := by
  intro t
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_const, ?_⟩
  let b := trivializationAt F W z
  have hz : z ∈ b.baseSet := mem_baseSet_trivializationAt F W z
  have hlinear : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞
      (fun t : ℝ ↦ t • (b ⟨z, v⟩).2) t := contMDiffAt_id.smul contMDiffAt_const
  apply hlinear.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change (b ⟨z, t • v⟩).2 = t • (b ⟨z, v⟩).2
  simp only [← b.continuousLinearMapAt_apply_of_mem ℝ hz, map_smul]

private theorem tangentNormalProjection_curve
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (z : TangentBundle 𝓘(ℝ, E) M)
    (γ : ℝ → TangentBundle 𝓘(ℝ, F) N)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F × F) γ 0)
    (h₀ : γ 0 = smoothTangentMap f z) (u : ℝ) :
    let fT := smoothTangentMap f
    let pr := smoothTangentBundleProjection F N
    let v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F × F) γ 0 u
    tangentNormalProjection f hf z
        ((LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) fT z).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z.proj).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (pr ∘ γ) 0 u) := by
  intro fT pr v
  have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F × F)) (I'' := 𝓘(ℝ, F)) 0
    (pr.contMDiff.mdifferentiable (by simp) (γ 0)) hγ
  rw [h₀] at hchain
  have hp := (exists_tangentNormal_exactSequence f hf).choose_spec.choose_spec.2.2.2.1 z v
  exact hp.trans (congrArg
    (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z.proj).toLinearMap).mkQ
    (DFunLike.congr_fun hchain u).symm)

private theorem tangentNormalQuotient_affineFiberCurve
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (z : TangentBundle 𝓘(ℝ, E) M)
    (v : F) :
    let y := smoothTangentMap f z
    let γ (t : ℝ) : TangentBundle 𝓘(ℝ, F) N := ⟨y.proj, (show F from y.snd) + t • v⟩
    (LinearMap.range
        (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) (smoothTangentMap f) z).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F × F) γ 0
          ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) =
      tangentNormalVerticalMap f hf z
        ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z.proj).toLinearMap).mkQ v) := by
  intro y γ
  have hder := mfderiv_tangent_affine_smul y v
  have hi := (exists_tangentNormal_exactSequence f hf).choose_spec.choose_spec.2.2.1 z v
  exact (congrArg
    (LinearMap.range
      (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) (smoothTangentMap f) z).toLinearMap).mkQ
    hder).trans hi.symm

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
  verticalTangentTopology

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)

-- Both canonical normal components are checked on the same actual radial family.
/-- The actual tangent chart determines a normalized ordered splitting of its normal bundle. -/
theorem exists_frameSphere_tangentNormalSplitting
    (H : letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
      let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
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
      (∀ z : TangentBundle I B, (F ⟨z, 0, 0⟩ : TangentBundle J Z) =
        smoothTangentMap j z) ∧
      ∃ K : TangentNormalSplitting j hj,
        ∀ (z : TangentBundle I B) (u w : V z.proj),
          (K.equiv z).symm (e z.proj u, e z.proj w) =
            (LinearMap.range (mfderiv 𝓘(ℝ, EB × EB) 𝓘(ℝ, (EB × R) × (EB × R))
              (smoothTangentMap j) z).toLinearMap).mkQ
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (EB × R) × (EB × R))
                  (fun t : ℝ ↦ (F ⟨z, t • u, t • w⟩ : TangentBundle J Z)) 0
                  ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) := by
  classical
  intro _ S _ _ I J _ a j hj F e hH
  let IT := 𝓘(ℝ, EB × EB)
  let JT := 𝓘(ℝ, (EB × R) × (EB × R))
  have hF := (exists_frameSphere_tangentParametrization (EB := EB) r V H).choose_spec
  have he := (exists_frameSphere_normalEquiv (EB := EB) r V).choose_spec
  let q : ContMDiffMap J I Z B ∞ := smoothAssociatedSphereProjection S
  let L : ∀ z : TotalSpace R V, V z.proj ≃L[ℝ]
      VerticalTangentFiber J I q (a.symm z) :=
    (exists_frameSphere_verticalDerivativeEquiv (EB := EB) r V).choose
  have hL (z : TotalSpace R V) (v : V z.proj) : (L z v).val =
      mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ a.symm ⟨z.proj, z.snd + t • v⟩) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) :=
    (exists_frameSphere_verticalDerivativeEquiv (EB := EB) r V).choose_spec.1 z v
  have hformula (z : TangentBundle I B) (u w : V z.proj) :
      let horizontal : EB × R := H.lift (a.symm ⟨z.proj, u⟩) z.snd
      let vertical : EB × R := (L ⟨z.proj, u⟩ w).val
      (F ⟨z, u, w⟩ : TangentBundle J Z) = ⟨a.symm ⟨z.proj, u⟩, horizontal + vertical⟩ := by
    apply (hF z u w).trans
    exact Bundle.TotalSpace.ext rfl (heq_of_eq
      (congrArg (fun v : EB × R ↦
        (show EB × R from H.lift (a.symm ⟨z.proj, u⟩) z.snd) + v)
          (hL ⟨z.proj, u⟩ w).symm))
  have hzero (z : TangentBundle I B) :
      (F ⟨z, 0, 0⟩ : TangentBundle J Z) = smoothTangentMap j z := by
    refine (hformula z 0 0).trans ?_
    have hhorizontal := DFunLike.congr_fun (hH z.proj) z.snd
    change (H.lift (j z.proj) z.snd : EB × R) = mfderiv I J j z.proj z.snd at hhorizontal
    change _ = (⟨j z.proj, mfderiv I J j z.proj z.snd⟩ : TangentBundle J Z)
    apply Bundle.TotalSpace.ext
    · rfl
    · apply heq_of_eq
      change (H.lift (j z.proj) z.snd : EB × R) + (L ⟨z.proj, 0⟩ 0).val = _
      rw [map_zero, Submodule.coe_zero, add_zero]
      exact hhorizontal
  refine ⟨hzero, ?_⟩
  let prT : ContMDiffMap IT I (TangentBundle I B) B ∞ :=
    ⟨Bundle.TotalSpace.proj, (smoothTangentBundleProjection EB B).contMDiff⟩
  let Vt := (prT : TangentBundle I B → B) *ᵖ V
  let : ∀ z, NormedAddCommGroup (Vt z) :=
    fun z ↦ inferInstanceAs (NormedAddCommGroup (V z.proj))
  let : ∀ z, NormedSpace ℝ (Vt z) :=
    fun z ↦ inferInstanceAs (NormedSpace ℝ (V z.proj))
  let W := Vt ×ᵇ Vt
  let wNorm (z : TangentBundle I B) : NormedAddCommGroup (W z) :=
    inferInstanceAs (NormedAddCommGroup (V z.proj × V z.proj))
  let := wNorm
  let wSpace (z : TangentBundle I B) : NormedSpace ℝ (W z) :=
    inferInstanceAs (NormedSpace ℝ (V z.proj × V z.proj))
  let := wSpace
  let wTopology : TopologicalSpace (TotalSpace (R × R) W) :=
    inferInstanceAs (TopologicalSpace (TotalSpace (R × R) (Vt ×ᵇ Vt)))
  let := wTopology
  let wFiber : FiberBundle (R × R) W :=
    inferInstanceAs (FiberBundle (R × R) (Vt ×ᵇ Vt))
  let := wFiber
  let wVector : VectorBundle ℝ (R × R) W := by
    change VectorBundle ℝ (R × R) (Vt ×ᵇ Vt)
    infer_instance
  let := wVector
  let wSmooth : ContMDiffVectorBundle ∞ (R × R) W IT := by
    change ContMDiffVectorBundle ∞ (R × R) (Vt ×ᵇ Vt) IT
    infer_instance
  let := wSmooth
  let C := IT.prod 𝓘(ℝ, R × R)
  let fT := smoothTangentMap j
  let hfT := isImmersion_smoothTangentMap j hj
  let A : ContMDiffMap C JT (TotalSpace (R × R) W) (TangentBundle J Z) ∞ :=
    ⟨fun z ↦ (F z : TangentBundle J Z),
      contMDiff_tangentOpenDiffeomorphValue (E := EB) (F := EB × R) (K := R × R) _ F⟩
  have hDerivative :=
    @exists_bundle_normalDerivative (EB × EB) ((EB × R) × (EB × R)) (R × R)
      _ _ _ _ _ _ _ _ (TangentBundle I B) (TangentBundle J Z) _ _ _ _ _ _
      W wNorm wSpace wTopology wFiber wVector wSmooth fT hfT A hzero
  let := normalBundleFiberBundle j hj.isImmersion
  let := normalBundleVectorBundle j hj.isImmersion
  let := normalBundleContMDiffVectorBundle j hj.isImmersion
  let := normalBundleFiberBundle fT hfT
  let := normalBundleVectorBundle fT hfT
  let := normalBundleContMDiffVectorBundle fT hfT
  let ν := NormalBundle I J j
  let νT := NormalBundle IT JT fT
  let D := hDerivative.choose
  have hD := hDerivative.choose_spec.1
  have hDsmooth := hDerivative.choose_spec.2
  let p := tangentNormalProjection j hj
  let i := tangentNormalVerticalMap j hj
  have hcurve (z : TangentBundle I B) (v : W z) :
      ContMDiff 𝓘(ℝ, ℝ) JT ∞ (fun t : ℝ ↦ A ⟨z, t • v⟩) :=
    A.contMDiff.comp (contMDiff_bundle_fiber_ray W z v)
  -- The tangent projection of the actual curve is the original stereographic radial curve.
  have hfirst (z : TangentBundle I B) (u w : V z.proj) :
      p z (D z (u, w)) = e z.proj u := by
    let ρ : ℝ → TangentBundle J Z := fun t ↦ A ⟨z, t • (u, w)⟩
    let pr := smoothTangentBundleProjection (EB × R) Z
    have hρ0 : ρ 0 = fT z := by
      change (F ⟨z, (0 : ℝ) • u, (0 : ℝ) • w⟩ : TangentBundle J Z) = smoothTangentMap j z
      rw [zero_smul, zero_smul]
      exact hzero z
    have hproj : pr ∘ ρ = fun t : ℝ ↦ a.symm ⟨z.proj, t • u⟩ := by
      funext t
      exact congrArg (fun y : TangentBundle J Z ↦ y.proj) (hformula z (t • u) (t • w))
    have hp := tangentNormalProjection_curve j hj z ρ
      ((hcurve z (u, w)).mdifferentiable (by simp) 0) hρ0 1
    have hpc := congrArg (fun γ : ℝ → Z ↦
      (LinearMap.range (mfderiv I J j z.proj).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) J γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))) hproj
    exact (congrArg (p z) (hD z (u, w))).trans
      (hp.trans (hpc.trans (he.1 z.proj u).symm))
  -- A pure second-factor curve lies in one tangent fiber; adaptation fixes its base velocity.
  have hvertical (z : TangentBundle I B) (w : V z.proj) :
      D z (0, w) = i z (e z.proj w) := by
    let y := fT z
    let v : EB × R := (L ⟨z.proj, 0⟩ w).val
    let tangent : EB × R := y.snd
    have hfun : (fun t : ℝ ↦ A ⟨z, t • (0, w)⟩) =
        fun t : ℝ ↦ (⟨y.proj, tangent + t • v⟩ : TangentBundle J Z) := by
      funext t
      change (F ⟨z, t • (0 : V z.proj), t • w⟩ : TangentBundle J Z) =
        ⟨y.proj, tangent + t • v⟩
      rw [smul_zero, hformula]
      apply Bundle.TotalSpace.ext
      · rfl
      · apply heq_of_eq
        let horizontal : EB × R := H.lift (j z.proj) z.snd
        let vertical : EB × R := (L ⟨z.proj, 0⟩ (t • w)).val
        change horizontal + vertical = tangent + t • v
        have hh := DFunLike.congr_fun (hH z.proj) z.snd
        change horizontal = tangent at hh
        apply congrArg₂ (fun (v w : EB × R) ↦ v + w) hh
        change (L ⟨z.proj, 0⟩ (t • w)).val = t • v
        rw [map_smul]
        rfl
    have heL : e z.proj w =
        (LinearMap.range (mfderiv I J j z.proj).toLinearMap).mkQ v := by
      have hd := hL ⟨z.proj, 0⟩ w
      have hc : (fun t : ℝ ↦ a.symm ⟨z.proj, (0 : V z.proj) + t • w⟩) =
          (fun t : ℝ ↦ a.symm ⟨z.proj, t • w⟩) := by
        funext t
        exact congrArg (fun u : V z.proj ↦ a.symm ⟨z.proj, u⟩) (zero_add (t • w))
      have hdc := congrArg (fun γ : ℝ → Z ↦
        mfderiv 𝓘(ℝ, ℝ) J γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) hc
      exact (he.1 z.proj w).trans
        (congrArg (LinearMap.range (mfderiv I J j z.proj).toLinearMap).mkQ (hd.trans hdc).symm)
    have hquot := congrArg (fun γ : ℝ → TangentBundle J Z ↦
      (LinearMap.range (mfderiv IT JT fT z).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, ℝ) JT γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))) hfun
    exact (hD z (0, w)).trans (hquot.trans
      ((tangentNormalQuotient_affineFiberCurve j hj z v).trans (congrArg (i z) heL.symm)))
  -- Use the same original base-normal isomorphism on both factors, in its pulled native atlas.
  let assembly (z : TangentBundle I B) : (ν z.proj × ν z.proj) →L[ℝ] νT z :=
    (D z).comp (((e z.proj).symm.prodCongr (e z.proj).symm).toContinuousLinearMap)
  have hpair := contMDiff_double_pullbackBundleMap ν V prT (fun b ↦ (e b).symm) he.2.2
  have hassembly := hDsmooth.comp hpair
  have hproject (z : TangentBundle I B) (v : ν z.proj × ν z.proj) :
      tangentNormalProjection j hj z (assembly z v) = v.1 := by
    change p z (D z ((e z.proj).symm v.1, (e z.proj).symm v.2)) = v.1
    exact (hfirst z ((e z.proj).symm v.1) ((e z.proj).symm v.2)).trans
      ((e z.proj).apply_symm_apply v.1)
  have hinclude (z : TangentBundle I B) (v : ν z.proj) :
      assembly z (0, v) = tangentNormalVerticalMap j hj z v := by
    change D z ((e z.proj).symm 0, (e z.proj).symm v) = i z v
    have hzero := congrArg (fun x : V z.proj ↦ D z (x, (e z.proj).symm v))
      ((e z.proj).symm.map_zero)
    exact hzero.trans ((hvertical z ((e z.proj).symm v)).trans
      (congrArg (i z) ((e z.proj).apply_symm_apply v)))
  let result := exists_tangentNormalSplitting_of_assembly j hj assembly hassembly hproject hinclude
  let K := result.choose
  have hK := result.choose_spec
  refine ⟨K, ?_⟩
  intro z u w
  have hvalues : ((e z.proj).symm (e z.proj u), (e z.proj).symm (e z.proj w)) = (u, w) :=
    Prod.ext ((e z.proj).symm_apply_apply u) ((e z.proj).symm_apply_apply w)
  exact (hK z (e z.proj u, e z.proj w)).trans
    ((congrArg (D z) hvalues).trans (hD z (u, w)))

end AtiyahSinger
