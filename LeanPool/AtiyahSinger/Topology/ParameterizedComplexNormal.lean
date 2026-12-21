/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ZeroVelocityNormalPullback
public import LeanPool.AtiyahSinger.Topology.ComplexificationBundle

import LeanPool.AtiyahSinger.Geometry.BundleTransportCoordinates

/-!
# The complex normal bundle of a parameterized tangent embedding

Public module ID: M1985.

Pull the original real normal bundle of the parameter embedding back to the
vertical tangent cylinder and complexify it with the prescribed real/imaginary
order. The zero-velocity normal comparison and a normalized tangent splitting
identify its actual total space with the normal bundle of the vertical tangent
cylinder. Both directions use the native bundle and pullback topologies.

This constructs the fixed complex family used by the moving-embedding Thom
comparison in SG III.13; it does not posit a compatible family of splittings.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold Topology
open scoped ContDiff TensorProduct

attribute [local instance] productFullChartedSpace product_full_isManifold
  tangentBundleFullChartedSpace tangentBundle_full_isManifold normalBundleTopology

/-- Forget the tangent vector while retaining the original parameter and base point. -/
def parameterTangentProjection (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    ContMDiffMap 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × E)
      (ℝ × TangentBundle 𝓘(ℝ, E) M) (ℝ × M) ∞ :=
  ⟨fun p ↦ (p.1, p.2.proj), by
    simpa only [modelWithCornersSelf_prod] using!
      ((contMDiff_id (I := 𝓘(ℝ, ℝ)) (M := ℝ)).prodMap
        (smoothTangentBundleProjection E M).contMDiff)⟩

private theorem contMDiff_bundleEquiv_inverse
    {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W D : M → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)] [∀ x, TopologicalSpace (D x)]
    [TopologicalSpace (TotalSpace F W)] [TopologicalSpace (TotalSpace G D)]
    [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    [FiberBundle G D] [VectorBundle ℝ G D] [ContMDiffVectorBundle ∞ G D 𝓘(ℝ, E)]
    (d : ∀ x, W x ≃L[ℝ] D x)
    (hforward : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, d z.proj z.snd⟩ : TotalSpace G D))) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace G D ↦ (⟨z.proj, (d z.proj).symm z.snd⟩ : TotalSpace F W)) := by
  let f (x : M) := (d x).toContinuousLinearMap
  let g (x : M) := (d x).symm.toContinuousLinearMap
  have hcomp : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, g z.proj (f z.proj z.snd)⟩ : TotalSpace F W)) :=
    contMDiff_id.congr fun z ↦
      congrArg (TotalSpace.mk z.proj) ((d z.proj).symm_apply_apply z.snd)
  exact contMDiff_bundleMap_of_comp_surjective (F := F) (G := G) (H := F)
    f g hforward (fun x ↦ (d x).surjective) hcomp

private theorem exists_complexification_homeomorph_of_smooth_double
    {E F G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace E B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W V : B → Type*}
    [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)] [∀ b, TopologicalSpace (W b)]
    [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]
    [addV : ∀ b, AddCommGroup (V b)] [moduleV : ∀ b, Module ℝ (V b)]
    [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F W)] [TopologicalSpace (TotalSpace G V)]
    [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    [FiberBundle G V] [vectorV : VectorBundle ℝ G V]
    [smoothV : ContMDiffVectorBundle ∞ G V 𝓘(ℝ, E)]
    (d : ∀ b, W b ≃L[ℝ] (V b × V b))
    (hforward : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G × G)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, d z.proj z.snd⟩ : TotalSpace (G × G) (V ×ᵇ V)))) :
    letI := ComplexBundle.complexificationTopology G V
    ComplexBundle.IsFiniteRank (fun b ↦ ℂ ⊗[ℝ] V b) ∧
      ∃ q : TotalSpace Unit (fun b ↦ ℂ ⊗[ℝ] V b) ≃ₜ TotalSpace F W,
        ∀ b v, q ⟨b, v⟩ = ⟨b, (d b).symm (complexificationReIm (V b) v)⟩ := by
  let := ComplexBundle.complexificationTopology G V
  have hinverse := contMDiff_bundleEquiv_inverse (E := E) (F := F) (G := G × G) d hforward
  let q : TotalSpace F W ≃ₜ TotalSpace (G × G) (V ×ᵇ V) := {
    toFun z := ⟨z.proj, d z.proj z.snd⟩
    invFun z := ⟨z.proj, (d z.proj).symm z.snd⟩
    left_inv z := congrArg (TotalSpace.mk z.proj) ((d z.proj).symm_apply_apply z.snd)
    right_inv z := congrArg (TotalSpace.mk z.proj) ((d z.proj).apply_symm_apply z.snd)
    continuous_toFun := hforward.continuous
    continuous_invFun := hinverse.continuous }
  exact ⟨ComplexBundle.isFiniteRank_complexification G V,
    (ComplexBundle.complexificationDoubleTotalHomeomorph G V).trans q.symm, fun _ _ ↦ rfl⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  (β : ContMDiffMap 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) (ℝ × M) (ℝ × N) ∞)
  (hβ : IsSmoothEmbedding 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) ∞ β)
  (H : ContMDiffMap 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F))
    (ℝ × TangentBundle 𝓘(ℝ, E) M) (ℝ × TangentBundle 𝓘(ℝ, F) N) ∞)
  (hH : IsImmersion 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) ∞ H)

local notation "P" => ℝ × TangentBundle 𝓘(ℝ, E) M
local notation "A" => ℝ × (E × E)
local notation "Vβ" => NormalModel (ℝ × E) (ℝ × F)
local notation "VTβ" => NormalModel ((ℝ × E) × (ℝ × E)) ((ℝ × F) × (ℝ × F))
local notation "VH" => NormalModel (ℝ × (E × E)) (ℝ × (F × F))
local notation "νβ" => NormalBundle 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β
local notation "νTβ" => NormalBundle 𝓘(ℝ, (ℝ × E) × (ℝ × E))
  𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β)
local notation "νH" => NormalBundle 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) H
local notation "ψ" => parameterTangentProjection E M
local notation "jM" => zeroVelocityInclusion E M
local notation "V" => ((ψ : P → ℝ × M) *ᵖ νβ)


private theorem contMDiff_parameterizedNormalLift
    (eZ : ∀ p : P, νH p ≃L[ℝ] νTβ (jM p))
    (heZ :
      letI := normalBundleFiberBundle H hH
      letI := normalBundleVectorBundle H hH
      letI := normalBundleContMDiffVectorBundle H hH
      letI := normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      letI := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      letI := normalBundleContMDiffVectorBundle
        (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH)) (𝓘(ℝ, A).prod 𝓘(ℝ, VTβ)) ∞
        (fun z : TotalSpace VH νH ↦
          (⟨z.proj, eZ z.proj z.snd⟩ : TotalSpace VTβ ((jM : _ → _) *ᵖ νTβ)))) :
    letI := normalBundleFiberBundle H hH
    letI := normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH))
      (𝓘(ℝ, (ℝ × E) × (ℝ × E)).prod 𝓘(ℝ, VTβ)) ∞
      (fun z : TotalSpace VH νH ↦ (⟨jM z.proj, eZ z.proj z.snd⟩ : TotalSpace VTβ νTβ)) := by
  classical
  let := normalBundleFiberBundle β hβ.isImmersion
  let := normalBundleVectorBundle β hβ.isImmersion
  let := normalBundleContMDiffVectorBundle β hβ.isImmersion
  let := normalBundleFiberBundle H hH
  let := normalBundleVectorBundle H hH
  let := normalBundleContMDiffVectorBundle H hH
  let nativeAtlas :=
    normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := nativeAtlas
  let := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let Z (z : TotalSpace VH νH) : TotalSpace VTβ ((jM : P → _) *ᵖ νTβ) :=
    ⟨z.proj, eZ z.proj z.snd⟩
  have hproj : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH)) 𝓘(ℝ, A) ∞ (π VH νH) :=
    Bundle.contMDiff_proj νH
  have hLift : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH))
      (𝓘(ℝ, (ℝ × E) × (ℝ × E)).prod 𝓘(ℝ, VTβ)) ∞
      (Pullback.lift (jM : P → _) ∘ Z) := (@contMDiff_pullbackLift_iff
    P (TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × M)) (TotalSpace VH νH)
    A ((ℝ × E) × (ℝ × E)) (A × VH) (ModelProd A VH) VTβ
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (𝓘(ℝ, A).prod 𝓘(ℝ, VH))
    νTβ _ _ _ nativeAtlas jM Z hproj).mp heZ
  exact hLift

private theorem contMDiff_parameterizedNormalTransport
    (eZ : ∀ p : P, νH p ≃L[ℝ] νTβ (jM p))
    (heZ :
      letI := normalBundleFiberBundle H hH
      letI := normalBundleVectorBundle H hH
      letI := normalBundleContMDiffVectorBundle H hH
      letI := normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      letI := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      letI := normalBundleContMDiffVectorBundle
        (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH)) (𝓘(ℝ, A).prod 𝓘(ℝ, VTβ)) ∞
        (fun z : TotalSpace VH νH ↦
          (⟨z.proj, eZ z.proj z.snd⟩ : TotalSpace VTβ ((jM : _ → _) *ᵖ νTβ))))
    (Sβ : TangentNormalSplitting β hβ) :
    letI := normalBundleFiberBundle β hβ.isImmersion
    letI := normalBundleFiberBundle H hH
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH)) (𝓘(ℝ, A).prod 𝓘(ℝ, Vβ × Vβ)) ∞
      (fun z : TotalSpace VH νH ↦ (⟨z.proj, Sβ.equiv (jM z.proj) (eZ z.proj z.snd)⟩ :
        TotalSpace (Vβ × Vβ) (V ×ᵇ V))) := by
  classical
  let := normalBundleFiberBundle β hβ.isImmersion
  let := normalBundleVectorBundle β hβ.isImmersion
  let := normalBundleContMDiffVectorBundle β hβ.isImmersion
  let := normalBundleFiberBundle H hH
  let := normalBundleVectorBundle H hH
  let := normalBundleContMDiffVectorBundle H hH
  let nativeAtlas :=
    normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := nativeAtlas
  let := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  have hLift := contMDiff_parameterizedNormalLift β hβ H hH eZ heZ
  have hSplit := Sβ.contMDiff_toFun.comp hLift
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  exact ⟨Bundle.contMDiffAt_proj νH, (Bundle.contMDiffAt_totalSpace_iff.mp (hSplit z)).2⟩

/-- The fixed complex normal family has the exact ordered total-space identification. -/
theorem exists_parameterizedComplexNormal_homeomorph
    (eZ : ∀ p : P, νH p ≃L[ℝ] νTβ (jM p))
    (heZ :
      letI := normalBundleFiberBundle H hH
      letI := normalBundleVectorBundle H hH
      letI := normalBundleContMDiffVectorBundle H hH
      letI := normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      letI := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      letI := normalBundleContMDiffVectorBundle
        (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
      ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, VH)) (𝓘(ℝ, A).prod 𝓘(ℝ, VTβ)) ∞
        (fun z : TotalSpace VH νH ↦
          (⟨z.proj, eZ z.proj z.snd⟩ : TotalSpace VTβ ((jM : _ → _) *ᵖ νTβ))))
    (Sβ : TangentNormalSplitting β hβ) :
    letI vAdd : ∀ p : P, AddCommGroup (V p) :=
      fun p ↦ by change AddCommGroup (νβ (ψ p)); infer_instance
    letI vModule : ∀ p : P, Module ℝ (V p) :=
      fun p ↦ by change Module ℝ (νβ (ψ p)); infer_instance
    let C : P → Type _ := fun p ↦ ℂ ⊗[ℝ] V p
    letI tC : TopologicalSpace (TotalSpace Unit C) :=
      @ComplexBundle.complexificationTopology P Vβ V vAdd vModule _
    let r (p : P) : C p ≃ₗ[ℝ] (V p × V p) :=
      @complexificationReIm (V p) (vAdd p) (vModule p)
    letI cAdd : ∀ p : P, AddCommGroup (C p) := fun p ↦ by
      letI := vAdd p
      letI := vModule p
      change AddCommGroup (ℂ ⊗[ℝ] V p)
      infer_instance
    letI cModule : ∀ p : P, Module ℂ (C p) := fun p ↦ by
      letI := vAdd p
      letI := vModule p
      change Module ℂ (ℂ ⊗[ℝ] V p)
      infer_instance
    @ComplexBundle.IsFiniteRank P _ C cAdd cModule tC ∧
      ∃ q : @Homeomorph (TotalSpace Unit C) (TotalSpace VH νH) tC inferInstance,
        ∀ (p : P) (v : C p), q ⟨p, v⟩ = ⟨p, (eZ p).symm
          ((Sβ.equiv (jM p)).symm (r p v))⟩ := by
  classical
  let := normalBundleFiberBundle β hβ.isImmersion
  let := normalBundleVectorBundle β hβ.isImmersion
  let := normalBundleContMDiffVectorBundle β hβ.isImmersion
  let := normalBundleFiberBundle H hH
  let := normalBundleVectorBundle H hH
  let := normalBundleContMDiffVectorBundle H hH
  let nativeAtlas :=
    normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := nativeAtlas
  let := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let normalAdd (p : ℝ × M) : AddCommGroup (νβ p) := inferInstance
  let normalModule (p : ℝ × M) : Module ℝ (νβ p) := inferInstance
  let vAdd (p : P) : AddCommGroup (V p) := normalAdd (ψ p)
  let vModule (p : P) : Module ℝ (V p) := normalModule (ψ p)
  let := vAdd
  let := vModule
  let (p : P) : IsTopologicalAddGroup (V p) :=
    inferInstanceAs (IsTopologicalAddGroup (νβ (ψ p)))
  let (p : P) : ContinuousSMul ℝ (V p) := inferInstanceAs (ContinuousSMul ℝ (νβ (ψ p)))
  let vectorV : VectorBundle ℝ Vβ V := VectorBundle.pullback (𝕜 := ℝ) (F := Vβ) (E := νβ) ψ
  let := vectorV
  let smoothV : ContMDiffVectorBundle ∞ Vβ V 𝓘(ℝ, A) :=
    ContMDiffVectorBundle.pullback Vβ νβ 𝓘(ℝ, A) ψ
  let := @ComplexBundle.complexificationTopology P Vβ V vAdd vModule _
  let d (p : P) : νH p ≃L[ℝ] (V p × V p) := (eZ p).trans (Sβ.equiv (jM p))
  have hforward := contMDiff_parameterizedNormalTransport β hβ H hH eZ heZ Sβ
  exact exists_complexification_homeomorph_of_smooth_double
    (E := A) (F := VH) (G := Vβ) (W := νH) («V» := V)
    (addV := vAdd) (moduleV := vModule) (vectorV := vectorV) (smoothV := smoothV) d hforward

end AtiyahSinger
