/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ParameterizedNormalBundle
public import LeanPool.AtiyahSinger.Geometry.TangentNormalPullback
public import LeanPool.AtiyahSinger.Geometry.ZeroVelocityNormalPullback

import LeanPool.AtiyahSinger.Geometry.BundleTransportCoordinates

/-!
# The ordered tangent-normal splitting on a parameter slice

Public module ID: M1341.

Restrict the actual tangent-normal splitting of a parameter embedding through
the zero-time-velocity normal comparison. On a fixed time slice, its ordered
factors agree with the genuine canonical tangent-normal sequence of the slice
embedding. The equality of tangent slice inclusions and zero-velocity inclusions
is proved before any quotient or fiber transport is used.

This is the same-witness endpoint comparison in SG III.13 isotopy invariance.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold Topology
open scoped ContDiff

attribute [local instance] productFullChartedSpace product_full_isManifold
  tangentBundleFullChartedSpace tangentBundle_full_isManifold normalBundleTopology

private theorem mfderiv_parameterSlice {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (t : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (smoothParameterSlice E M t) x =
      ContinuousLinearMap.inr ℝ ℝ E := by
  have h := mfderiv_prodMk (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, E))
    (f := fun _ : M ↦ t) (g := id) (x := x) mdifferentiableAt_const mdifferentiableAt_id
  rw [mfderiv_const, mfderiv_id] at h
  simpa only [modelWithCornersSelf_prod] using! h

private theorem tangentMap_parameterSlice (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (t : ℝ) :
    smoothTangentMap (smoothParameterSlice E M t) =
      (zeroVelocityInclusion E M).comp
        (smoothParameterSlice (E × E) (TangentBundle 𝓘(ℝ, E) M) t) := by
  apply ContMDiffMap.ext
  intro z
  have hi : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (smoothParameterSlice E M t) z.proj =
      ContinuousLinearMap.inr ℝ ℝ E := mfderiv_parameterSlice t z.proj
  change (⟨(t, z.proj), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E)
    (smoothParameterSlice E M t) z.proj z.snd⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × M)) =
      ⟨(t, z.proj), (0, z.snd)⟩
  rw [hi]
  rfl

private theorem mfderiv_tangentMap_parameterSlice {F N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (t : ℝ) (z : TangentBundle 𝓘(ℝ, F) N) (v : F × F) :
    mfderiv 𝓘(ℝ, F × F) 𝓘(ℝ, (ℝ × F) × (ℝ × F))
      (smoothTangentMap (smoothParameterSlice F N t)) z v =
    mfderiv 𝓘(ℝ, ℝ × (F × F)) 𝓘(ℝ, (ℝ × F) × (ℝ × F))
      (zeroVelocityInclusion F N) (t, z) (0, v) := by
  let s := smoothParameterSlice (F × F) (TangentBundle 𝓘(ℝ, F) N) t
  let j := zeroVelocityInclusion F N
  have h := mfderiv_comp z (j.contMDiff.mdifferentiable (by simp) (s z))
    (s.contMDiff.mdifferentiable (by simp) z)
  have hfun : (j : ℝ × TangentBundle 𝓘(ℝ, F) N → _) ∘ s =
      (smoothTangentMap (smoothParameterSlice F N t) : TangentBundle 𝓘(ℝ, F) N → _) := by
    funext y
    exact congrArg (fun k ↦ k y) (tangentMap_parameterSlice F N t).symm
  rw [hfun, mfderiv_parameterSlice] at h
  exact congrArg (fun L : (F × F) →L[ℝ] ((ℝ × F) × (ℝ × F)) ↦ L v) h

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
  (β : ContMDiffMap 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) (ℝ × M) (ℝ × N) ∞)
  (H : ContMDiffMap 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F))
    (ℝ × TangentBundle 𝓘(ℝ, E) M) (ℝ × TangentBundle 𝓘(ℝ, F) N) ∞)
  (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
  (hβ : IsSmoothEmbedding 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) ∞ β)
  (hH : IsImmersion 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) ∞ H)

local notation "TM" => TangentBundle 𝓘(ℝ, E) M
local notation "TN" => TangentBundle 𝓘(ℝ, F) N
local notation "TP" => TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × M)
local notation "νf" => NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
local notation "νβ" => NormalBundle 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β
local notation "νTf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) (smoothTangentMap f)
local notation "νTβ" => NormalBundle 𝓘(ℝ, (ℝ × E) × (ℝ × E))
  𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β)
local notation "νH" => NormalBundle 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) H
local notation "Vf" => NormalModel E F
local notation "Vβ" => NormalModel (ℝ × E) (ℝ × F)
local notation "VTf" => NormalModel (E × E) (F × F)
local notation "VTβ" => NormalModel ((ℝ × E) × (ℝ × E)) ((ℝ × F) × (ℝ × F))
local notation "VH" => NormalModel (ℝ × (E × E)) (ℝ × (F × F))
local notation "jM" => zeroVelocityInclusion E M
local notation "jN" => zeroVelocityInclusion F N

variable
  (t : ℝ) (hβslice : ∀ x : M, β (t, x) = (t, f x))
  (hHslice : ∀ z : TangentBundle 𝓘(ℝ, E) M, H (t, z) = (t, smoothTangentMap f z))

variable
  (e : ∀ x, (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) x
    ≃L[ℝ] (NormalBundle 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β) (t, x))
  (eH : ∀ z : (TangentBundle 𝓘(ℝ, E) M), (NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) (smoothTangentMap
    f)) z
    ≃L[ℝ] (NormalBundle 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) H) (t, z))
  (eZ : ∀ p : ℝ × (TangentBundle 𝓘(ℝ, E) M), (NormalBundle 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) H) p
    ≃L[ℝ] (NormalBundle 𝓘(ℝ, (ℝ × E) × (ℝ × E)) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β))
      ((zeroVelocityInclusion E M) p))

variable
  (he : ∀ (x : M) (v : F),
    e x ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β (t, x)).toLinearMap).mkQ
        (0, v))

variable
  (heH : ∀ (z : (TangentBundle 𝓘(ℝ, E) M)) (v : F × F),
    eH z ((LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F)
      (smoothTangentMap f) z).toLinearMap).mkQ v) =
        (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F))
          H (t, z)).toLinearMap).mkQ (0, v))

variable
  (heZ : ∀ (p : ℝ × (TangentBundle 𝓘(ℝ, E) M)) (v : ℝ × (F × F)),
    eZ p ((LinearMap.range (mfderiv 𝓘(ℝ, ℝ × (E × E))
      𝓘(ℝ, ℝ × (F × F)) H p).toLinearMap).mkQ v) =
        (LinearMap.range (mfderiv 𝓘(ℝ, (ℝ × E) × (ℝ × E))
          𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β) ((zeroVelocityInclusion E M)
            p)).toLinearMap).mkQ
            (mfderiv 𝓘(ℝ, ℝ × (F × F)) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) (zeroVelocityInclusion F N) (H p) v))

variable
  (heis :
    letI := normalBundleFiberBundle f hf.isImmersion
    letI := normalBundleVectorBundle f hf.isImmersion
    letI := normalBundleContMDiffVectorBundle f hf.isImmersion
    letI := normalBundleFiberBundle β hβ.isImmersion
    letI := normalBundleVectorBundle β hβ.isImmersion
    letI := normalBundleContMDiffVectorBundle β hβ.isImmersion
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, (NormalModel (ℝ × E) (ℝ × F)))) (𝓘(ℝ, E).prod 𝓘(ℝ, (NormalModel
      E F))) ∞
      (fun z : TotalSpace (NormalModel (ℝ × E) (ℝ × F)) ((smoothParameterSlice E M t : M → ℝ ×
        M) *ᵖ (NormalBundle 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β)) ↦
        (⟨z.proj, (e z.proj).symm z.snd⟩ : TotalSpace (NormalModel E F) (NormalBundle 𝓘(ℝ, E)
          𝓘(ℝ, F) f))))

variable
  (heHs :
    letI := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleVectorBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleContMDiffVectorBundle
      (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleFiberBundle H hH
    letI := normalBundleVectorBundle H hH
    letI := normalBundleContMDiffVectorBundle H hH
    ContMDiff (𝓘(ℝ, E × E).prod 𝓘(ℝ, (NormalModel (E × E) (F × F)))) (𝓘(ℝ, E × E).prod 𝓘(ℝ,
      (NormalModel (ℝ × (E × E)) (ℝ × (F × F))))) ∞
      (fun z : TotalSpace (NormalModel (E × E) (F × F)) (NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F)
        (smoothTangentMap f)) ↦ (⟨z.proj, eH z.proj z.snd⟩ :
        TotalSpace (NormalModel (ℝ × (E × E)) (ℝ × (F × F))) ((smoothParameterSlice (E × E)
          (TangentBundle 𝓘(ℝ, E) M) t : (TangentBundle 𝓘(ℝ, E) M) → ℝ × (TangentBundle 𝓘(ℝ, E)
          M)) *ᵖ (NormalBundle 𝓘(ℝ, ℝ × (E × E)) 𝓘(ℝ, ℝ × (F × F)) H)))))

variable
  (heZs :
    letI := normalBundleFiberBundle H hH
    letI := normalBundleVectorBundle H hH
    letI := normalBundleContMDiffVectorBundle H hH
    letI := normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
    letI := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
    letI := normalBundleContMDiffVectorBundle
      (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
    ContMDiff (𝓘(ℝ, ℝ × (E × E)).prod 𝓘(ℝ, (NormalModel (ℝ × (E × E)) (ℝ × (F × F)))))
      (𝓘(ℝ, ℝ × (E × E)).prod 𝓘(ℝ, (NormalModel ((ℝ × E) × (ℝ × E)) ((ℝ × F) × (ℝ × F))))) ∞
      (fun z : TotalSpace (NormalModel (ℝ × (E × E)) (ℝ × (F × F))) (NormalBundle 𝓘(ℝ, ℝ × (E ×
        E)) 𝓘(ℝ, ℝ × (F × F)) H) ↦ (⟨z.proj, eZ z.proj z.snd⟩ :
        TotalSpace (NormalModel ((ℝ × E) × (ℝ × E)) ((ℝ × F) × (ℝ × F)))
          (((zeroVelocityInclusion E M) : ℝ × (TangentBundle 𝓘(ℝ, E) M) → (TangentBundle 𝓘(ℝ, ℝ
          × E) (ℝ × M))) *ᵖ (NormalBundle 𝓘(ℝ, (ℝ × E) × (ℝ × E)) 𝓘(ℝ, (ℝ × F) × (ℝ × F))
          (smoothTangentMap β))))))

variable
  (Sβ : TangentNormalSplitting β hβ)

private theorem totalSpace_value_eq {X B : Type*} {V : Type*} {D : X → Type*}
    {p q : TotalSpace V D} (proj : X → B) (K : B → Type*)
    (value : ∀ x, D x → K (proj x)) (h : p = q) (hb : proj p.proj = proj q.proj) :
    (hb ▸ value p.proj p.snd) = value q.proj q.snd := by
  subst q
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include hHslice heH heZ in
private theorem exists_parameterSlice_tangentNormalComparison :
    let j := smoothParameterSlice F N t
    let Ti := smoothTangentMap (smoothParameterSlice E M t)
    ∃ eT : ∀ z : TM, νTf z ≃L[ℝ] νTβ (Ti z),
      (∀ (z : TM) (v : νTf z),
        (⟨Ti z, eT z v⟩ : TotalSpace VTβ νTβ) = ⟨jM (t, z), eZ (t, z) (eH z v)⟩) ∧
      (∀ (z : TM) (v : F × F),
        eT z ((LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F)
          (smoothTangentMap f) z).toLinearMap).mkQ v) =
        (LinearMap.range (mfderiv 𝓘(ℝ, (ℝ × E) × (ℝ × E))
          𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β) (Ti z)).toLinearMap).mkQ
            (mfderiv 𝓘(ℝ, F × F) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap j)
              (smoothTangentMap f z) v)) := by
  let i := smoothParameterSlice E M t
  let j := smoothParameterSlice F N t
  let Ti := smoothTangentMap i
  have hTi (z : TM) : Ti z = jM (t, z) :=
    congrArg (fun k ↦ k z) (tangentMap_parameterSlice E M t)
  -- Equality transport only reindexes the original quotient fiber; it fixes representatives.
  let transport (a b : TP) (h : a = b) : νTβ a ≃L[ℝ] νTβ b := by
    subst b
    exact ContinuousLinearEquiv.refl ℝ (νTβ a)
  have htransport (a b : TP) (h : a = b) (v : νTβ a) : HEq (transport a b h v) v := by
    subst b
    rfl
  have htransport_mk (a b : TP) (h : a = b) (v : (ℝ × F) × (ℝ × F)) :
      transport a b h ((LinearMap.range (mfderiv 𝓘(ℝ, (ℝ × E) × (ℝ × E))
        𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β) a).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, (ℝ × E) × (ℝ × E))
        𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β) b).toLinearMap).mkQ v := by
    subst b
    rfl
  let eT (z : TM) : νTf z ≃L[ℝ] νTβ (Ti z) :=
    ((eH z).trans (eZ (t, z))).trans (transport _ _ (hTi z).symm)
  have heT (z : TM) (v : νTf z) :
      (⟨Ti z, eT z v⟩ : TotalSpace VTβ νTβ) = ⟨jM (t, z), eZ (t, z) (eH z v)⟩ :=
    TotalSpace.ext (hTi z) (htransport _ _ (hTi z).symm _)
  have hTJ (z : TM) (v : F × F) :
      mfderiv 𝓘(ℝ, F × F) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap j)
        (smoothTangentMap f z) v =
      mfderiv 𝓘(ℝ, ℝ × (F × F)) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) jN
        (H (t, z)) (0, v) := by
    rw [hHslice]
    exact mfderiv_tangentMap_parameterSlice t (smoothTangentMap f z) v
  have heTmk (z : TM) (v : F × F) :
      eT z ((LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F)
        (smoothTangentMap f) z).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, (ℝ × E) × (ℝ × E))
        𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β) (Ti z)).toLinearMap).mkQ
          (mfderiv 𝓘(ℝ, F × F) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap j)
            (smoothTangentMap f z) v) := by
    let project (a : TP) := (LinearMap.range (mfderiv 𝓘(ℝ, (ℝ × E) × (ℝ × E))
      𝓘(ℝ, (ℝ × F) × (ℝ × F)) (smoothTangentMap β) a).toLinearMap).mkQ
    let w := mfderiv 𝓘(ℝ, ℝ × (F × F)) 𝓘(ℝ, (ℝ × F) × (ℝ × F)) jN
      (H (t, z)) (0, v)
    have h₁ := congrArg (fun u ↦ transport _ _ (hTi z).symm (eZ (t, z) u)) (heH z v)
    have h₂ := congrArg (transport _ _ (hTi z).symm) (heZ (t, z) (0, v))
    have h₃ := htransport_mk (jM (t, z)) (Ti z) (hTi z).symm w
    have hchain : _ = project (Ti z) w := h₁.trans (h₂.trans h₃)
    have hmapped := congrArg (project (Ti z)) (hTJ z v).symm
    simpa only [eT, ContinuousLinearEquiv.trans_apply] using hchain.trans hmapped
  exact ⟨eT, heT, heTmk⟩

include heHs heZs in
private theorem contMDiff_parameterSlice_tangentNormalComparison
    (eT : ∀ z : TM, νTf z ≃L[ℝ] νTβ (smoothTangentMap (smoothParameterSlice E M t) z))
    (heT : ∀ (z : TM) (v : νTf z),
      (⟨smoothTangentMap (smoothParameterSlice E M t) z, eT z v⟩ : TotalSpace VTβ νTβ) =
        ⟨jM (t, z), eZ (t, z) (eH z v)⟩) :
    letI := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
    ContMDiff (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf)) (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTβ)) ∞
      (fun z : TotalSpace VTf νTf ↦ (⟨z.proj, eT z.proj z.snd⟩ :
        TotalSpace VTβ ((smoothTangentMap (smoothParameterSlice E M t) : TM → TP) *ᵖ νTβ))) := by
  classical
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let := normalBundleContMDiffVectorBundle f hf.isImmersion
  let := normalBundleFiberBundle β hβ.isImmersion
  let := normalBundleVectorBundle β hβ.isImmersion
  let := normalBundleContMDiffVectorBundle β hβ.isImmersion
  let := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleVectorBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let cylinderTangentAtlas :=
    normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := cylinderTangentAtlas
  let := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleFiberBundle H hH
  let := normalBundleVectorBundle H hH
  let := normalBundleContMDiffVectorBundle H hH
  have hproj : ContMDiff (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf)) 𝓘(ℝ, E × E) ∞
      (π VTf νTf) := Bundle.contMDiff_proj νTf
  let slice := smoothParameterSlice (E × E) TM t
  let liftH (z : TotalSpace VTf νTf) : TotalSpace VH ((slice : TM → ℝ × TM) *ᵖ νH) :=
    ⟨z.proj, eH z.proj z.snd⟩
  have hL := (contMDiff_pullbackLift_iff slice liftH hproj).mp heHs
  let Ti := smoothTangentMap (smoothParameterSlice E M t)
  let liftZ (z : TotalSpace VTf νTf) : TotalSpace VTβ ((jM : ℝ × TM → TP) *ᵖ νTβ) :=
    ⟨(t, z.proj), eZ (t, z.proj) (eH z.proj z.snd)⟩
  let liftT (z : TotalSpace VTf νTf) : TotalSpace VTβ ((Ti : TM → TP) *ᵖ νTβ) :=
    ⟨z.proj, eT z.proj z.snd⟩
  exact @contMDiff_pullback_of_lift_eq (ℝ × TM) TM TP (TotalSpace VTf νTf)
    (ℝ × (E × E)) (E × E) ((ℝ × E) × (ℝ × E)) ((E × E) × VTf)
    (ModelProd (E × E) VTf) VTβ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf)) νTβ _ _ _ cylinderTangentAtlas
    jM Ti liftZ liftT (heZs.comp hL) hproj (fun z ↦ (heT z.proj z.snd).symm)

include hβslice hHslice he heH heZ heis heHs heZs

-- The two nested tangent bases and their actual quotient reindexing are compared together.
/-- The same cylinder comparisons induce a normalized tangent-normal splitting at a slice. -/
theorem exists_parameterSlice_tangentNormalSplitting :
    ∃ S : TangentNormalSplitting f hf, ∀ (z : TM) (v : νTf z),
      Sβ.equiv (jM (t, z)) (eZ (t, z) (eH z v)) =
        (e z.proj (S.equiv z v).1, e z.proj (S.equiv z v).2) := by
  classical
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let := normalBundleContMDiffVectorBundle f hf.isImmersion
  let := normalBundleFiberBundle β hβ.isImmersion
  let := normalBundleVectorBundle β hβ.isImmersion
  let := normalBundleContMDiffVectorBundle β hβ.isImmersion
  let := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleVectorBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let cylinderTangentAtlas :=
    normalBundleFiberBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := cylinderTangentAtlas
  let := normalBundleVectorBundle (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap β) (isImmersion_smoothTangentMap β hβ)
  let := normalBundleFiberBundle H hH
  let := normalBundleVectorBundle H hH
  let := normalBundleContMDiffVectorBundle H hH
  let i := smoothParameterSlice E M t
  let j := smoothParameterSlice F N t
  let Ti := smoothTangentMap i
  have comparison := exists_parameterSlice_tangentNormalComparison f β H t hHslice eH eZ heH heZ
  let eT := comparison.choose
  have heT := comparison.choose_spec.1
  have heTmk := comparison.choose_spec.2
  have hJ (y : N) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) j y =
      ContinuousLinearMap.inr ℝ ℝ F := mfderiv_parameterSlice t y
  have heTs := contMDiff_parameterSlice_tangentNormalComparison f β H hf hβ hH t eH eZ
    heHs heZs eT heT
  have heRep (x : M) (v : F) :
      e x ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β (i x)).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) j (f x) v) := by
    let project : (ℝ × F) → νβ (i x) :=
      (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × F) β (i x)).toLinearMap).mkQ
    have hvalue := congrArg (fun L : F →L[ℝ] (ℝ × F) ↦ L v) (hJ (f x))
    exact (he x v).trans (congrArg project hvalue.symm)
  have hcanonical := tangentNormalPullback_maps_commute f β i j hf hβ
    (fun x ↦ (hβslice x).symm) (fun x ↦ (e x).toContinuousLinearMap)
    (fun z ↦ (eT z).toContinuousLinearMap) heRep heTmk
  obtain ⟨S, hS⟩ := exists_tangentNormalSplitting_of_pullback f β i hf hβ e eT heis heTs
    hcanonical.1 hcanonical.2 Sβ
  refine ⟨S, ?_⟩
  intro z v
  have hleft : Sβ.equiv (Ti z) (eT z v) =
      Sβ.equiv (jM (t, z)) (eZ (t, z) (eH z v)) :=
    totalSpace_value_eq (fun q : TP ↦ q.proj) (νβ ×ᵇ νβ)
      (fun q u ↦ Sβ.equiv q u) (heT z v) rfl
  let coordinates := (e z.proj).prodCongr (e z.proj)
  have hcoordinates : S.equiv z v = coordinates.symm (Sβ.equiv (Ti z) (eT z v)) := hS z v
  exact hleft.symm.trans
    ((coordinates.apply_symm_apply _).symm.trans (congrArg coordinates hcoordinates).symm)

end AtiyahSinger
