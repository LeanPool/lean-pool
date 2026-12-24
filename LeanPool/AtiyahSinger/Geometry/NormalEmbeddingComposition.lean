/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.NormalBundle
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleQuotientDescent

/-!
# The actual normal sequence of successive smooth embeddings

Public module ID: M1309.

For the specified smooth immersions, the derivative of the second map induces
an injection of the first normal into the composite normal. The original
quotient to the second normal gives its cokernel. A smooth splitting of the
second normal quotient produces a splitting of this short exact sequence,
with the first normal preceding the pulled-back second normal.

All fibers are the original derivative cokernels and all smoothness statements
use their selected quotient atlases. The resulting real splitting is the input
to complexification in the tangent pushforward composition law. Sources:
SG III.12 and Karoubi IV.5.19--5.22; the actual quotient and splitting formulas
are the required geometric supplement to those composition arguments.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Set Topology
open scoped ContDiff

attribute [local instance] normalBundleTopology


variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]
  (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
  (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
  (hf : IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
  (hg : IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
  (hgf : IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g.comp f))

local notation "νf" => NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
local notation "νg" => NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g
local notation "νgf" => NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f)
local notation "νgP" => ((f : M → N) *ᵖ νg)
local notation "Vf" => NormalModel E F
local notation "Vg" => NormalModel F G
local notation "Vgf" => NormalModel E G

/-- The original normal short exact sequence with a smooth, ordered, normalized splitting. -/
structure NormalEmbeddingCompositionSplitting where
  /-- The map induced by the actual derivative of g. -/
  injection : ∀ x, νf x →L[ℝ] νgf x
  /-- The original quotient to the pulled-back second normal. -/
  projection : ∀ x, νgf x →L[ℝ] νg (f x)
  /-- The ordered comparison with first normal followed by the pulled-back second normal. -/
  equiv : ∀ x, νgf x ≃L[ℝ] (νf x × νg (f x))
  /-- The injection retains the actual tangent representative. -/
  injection_apply : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, F) (f x)),
    injection x ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) x).toLinearMap).mkQ
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g (f x) v)
  /-- The projection retains the same tangent vector in the second quotient. -/
  projection_apply : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, G) (g (f x))),
    projection x
        ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) x).toLinearMap).mkQ v) =
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g (f x)).toLinearMap).mkQ v
  /-- Both end maps and exactness are those of the specified quotient sequence. -/
  exact : ∀ x, Function.Injective (injection x) ∧ Function.Surjective (projection x) ∧
    LinearMap.range (injection x).toLinearMap = LinearMap.ker (projection x).toLinearMap
  /-- The injection is smooth in the original normal atlases. -/
  contMDiff_injection :
    letI := normalBundleFiberBundle f hf
    letI := normalBundleVectorBundle f hf
    letI := normalBundleContMDiffVectorBundle f hf
    letI := normalBundleFiberBundle g hg
    letI := normalBundleVectorBundle g hg
    letI := normalBundleContMDiffVectorBundle g hg
    letI := normalBundleFiberBundle (g.comp f) hgf
    letI := normalBundleVectorBundle (g.comp f) hgf
    letI := normalBundleContMDiffVectorBundle (g.comp f) hgf
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vf))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf)) ∞
      (fun z : TotalSpace Vf νf ↦
        (⟨z.proj, injection z.proj z.snd⟩ : TotalSpace Vgf νgf))
  /-- The projection is smooth in the original quotient and pullback atlases. -/
  contMDiff_projection :
    letI := normalBundleFiberBundle f hf
    letI := normalBundleVectorBundle f hf
    letI := normalBundleContMDiffVectorBundle f hf
    letI := normalBundleFiberBundle g hg
    letI := normalBundleVectorBundle g hg
    letI := normalBundleContMDiffVectorBundle g hg
    letI := normalBundleFiberBundle (g.comp f) hgf
    letI := normalBundleVectorBundle (g.comp f) hgf
    letI := normalBundleContMDiffVectorBundle (g.comp f) hgf
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vg)) ∞
      (fun z : TotalSpace Vgf νgf ↦
        (⟨z.proj, projection z.proj z.snd⟩ : TotalSpace Vg νgP))
  /-- The forward splitting is smooth on the actual normal total spaces. -/
  contMDiff_toFun :
    letI := normalBundleFiberBundle f hf
    letI := normalBundleVectorBundle f hf
    letI := normalBundleContMDiffVectorBundle f hf
    letI := normalBundleFiberBundle g hg
    letI := normalBundleVectorBundle g hg
    letI := normalBundleContMDiffVectorBundle g hg
    letI := normalBundleFiberBundle (g.comp f) hgf
    letI := normalBundleVectorBundle (g.comp f) hgf
    letI := normalBundleContMDiffVectorBundle (g.comp f) hgf
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf))
      (𝓘(ℝ, E).prod 𝓘(ℝ, (Vf × Vg))) ∞
      (fun z : TotalSpace Vgf νgf ↦
        (⟨z.proj, equiv z.proj z.snd⟩ : TotalSpace (Vf × Vg) (νf ×ᵇ νgP)))
  /-- The inverse splitting is smooth on those same total spaces. -/
  contMDiff_invFun :
    letI := normalBundleFiberBundle f hf
    letI := normalBundleVectorBundle f hf
    letI := normalBundleContMDiffVectorBundle f hf
    letI := normalBundleFiberBundle g hg
    letI := normalBundleVectorBundle g hg
    letI := normalBundleContMDiffVectorBundle g hg
    letI := normalBundleFiberBundle (g.comp f) hgf
    letI := normalBundleVectorBundle (g.comp f) hgf
    letI := normalBundleContMDiffVectorBundle (g.comp f) hgf
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, (Vf × Vg)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf)) ∞
      (fun z : TotalSpace (Vf × Vg) (νf ×ᵇ νgP) ↦
        (⟨z.proj, (equiv z.proj).symm z.snd⟩ : TotalSpace Vgf νgf))
  /-- The second coordinate is exactly the original normal projection. -/
  snd_equiv : ∀ (x : M) (v : νgf x), (equiv x v).2 = projection x v
  /-- The canonical injection occupies the first factor with positive sign. -/
  equiv_injection : ∀ (x : M) (v : νf x), equiv x (injection x v) = (v, 0)

private theorem composable_normal_quotient_maps
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : E →L[ℝ] F) (b : F →L[ℝ] G) (c : E →L[ℝ] G)
    (hchain : c = b.comp a) (hb : Function.Injective b) :
    let A := LinearMap.range a.toLinearMap
    let B := LinearMap.range b.toLinearMap
    let C := LinearMap.range c.toLinearMap
    ∃ (i : (F ⧸ A) →L[ℝ] (G ⧸ C)) (p : (G ⧸ C) →L[ℝ] (G ⧸ B)),
      (∀ v, i (A.mkQL v) = C.mkQL (b v)) ∧
      (∀ v, p (C.mkQL v) = B.mkQL v) ∧ Function.Injective i ∧ Function.Surjective p ∧
      LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap := by
  dsimp only
  let qf := (LinearMap.range a.toLinearMap).mkQL
  let qg := (LinearMap.range b.toLinearMap).mkQL
  let qgf := (LinearMap.range c.toLinearMap).mkQL
  have hiwell : LinearMap.range a.toLinearMap ≤ (qgf.comp b).ker := by
    rintro _ ⟨v, rfl⟩
    change qgf (b (a v)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨v, DFunLike.congr_fun (hchain) v⟩
  have hpwell : LinearMap.range c.toLinearMap ≤ (qg).ker := by
    rintro _ ⟨v, rfl⟩
    change qg (c v) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨a v, (DFunLike.congr_fun (hchain) v).symm⟩
  let i := (LinearMap.range a.toLinearMap).liftQL
    (qgf.comp b) (hiwell)
  let p := (LinearMap.range c.toLinearMap).liftQL (qg) (hpwell)
  have hi (v : F) :
      i (qf v) = qgf (b v) := rfl
  have hp (v : G) :
      p (qgf v) = qg v := rfl
  have hinj : Function.Injective (i) := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro u hu
    obtain ⟨v, rfl⟩ := (LinearMap.range a.toLinearMap).mkQ_surjective u
    have hzero : qgf (b v) = 0 := LinearMap.mem_ker.mp hu
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
    have hw' : a w = v := hb ((DFunLike.congr_fun hchain w).symm.trans hw)
    change qf v = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, hw'⟩
  have hsurj : Function.Surjective (p) := by
    intro u
    obtain ⟨v, rfl⟩ := (LinearMap.range b.toLinearMap).mkQ_surjective u
    exact ⟨qgf v, rfl⟩
  have hexact :
      LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := (LinearMap.range a.toLinearMap).mkQ_surjective u
      change qg (b v) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    · intro u hu
      obtain ⟨v, rfl⟩ := (LinearMap.range c.toLinearMap).mkQ_surjective u
      have hzero : qg v = 0 := LinearMap.mem_ker.mp hu
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
      exact ⟨qf w, (hi w).trans (congrArg (qgf) hw)⟩
  exact ⟨i, p, hi, hp, hinj, hsurj, hexact⟩

private theorem normal_sum_splitting_bijective
    {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (i : E →L[ℝ] F) (p : F →L[ℝ] G) (s : G →L[ℝ] F)
    (hinj : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap)
    (hps : Function.RightInverse s p) :
    let A := i.comp (ContinuousLinearMap.fst ℝ E G) + s.comp (ContinuousLinearMap.snd ℝ E G)
    (∀ u, p (A u) = u.2) ∧ Function.Bijective A := by
  let A := i.comp (ContinuousLinearMap.fst ℝ E G) + s.comp (ContinuousLinearMap.snd ℝ E G)
  have hpiv (v : E) : p (i v) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hexact]
    exact ⟨v, rfl⟩
  have hpA (u : E × G) : p (A u) = u.2 := by
    change p (i u.1 + s u.2) = u.2
    rw [map_add, hpiv, hps, zero_add]
  have hA : Function.Bijective (A) := by
    constructor
    · intro u v huv
      have hsnd : u.2 = v.2 := by simpa only [hpA] using congrArg (p) huv
      have hfst : u.1 = v.1 := by
        apply hinj
        change i u.1 + s u.2 = i v.1 + s v.2 at huv
        rw [hsnd] at huv
        exact add_right_cancel huv
      exact Prod.ext hfst hsnd
    · intro w
      have hker : w - s (p w) ∈ LinearMap.ker (p).toLinearMap := by
        change p (w - s (p w)) = 0
        rw [map_sub, hps, sub_self]
      rw [← hexact] at hker
      obtain ⟨v, hv⟩ := hker
      change i v = w - s (p w) at hv
      refine ⟨(v, p w), ?_⟩
      change i v + s (p w) = w
      rw [hv, sub_add_cancel]
  exact ⟨hpA, hA⟩

-- Quotient descent and the smooth inverse keep the same native atlases throughout.
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem exists_smooth_normal_sum_splitting
    {E F G H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace M] [ChartedSpace E M]
    {U₀ V₀ W₀ : M → Type*}
    [∀ x, AddCommGroup (U₀ x)] [∀ x, Module ℝ (U₀ x)] [∀ x, TopologicalSpace (U₀ x)]
    [∀ x, IsTopologicalAddGroup (U₀ x)] [∀ x, ContinuousSMul ℝ (U₀ x)]
    [∀ x, T2Space (U₀ x)] [∀ x, FiniteDimensional ℝ (U₀ x)]
    [∀ x, AddCommGroup (V₀ x)] [rangeModule : ∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
    [∀ x, IsTopologicalAddGroup (V₀ x)] [rangeContinuousSMul : ∀ x, ContinuousSMul ℝ (V₀ x)]
    [∀ x, T2Space (V₀ x)] [∀ x, FiniteDimensional ℝ (V₀ x)]
    [∀ x, AddCommGroup (W₀ x)] [∀ x, Module ℝ (W₀ x)] [∀ x, TopologicalSpace (W₀ x)]
    [∀ x, IsTopologicalAddGroup (W₀ x)] [∀ x, ContinuousSMul ℝ (W₀ x)]
    [∀ x, T2Space (W₀ x)]
    [TopologicalSpace (TotalSpace F U₀)] [TopologicalSpace (TotalSpace G V₀)]
    [TopologicalSpace (TotalSpace H W₀)]
    [FiberBundle F U₀] [VectorBundle ℝ F U₀] [ContMDiffVectorBundle ∞ F U₀ 𝓘(ℝ, E)]
    [FiberBundle G V₀] [rangeVectorBundle : VectorBundle ℝ G V₀]
    [rangeSmoothBundle : ContMDiffVectorBundle ∞ G V₀ 𝓘(ℝ, E)]
    [FiberBundle H W₀] [VectorBundle ℝ H W₀] [ContMDiffVectorBundle ∞ H W₀ 𝓘(ℝ, E)]
    (i : ∀ x, U₀ x →L[ℝ] W₀ x) (p : ∀ x, W₀ x →L[ℝ] V₀ x) (s : ∀ x, V₀ x →L[ℝ] W₀ x)
    (hinj : ∀ x, Function.Injective (i x))
    (hexact : ∀ x, LinearMap.range (i x).toLinearMap = LinearMap.ker (p x).toLinearMap)
    (hps : ∀ x, Function.RightInverse (s x) (p x))
    (hismooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace F U₀ ↦ (⟨z.proj, i z.proj z.snd⟩ : TotalSpace H W₀)))
    (hssmooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace G V₀ ↦ (⟨z.proj, s z.proj z.snd⟩ : TotalSpace H W₀))) :
    ∃ e : ∀ x, W₀ x ≃L[ℝ] (U₀ x × V₀ x),
      (∀ x v, (e x v).2 = p x v) ∧ (∀ x v, e x (i x v) = (v, 0)) ∧
      (∀ x u v, (e x).symm (u, v) = i x u + s x v) ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, H)) (𝓘(ℝ, E).prod 𝓘(ℝ, F × G)) ∞
        (fun z : TotalSpace H W₀ ↦ (⟨z.proj, e z.proj z.snd⟩ : TotalSpace (F × G) (U₀ ×ᵇ V₀))) ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F × G)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
        (fun z : TotalSpace (F × G) (U₀ ×ᵇ V₀) ↦
          (⟨z.proj, (e z.proj).symm z.snd⟩ : TotalSpace H W₀)) := by
  let A (x : M) : (U₀ x × V₀ x) →L[ℝ] W₀ x :=
    (i x).comp (ContinuousLinearMap.fst ℝ _ _) +
      (s x).comp (ContinuousLinearMap.snd ℝ _ _)
  have hpA (x : M) (u : U₀ x × V₀ x) : p x (A x u) = u.2 :=
    (normal_sum_splitting_bijective (i x) (p x) (s x) (hinj x) (hexact x) (hps x)).1 u
  have hA (x : M) : Function.Bijective (A x) :=
    (normal_sum_splitting_bijective (i x) (p x) (s x) (hinj x) (hexact x) (hps x)).2
  let e (x : M) : W₀ x ≃L[ℝ] (U₀ x × V₀ x) :=
    (LinearEquiv.ofBijective (A x).toLinearMap (hA x)).toContinuousLinearEquiv.symm
  have hAe (x : M) (v : U₀ x × V₀ x) : A x v = (e x).symm v := rfl
  have hesnd (x : M) (v : W₀ x) : (e x v).2 = p x v := by
    have h := congrArg (p x) ((e x).symm_apply_apply v)
    change p x (A x (e x v)) = p x v at h
    rwa [hpA] at h
  have hein (x : M) (v : U₀ x) : e x (i x v) = (v, 0) := by
    apply (e x).symm.injective
    refine ((e x).symm_apply_apply (i x v)).trans ((?_ : i x v = A x (v, 0)).trans (hAe x _))
    change (i x v : W₀ x) = (i x v : W₀ x) + (s x 0 : W₀ x)
    rw [map_zero, add_zero]
  have hAsmooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F × G))
      (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace (F × G) (U₀ ×ᵇ V₀) ↦
        (⟨z.proj, A z.proj z.snd⟩ : TotalSpace H W₀)) :=
    contMDiff_totalSpace_sumMap (A := U₀) (B := V₀) (C := W₀)
      (fun x ↦ i x) (fun x ↦ s x) hismooth hssmooth
  let moduleSum (x : M) : Module ℝ ((U₀ ×ᵇ V₀) x) := by
    change Module ℝ (U₀ x × V₀ x)
    infer_instance
  let continuousSMulSum (x : M) : ContinuousSMul ℝ ((U₀ ×ᵇ V₀) x) := by
    change ContinuousSMul ℝ (U₀ x × V₀ x)
    infer_instance
  let vectorBundleSum : VectorBundle ℝ (F × G) (U₀ ×ᵇ V₀) :=
    VectorBundle.prod ℝ F U₀ G V₀
  let := vectorBundleSum
  let smoothBundleSum : ContMDiffVectorBundle ∞ (F × G) (U₀ ×ᵇ V₀) 𝓘(ℝ, E) :=
    Bundle.Prod.contMDiffVectorBundle F U₀ G V₀
  have hforward : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, H))
      (𝓘(ℝ, E).prod 𝓘(ℝ, F × G)) ∞
      (fun z : TotalSpace H W₀ ↦
        (⟨z.proj, e z.proj z.snd⟩ : TotalSpace (F × G) (U₀ ×ᵇ V₀))) := by
    apply contMDiff_bundleMap_of_comp_surjective (F := F × G) (G := H) (H := F × G)
      (W := U₀ ×ᵇ V₀) (V₀ := W₀) (Z := U₀ ×ᵇ V₀)
      (sourceModule := moduleSum) (targetModule := moduleSum)
      (sourceContinuousSMul := continuousSMulSum) (sourceVectorBundle := vectorBundleSum)
      (sourceSmoothBundle := smoothBundleSum) A
      (fun x ↦ (e x).toContinuousLinearMap) hAsmooth
    · exact fun x ↦ (hA x).2
    · apply contMDiff_id.congr
      intro z
      exact congrArg (fun v ↦ (⟨z.proj, v⟩ : TotalSpace (F × G) (U₀ ×ᵇ V₀)))
        ((e z.proj).apply_symm_apply z.snd)
  exact ⟨e, hesnd, hein, fun _ _ _ ↦ rfl, hforward, hAsmooth⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The specified smooth quotient right inverse determines the actual composite normal splitting. -/
theorem exists_normalEmbeddingCompositionSplitting_of_rightInverse
    (s₀ : ∀ y : N, νg y →L[ℝ] TangentSpace 𝓘(ℝ, G) (g y))
    (hs₀ :
      letI := normalBundleFiberBundle g hg
      letI := normalBundleVectorBundle g hg
      letI := normalBundleContMDiffVectorBundle g hg
      ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, Vg)) (𝓘(ℝ, F).prod 𝓘(ℝ, G)) ∞
        (fun z : TotalSpace Vg νg ↦
          (⟨z.proj, s₀ z.proj z.snd⟩ : TotalSpace G ((g : N → P) *ᵖ
            (TangentSpace 𝓘(ℝ, G))))))
    (hqs₀ : ∀ (y : N) (v : νg y),
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g y).toLinearMap).mkQ (s₀ y v) = v) :
    ∃ S : NormalEmbeddingCompositionSplitting f g hf hg hgf,
      ∀ (x : M) (u : νf x) (v : νg (f x)),
        (S.equiv x).symm (u, v) = S.injection x u +
          (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) x).toLinearMap).mkQ
            (s₀ (f x) v) := by
  classical
  -- Local smooth quotient descent preserves the actual normal atlas without choosing a metric.
  -- The chain rule makes both maps descend from the original tangent representatives.
  let a (x : M) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
  let b (x : M) := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g (f x)
  let c (x : M) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) x
  have hchain (x : M) : c x = (b x).comp (a x) :=
    mfderiv_comp x (g.contMDiff.mdifferentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x)
  let qf (x : M) := (LinearMap.range (a x).toLinearMap).mkQL
  let qg (x : M) := (LinearMap.range (b x).toLinearMap).mkQL
  let qgf (x : M) := (LinearMap.range (c x).toLinearMap).mkQL
  have sequence (x : M) :=
    composable_normal_quotient_maps (E := E) (F := F) (G := G) (a x) (b x) (c x) (hchain x)
      (hg.mfderiv_injective (by simp) (f x))
  choose i' p' hi hp hinj hsurj hexact using sequence
  let i (x : M) : νf x →L[ℝ] νgf x := i' x
  let p (x : M) : νgf x →L[ℝ] νg (f x) := p' x
  let := normalBundleFiberBundle f hf
  let := normalBundleVectorBundle f hf
  let := normalBundleContMDiffVectorBundle f hf
  let := normalBundleFiberBundle g hg
  let := normalBundleVectorBundle g hg
  let := normalBundleContMDiffVectorBundle g hg
  let := normalBundleFiberBundle (g.comp f) hgf
  let := normalBundleVectorBundle (g.comp f) hgf
  let := normalBundleContMDiffVectorBundle (g.comp f) hgf
  let Wf := ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F)))
  let Wg := ((g : N → P) *ᵖ (TangentSpace 𝓘(ℝ, G)))
  let Wgf := ((g.comp f : M → P) *ᵖ (TangentSpace 𝓘(ℝ, G)))
  let (x : M) : AddCommGroup (Wf x) := by
    change AddCommGroup (TangentSpace 𝓘(ℝ, F) (f x))
    infer_instance
  let moduleWf : ∀ x : M, Module ℝ (Wf x) := fun x ↦ by
    change Module ℝ (TangentSpace 𝓘(ℝ, F) (f x))
    infer_instance
  let := moduleWf
  let (x : M) : IsTopologicalAddGroup (Wf x) := by
    change IsTopologicalAddGroup (TangentSpace 𝓘(ℝ, F) (f x))
    infer_instance
  let continuousSMulWf : ∀ x : M, ContinuousSMul ℝ (Wf x) := fun x ↦ by
    change ContinuousSMul ℝ (TangentSpace 𝓘(ℝ, F) (f x))
    infer_instance
  let := continuousSMulWf
  let (x : N) : AddCommGroup (Wg x) := by
    change AddCommGroup (TangentSpace 𝓘(ℝ, G) (g x))
    infer_instance
  let (x : N) : Module ℝ (Wg x) := by
    change Module ℝ (TangentSpace 𝓘(ℝ, G) (g x))
    infer_instance
  let (x : N) : IsTopologicalAddGroup (Wg x) := by
    change IsTopologicalAddGroup (TangentSpace 𝓘(ℝ, G) (g x))
    infer_instance
  let (x : N) : ContinuousSMul ℝ (Wg x) := by
    change ContinuousSMul ℝ (TangentSpace 𝓘(ℝ, G) (g x))
    infer_instance
  let (x : M) : AddCommGroup (Wgf x) := by
    change AddCommGroup (TangentSpace 𝓘(ℝ, G) ((g.comp f) x))
    infer_instance
  let moduleWgf : ∀ x : M, Module ℝ (Wgf x) := fun x ↦ by
    change Module ℝ (TangentSpace 𝓘(ℝ, G) ((g.comp f) x))
    infer_instance
  let := moduleWgf
  let (x : M) : IsTopologicalAddGroup (Wgf x) := by
    change IsTopologicalAddGroup (TangentSpace 𝓘(ℝ, G) ((g.comp f) x))
    infer_instance
  let continuousSMulWgf : ∀ x : M, ContinuousSMul ℝ (Wgf x) := fun x ↦ by
    change ContinuousSMul ℝ (TangentSpace 𝓘(ℝ, G) ((g.comp f) x))
    infer_instance
  let := continuousSMulWgf
  let (x : M) : AddCommGroup (νgP x) := by
    change AddCommGroup (νg (f x))
    infer_instance
  let moduleνgP : ∀ x : M, Module ℝ (νgP x) := fun x ↦ by
    change Module ℝ (νg (f x))
    infer_instance
  let := moduleνgP
  let (x : M) : IsTopologicalAddGroup (νgP x) := by
    change IsTopologicalAddGroup (νg (f x))
    infer_instance
  let continuousSMulνgP : ∀ x : M, ContinuousSMul ℝ (νgP x) := fun x ↦ by
    change ContinuousSMul ℝ (νg (f x))
    infer_instance
  let := continuousSMulνgP
  let (x : M) : T2Space (νgP x) := by
    change T2Space (νg (f x))
    infer_instance
  let (x : M) : @FiniteDimensional ℝ (νgP x) _ _ (moduleνgP x) := by
    change FiniteDimensional ℝ (νg (f x))
    infer_instance
  have hqf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vf)) ∞
      (fun z : TotalSpace F Wf ↦ (⟨z.proj, qf z.proj z.snd⟩ : TotalSpace Vf νf)) :=
    (smoothNormalQuotientMap f hf).contMDiff
  have hqgf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf)) ∞
      (fun z : TotalSpace G Wgf ↦ (⟨z.proj, qgf z.proj z.snd⟩ : TotalSpace Vgf νgf)) :=
    (smoothNormalQuotientMap (g.comp f) hgf).contMDiff
  have hqg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vg)) ∞
      (fun z : TotalSpace G Wgf ↦ (⟨z.proj, qg z.proj z.snd⟩ : TotalSpace Vg νgP)) := by
    have hLift : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G))
        (𝓘(ℝ, F).prod 𝓘(ℝ, G)) ∞
        (fun z : TotalSpace G Wgf ↦ (⟨f z.proj, z.snd⟩ : TotalSpace G Wg)) := by
      intro z
      apply Bundle.contMDiffAt_totalSpace_iff.mpr
      refine ⟨f.contMDiff.contMDiffAt.comp z (Bundle.contMDiffAt_proj Wgf), ?_⟩
      exact (Bundle.contMDiffAt_totalSpace_iff.mp
        (show ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, G))
          (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞ id z from contMDiffAt_id)).2
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨Bundle.contMDiffAt_proj Wgf, ?_⟩
    exact (Bundle.contMDiffAt_totalSpace_iff.mp
      (((smoothNormalQuotientMap g hg).contMDiff.comp hLift) z)).2
  have hblift : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F Wf ↦ (⟨f z.proj, z.snd⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
    contMDiff_totalSpace_pullback (F := F) (W := TangentSpace 𝓘(ℝ, F)) f
  have hbsmooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F Wf ↦ (⟨z.proj, b z.proj z.snd⟩ : TotalSpace G Wgf)) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨Bundle.contMDiffAt_proj Wf, ?_⟩
    exact (Bundle.contMDiffAt_totalSpace_iff.mp
      ((g.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hblift).contMDiffAt).2
  let vectorBundleWf : VectorBundle ℝ F Wf := VectorBundle.pullback ℝ (F := F) f
  let := vectorBundleWf
  let smoothBundleWf : ContMDiffVectorBundle ∞ F Wf 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.pullback F (TangentSpace 𝓘(ℝ, F)) 𝓘(ℝ, E) f
  let vectorBundleWgf : VectorBundle ℝ G Wgf := VectorBundle.pullback ℝ (F := G) (g.comp f)
  let := vectorBundleWgf
  let smoothBundleWgf : ContMDiffVectorBundle ∞ G Wgf 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.pullback G (TangentSpace 𝓘(ℝ, G)) 𝓘(ℝ, E) (g.comp f)
  let vectorBundleνgP : VectorBundle ℝ Vg νgP := VectorBundle.pullback ℝ (F := Vg) (E := νg) f
  let := vectorBundleνgP
  let smoothBundleνgP : ContMDiffVectorBundle ∞ Vg νgP 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.pullback Vg νg 𝓘(ℝ, E) f
  let := smoothBundleνgP
  have hismooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vf))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf)) ∞
      (fun z : TotalSpace Vf νf ↦ (⟨z.proj, i z.proj z.snd⟩ : TotalSpace Vgf νgf)) := by
    apply contMDiff_bundleMap_of_comp_surjective (F := F) (G := Vf) (H := Vgf)
      (W := Wf) (V₀ := νf) (Z := νgf) (sourceModule := moduleWf)
      (sourceContinuousSMul := continuousSMulWf)
      (sourceVectorBundle := vectorBundleWf) (sourceSmoothBundle := smoothBundleWf) qf i hqf
      (fun x ↦ (LinearMap.range (a x).toLinearMap).mkQ_surjective)
    exact (hqgf.comp hbsmooth).congr (fun z ↦ congrArg
      (fun v ↦ (⟨z.proj, v⟩ : TotalSpace Vgf νgf)) (hi z.proj z.snd))
  have hpsmooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vg)) ∞
      (fun z : TotalSpace Vgf νgf ↦ (⟨z.proj, p z.proj z.snd⟩ : TotalSpace Vg νgP)) := by
    apply contMDiff_bundleMap_of_comp_surjective (F := G) (G := Vgf) (H := Vg)
      (W := Wgf) (V₀ := νgf) (Z := νgP) (sourceModule := moduleWgf) (targetModule := moduleνgP)
      (sourceContinuousSMul := continuousSMulWgf)
      (sourceVectorBundle := vectorBundleWgf) (sourceSmoothBundle := smoothBundleWgf) qgf p hqgf
      (fun x ↦ (LinearMap.range (c x).toLinearMap).mkQ_surjective)
    exact hqg.congr (fun z ↦ congrArg
      (fun v ↦ (⟨z.proj, v⟩ : TotalSpace Vg νgP)) (hp z.proj z.snd))
  -- The supplied right inverse for the second normal quotient gives this exact splitting.
  let s (x : M) : νg (f x) →L[ℝ] νgf x := (qgf x).comp (s₀ (f x))
  have hps (x : M) (v : νg (f x)) : p x (s x v) = v :=
    (hp x (s₀ (f x) v)).trans (hqs₀ (f x) v)
  have hsLift : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vg))
      (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace Vg νgP ↦ (⟨z.proj, s₀ (f z.proj) z.snd⟩ : TotalSpace G Wgf)) := by
    have hLift : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vg))
        (𝓘(ℝ, F).prod 𝓘(ℝ, Vg)) ∞
        (fun z : TotalSpace Vg νgP ↦ (⟨f z.proj, z.snd⟩ : TotalSpace Vg νg)) :=
      contMDiff_totalSpace_pullback (F := Vg) (W := νg) f
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨Bundle.contMDiffAt_proj νgP, ?_⟩
    exact (Bundle.contMDiffAt_totalSpace_iff.mp ((hs₀.comp hLift) z)).2
  have hssmooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Vg))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Vgf)) ∞
      (fun z : TotalSpace Vg νgP ↦ (⟨z.proj, s z.proj z.snd⟩ : TotalSpace Vgf νgf)) :=
    hqgf.comp hsLift
  obtain ⟨e, hesnd, hein, heinv, hforward, hbackward⟩ :=
    exists_smooth_normal_sum_splitting (U₀ := νf) (V₀ := νgP) (W₀ := νgf)
      (rangeModule := moduleνgP) (rangeContinuousSMul := continuousSMulνgP)
      (rangeVectorBundle := vectorBundleνgP) (rangeSmoothBundle := smoothBundleνgP)
      i p s hinj hexact hps hismooth hssmooth
  refine ⟨{
    injection := i
    projection := p
    equiv := e
    injection_apply := hi
    projection_apply := hp
    exact x := ⟨hinj x, hsurj x, hexact x⟩
    contMDiff_injection := hismooth
    contMDiff_projection := hpsmooth
    contMDiff_toFun := hforward
    contMDiff_invFun := hbackward
    snd_equiv := hesnd
    equiv_injection := hein }, ?_⟩
  exact heinv

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Over a Hausdorff paracompact intermediate manifold, the original normal sequence
of successive immersions admits a smooth splitting. -/
theorem nonempty_normalEmbeddingCompositionSplitting [T2Space N] [ParacompactSpace N] :
    Nonempty (NormalEmbeddingCompositionSplitting f g hf hg hgf) := by
  classical
  let := normalBundleFiberBundle g hg
  let := normalBundleVectorBundle g hg
  let := normalBundleContMDiffVectorBundle g hg
  obtain ⟨s₀, hs₀, hqs₀⟩ := exists_smooth_normal_rightInverse g hg
  obtain ⟨S, _⟩ := exists_normalEmbeddingCompositionSplitting_of_rightInverse
    f g hf hg hgf s₀ hs₀ hqs₀
  exact ⟨S⟩

end AtiyahSinger
