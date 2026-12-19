/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.FiniteDimensional

import LeanPool.AtiyahSinger.Geometry.PullbackFiberInstances
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth descent through a surjective bundle map

Public module ID: M1383.

A smooth surjective map of finite-dimensional real vector bundles has smooth
local right inverses in its original atlases. Consequently, a fiberwise linear
map is smooth whenever its composite with that surjection is smooth. This also
proves smoothness of the inverse of a fiberwise smooth linear equivalence.

The local construction fixes a right inverse at one point and corrects it by
inverting a nearby matrix. The same original frames transport the correction
back to the original bundles. No global splitting or paracompactness is needed.
The fiber types and their finite-dimensional models may have different universes.

This standard local splitting argument supplements the normal-bundle descent
and transverse-normal comparisons; it is not a new normal or quotient model.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Set Topology
open scoped ContDiff


/-- A surjective smooth real bundle map has a local smooth right inverse. -/
theorem exists_local_smooth_bundle_rightInverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} {G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V₀ : M → Type*} {W : M → Type*}
  [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace G V₀)] [TopologicalSpace (TotalSpace F W)]
  [FiberBundle G V₀] [VectorBundle ℝ G V₀] [ContMDiffVectorBundle ∞ G V₀ 𝓘(ℝ, E)]
  [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] (Q : ∀ x, W x
    →L[ℝ] V₀ x)
    (hQ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, Q z.proj z.snd⟩ : TotalSpace G V₀)))
    (hsurjective : ∀ x, Surjective (Q x)) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ s : ∀ y, V₀ y →L[ℝ] W y,
        ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, G →L[ℝ] F)) ∞
          (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) y (s y)) U ∧
        ∀ y, y ∈ U → ∀ v, Q y (s y v) = v := by
  classical
  let a := trivializationAt F W x
  let b := trivializationAt G V₀ x
  let A (y : M) : F →L[ℝ] G :=
    (b.continuousLinearMapAt ℝ y).comp ((Q y).comp (a.symmL ℝ y))
  let U := a.baseSet ∩ b.baseSet
  have hU : IsOpen U := a.open_baseSet.inter b.open_baseSet
  have hx : x ∈ U := ⟨mem_baseSet_trivializationAt _ _ _, mem_baseSet_trivializationAt _ _ _⟩
  have hA : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] G) ∞ A U := by
    intro y hy
    have heval (v : F) : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, G) ∞
        (fun z ↦ A z v) U y := by
      have hs : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
          (fun z ↦ (⟨z, a.symmL ℝ z v⟩ : TotalSpace F W)) y := by
        apply a.contMDiffAt_iff (a.mem_source.mpr hy.1) |>.mpr
        refine ⟨contMDiffAt_id, ?_⟩
        apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
        filter_upwards [a.open_baseSet.mem_nhds hy.1] with z hz
        rw [← a.continuousLinearMapAt_apply_of_mem ℝ hz]
        exact a.continuousLinearMapAt_symmL hz v
      have hq := hQ.contMDiffAt.comp y hs
      have hb := (b.contMDiffAt_iff (b.mem_source.mpr hy.2)).mp hq
      apply hb.2.contMDiffWithinAt.congr
      · intro z hz
        change (b.continuousLinearMapAt ℝ z) (Q z (a.symmL ℝ z v)) = _
        exact b.continuousLinearMapAt_apply_of_mem ℝ hz.2 _
      · exact b.continuousLinearMapAt_apply_of_mem ℝ hy.2 _
    rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    have hv := heval v
    rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hv
    exact hv
  -- Choose one right inverse at the center; nearby invertible corrections vary smoothly.
  have hsurj : Function.Surjective (A x) := by
    intro v
    obtain ⟨w, hw⟩ := hsurjective x (b.symmL ℝ x v)
    refine ⟨a.continuousLinearMapAt ℝ x w, ?_⟩
    change (b.continuousLinearMapAt ℝ x) (Q x (a.symmL ℝ x
      (a.continuousLinearMapAt ℝ x w))) = v
    erw [a.symmL_continuousLinearMapAt (R := ℝ) hx.1]
    rw [hw, b.continuousLinearMapAt_symmL hx.2]
  obtain ⟨R₀, hR₀⟩ := (A x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  let R : G →L[ℝ] F := R₀.toContinuousLinearMap
  let C (y : M) : G →L[ℝ] G := (A y).comp R
  have hCx : C x = ContinuousLinearMap.id ℝ G := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : G →ₗ[ℝ] G ↦ L v) hR₀
  have hC : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G →L[ℝ] G) ∞ C U :=
    hA.clm_comp contMDiffOn_const
  have hCAt := (hC x hx).contMDiffAt (hU.mem_nhds hx)
  have hinv : (C x).IsInvertible := by
    rw [hCx]
    exact ⟨ContinuousLinearEquiv.refl ℝ G, rfl⟩
  have hevent : ∀ᶠ y in 𝓝 x, y ∈ U ∧ (C y).IsInvertible :=
    Filter.inter_mem (hU.mem_nhds hx) (hCAt.continuousAt hinv.eventually_nhds)
  obtain ⟨U', hsub, hU'o, hx'⟩ := mem_nhds_iff.mp hevent
  let P (y : M) : G →L[ℝ] F := R.comp (C y).inverse
  have hP : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G →L[ℝ] F) ∞ P U' := by
    intro y hy
    have hCy := (hC y (hsub hy).1).contMDiffAt (hU.mem_nhds (hsub hy).1)
    have hInv := ((hsub hy).2.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp y hCy
    exact (contMDiffAt_const.clm_comp hInv).contMDiffWithinAt
  -- Transport this corrected matrix back through the same two original trivializations.
  let s (y : M) : V₀ y →L[ℝ] W y :=
    (a.symmL ℝ y).comp ((P y).comp (b.continuousLinearMapAt ℝ y))
  let c := b.continuousLinearMap (RingHom.id ℝ) a
  have hs : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, G →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) y (s y)) U' := by
    apply (c.contMDiffOn_section_iff hU'o (fun y hy ↦ (hsub hy).1.symm)).mpr
    apply hP.congr
    intro y hy
    ext v
    rw [show c = b.continuousLinearMap (RingHom.id ℝ) a from rfl,
      Trivialization.continuousLinearMap_apply]
    change (a.continuousLinearMapAt ℝ y)
      (a.symmL ℝ y (P y (b.continuousLinearMapAt ℝ y (b.symmL ℝ y v)))) = P y v
    rw [b.continuousLinearMapAt_symmL (hsub hy).1.2,
      a.continuousLinearMapAt_symmL (hsub hy).1.1]
  have hright (y : M) (hy : y ∈ U') (v : V₀ y) : Q y (s y v) = v := by
    have hinj : Function.Injective (b.continuousLinearMapAt ℝ y) := by
      intro u v huv
      have heq := congrArg (b.symmL ℝ y) huv
      exact (b.symmL_continuousLinearMapAt (R := ℝ) (hsub hy).1.2 u).symm.trans
        (heq.trans (b.symmL_continuousLinearMapAt (R := ℝ) (hsub hy).1.2 v))
    apply hinj
    change (A y) (R ((C y).inverse (b.continuousLinearMapAt ℝ y v))) =
      b.continuousLinearMapAt ℝ y v
    change (C y) ((C y).inverse (b.continuousLinearMapAt ℝ y v)) =
      b.continuousLinearMapAt ℝ y v
    obtain ⟨e, he⟩ := (hsub hy).2
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  exact ⟨U', hU'o, hx', s, hs, hright⟩

/-- Smoothness descends through the same fiberwise surjective smooth bundle map. -/
theorem contMDiff_bundleMap_of_comp_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} {G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V₀ : M → Type*} {W : M → Type*}
  [∀ x, AddCommGroup (V₀ x)] [intermediateModule : ∀ x, Module ℝ (V₀ x)]
  [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, AddCommGroup (W x)] [sourceModule : ∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [sourceContinuousSMul : ∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace G V₀)] [TopologicalSpace (TotalSpace F W)]
  [FiberBundle G V₀] [intermediateVectorBundle : VectorBundle ℝ G V₀]
  [intermediateSmoothBundle : ContMDiffVectorBundle ∞ G V₀ 𝓘(ℝ, E)]
  [FiberBundle F W] [sourceVectorBundle : VectorBundle ℝ F W]
  [sourceSmoothBundle : ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Z : M → Type*} [∀ x, AddCommGroup (Z x)] [targetModule : ∀ x, Module ℝ (Z x)]
    [∀ x, TopologicalSpace (Z x)]
 [TopologicalSpace (TotalSpace H Z)]
    [FiberBundle H Z]
    (Q : ∀ x, W x →L[ℝ] V₀ x) (D : ∀ x, V₀ x →L[ℝ] Z x)
    (hQ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, Q z.proj z.snd⟩ : TotalSpace G V₀)))
    (hsurjective : ∀ x, Surjective (Q x))
    (hDQ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, D z.proj (Q z.proj z.snd)⟩ : TotalSpace H Z))) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace G V₀ ↦ (⟨z.proj, D z.proj z.snd⟩ : TotalSpace H Z)) := by
  intro z
  obtain ⟨U, hU, hz, s, hs, hright⟩ :=
    exists_local_smooth_bundle_rightInverse Q hQ hsurjective z.proj
  have hsAt := (hs z.proj hz).contMDiffAt (hU.mem_nhds hz)
  have htotal : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun w : TotalSpace G V₀ ↦ (⟨w.proj, s w.proj w.snd⟩ : TotalSpace F W)) z := by
    exact (hsAt.comp z (Bundle.contMDiffAt_proj V₀)).clm_bundle_apply contMDiffAt_id
  apply (hDQ.contMDiffAt.comp z htotal).congr_of_eventuallyEq
  filter_upwards [((FiberBundle.continuous_proj G V₀).continuousAt).preimage_mem_nhds
    (hU.mem_nhds hz)] with w hw
  change (⟨w.proj, D w.proj w.snd⟩ : TotalSpace H Z) =
    ⟨w.proj, D w.proj (Q w.proj (s w.proj w.snd))⟩
  rw [hright w.proj hw]

/-- Smooth maps into the same bundle add smoothly on the fiberwise product. -/
theorem contMDiff_totalSpace_sumMap
    {E F G H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace X] [ChartedSpace E X]
    {A B C : X → Type*}
    [TopologicalSpace (TotalSpace F A)] [TopologicalSpace (TotalSpace G B)]
    [TopologicalSpace (TotalSpace H C)]
    [∀ x, TopologicalSpace (A x)] [∀ x, TopologicalSpace (B x)] [∀ x, TopologicalSpace (C x)]
    [FiberBundle F A] [FiberBundle G B] [FiberBundle H C]
    [∀ x, Zero (A x)] [∀ x, Zero (B x)]
    [∀ x, AddCommMonoid (C x)] [∀ x, Module ℝ (C x)] [VectorBundle ℝ H C]
    (f : ∀ x, A x → C x) (g : ∀ x, B x → C x)
    (hf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace F A ↦ (⟨z.proj, f z.proj z.snd⟩ : TotalSpace H C)))
    (hg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace G B ↦ (⟨z.proj, g z.proj z.snd⟩ : TotalSpace H C))) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F × G)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) ∞
      (fun z : TotalSpace (F × G) (A ×ᵇ B) ↦
        (⟨z.proj, f z.proj z.snd.1 + g z.proj z.snd.2⟩ : TotalSpace H C)) := by
  have hfst : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F × G))
      (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace (F × G) (A ×ᵇ B) ↦
        (⟨z.proj, z.snd.1⟩ : TotalSpace F A)) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨Bundle.contMDiffAt_proj (A ×ᵇ B), ?_⟩
    have hc := (Bundle.contMDiffAt_totalSpace_iff.mp
      (show ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F × G))
        (𝓘(ℝ, E).prod 𝓘(ℝ, F × G)) ∞ id z from contMDiffAt_id)).2
    exact (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : F × G → F)).contDiffAt.comp_contMDiffAt hc
  have hsnd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F × G))
      (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace (F × G) (A ×ᵇ B) ↦
        (⟨z.proj, z.snd.2⟩ : TotalSpace G B)) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨Bundle.contMDiffAt_proj (A ×ᵇ B), ?_⟩
    have hc := (Bundle.contMDiffAt_totalSpace_iff.mp
      (show ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F × G))
        (𝓘(ℝ, E).prod 𝓘(ℝ, F × G)) ∞ id z from contMDiffAt_id)).2
    exact (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : F × G → G)).contDiffAt.comp_contMDiffAt hc
  intro z
  have h₁ := ((hf.comp hfst) z)
  have h₂ := ((hg.comp hsnd) z)
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨Bundle.contMDiffAt_proj (A ×ᵇ B), ?_⟩
  have hc₁ := (Bundle.contMDiffAt_totalSpace_iff.mp h₁).2
  have hc₂ := (Bundle.contMDiffAt_totalSpace_iff.mp h₂).2
  apply (hc₁.add hc₂).congr_of_eventuallyEq
  let t := trivializationAt H C z.proj
  filter_upwards [(FiberBundle.continuous_proj (F × G)
    (A ×ᵇ B)).continuousAt.preimage_mem_nhds
    (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))] with w hw
  change (t ⟨w.proj, f w.proj w.snd.1 + g w.proj w.snd.2⟩).2 =
    (t ⟨w.proj, f w.proj w.snd.1⟩).2 + (t ⟨w.proj, g w.proj w.snd.2⟩).2
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ hw,
    ← t.continuousLinearMapAt_apply_of_mem ℝ hw,
    ← t.continuousLinearMapAt_apply_of_mem ℝ hw, map_add]

open scoped AtiyahSinger.PullbackFiber in
/-- The canonical map from a pulled-back total space to the original total space is smooth. -/
theorem contMDiff_totalSpace_pullback
    {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace D N] {W : M → Type*} [∀ x, TopologicalSpace (W x)]
    [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [∀ x, Zero (W x)]
    (f : ContMDiffMap 𝓘(ℝ, D) 𝓘(ℝ, E) N M ∞) :
    ContMDiff (𝓘(ℝ, D).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F ((f : N → M) *ᵖ W) ↦
        (⟨f z.proj, z.snd⟩ : TotalSpace F W)) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  constructor
  · exact f.contMDiff.contMDiffAt.comp z (Bundle.contMDiffAt_proj ((f : N → M) *ᵖ W))
  · exact (Bundle.contMDiffAt_totalSpace_iff.mp
      (show ContMDiffAt (𝓘(ℝ, D).prod 𝓘(ℝ, F)) (𝓘(ℝ, D).prod 𝓘(ℝ, F)) ∞
        id z from contMDiffAt_id)).2

open scoped AtiyahSinger.PullbackFiber in
/-- A smooth map of real vector bundles remains smooth after pullback. -/
theorem contMDiff_realBundleMap_pullback
    {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type _} [TopologicalSpace M] [ChartedSpace E M]
  {F G : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V₀ W : M → Type _}
    [∀ x, AddCommGroup (V₀ x)] [pullbackTargetModule : ∀ x, Module ℝ (V₀ x)]
    [∀ x, TopologicalSpace (V₀ x)]
    [∀ x, AddCommGroup (W x)] [pullbackSourceModule : ∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G V₀)] [TopologicalSpace (TotalSpace F W)]
  [FiberBundle G V₀]
  [FiberBundle F W]
    {D : Type _} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {N : Type _} [TopologicalSpace N] [ChartedSpace D N]
    (f : ContMDiffMap 𝓘(ℝ, D) 𝓘(ℝ, E) N M ∞)
    (Q : ∀ x, W x →L[ℝ] V₀ x)
    (hQ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, Q z.proj z.snd⟩ : TotalSpace G V₀))) :
    ContMDiff (𝓘(ℝ, D).prod 𝓘(ℝ, F)) (𝓘(ℝ, D).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F ((f : N → M) *ᵖ W) ↦
        (⟨z.proj, Q (f z.proj) z.snd⟩ : TotalSpace G ((f : N → M) *ᵖ V₀))) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  constructor
  · exact Bundle.contMDiffAt_proj ((f : N → M) *ᵖ W)
  · exact (Bundle.contMDiffAt_totalSpace_iff.mp
      (hQ.comp (contMDiff_totalSpace_pullback (F := F) (W := W) f)).contMDiffAt).2

end AtiyahSinger
