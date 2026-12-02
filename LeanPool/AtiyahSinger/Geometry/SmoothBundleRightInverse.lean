/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ParacompactSmoothSelection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

import LeanPool.AtiyahSinger.Geometry.SmoothBundleQuotientDescent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Smooth right inverses for surjective vector bundle morphisms -/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

/-- A smooth fiberwise surjection of finite-dimensional real vector bundles over a
paracompact base admits a smooth fiberwise right inverse. -/
theorem exists_contMDiff_bundle_rightInverse {H D F M : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]
    [T2Space M] [ParacompactSpace M] {W V : M → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [TopologicalSpace (TotalSpace D W)] [FiberBundle D W] [VectorBundle ℝ D W]
    [ContMDiffVectorBundle ∞ D W 𝓘(ℝ, H)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, H)]
    (Q : ∀ x, W x →L[ℝ] V x)
    (hQ : ContMDiff (𝓘(ℝ, H).prod 𝓘(ℝ, D)) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace D W ↦ (⟨z.proj, Q z.proj z.snd⟩ : TotalSpace F V)))
    (hqsurj : ∀ x, Surjective (Q x)) :
    ∃ a : ∀ x, V x →L[ℝ] W x,
      ContMDiff (𝓘(ℝ, H).prod 𝓘(ℝ, F)) (𝓘(ℝ, H).prod 𝓘(ℝ, D)) ∞
        (fun z : TotalSpace F V ↦ (⟨z.proj, a z.proj z.snd⟩ : TotalSpace D W)) ∧
      ∀ x, RightInverse (a x) (Q x) := by
  classical
  -- Glue the local lifts by a locally finite weighted sum and normalize its total weight.
  choose cover hcovero hcover s hs hQs using exists_local_smooth_bundle_rightInverse Q hQ hqsurj
  have hglobal : ∃ a : ∀ x, V x →L[ℝ] W x,
      ContMDiff 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] D)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] D) x (a x)) ∧
      ∀ x v, Q x (a x v) = v := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨φ, hφsmooth, hφnonneg, hφpos, hφfinite, hφsupport⟩ :=
      exists_subordinate_smoothWeights (EB := H) cover hcovero hcover
    -- Supported local lifts extend by zero, and their locally finite sum is smooth.
    let t (x : M) : V x →L[ℝ] W x := ∑ᶠ i, φ i x • s i x
    have hterm (i : M) : ContMDiff 𝓘(ℝ, H)
        (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] D)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] D) x (φ i x • s i x)) :=
      ContMDiffOn.smul_section_of_tsupport (hφsmooth i).contMDiffOn
        (hcovero i) (hφsupport i) (hs i)
    have ht : ContMDiff 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] D)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] D) x (t x)) := by
      apply ContMDiff.finsum_section_of_locallyFinite ?_ hterm
      apply hφfinite.subset
      intro i x hx
      exact subset_closure (show φ i x ≠ 0 from fun hz ↦ hx (by simp [hz]))
    have hfinite (x : M) : (support (fun i ↦ φ i x)).Finite :=
      (hφfinite.point_finite x).subset (fun i hi ↦ subset_closure hi)
    -- Divide by the positive total weight so that the weighted sum is a right inverse.
    let w (x : M) : ℝ := ∑ᶠ i, φ i x
    have hw : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ w :=
      contMDiff_finsum hφsmooth (hφfinite.subset fun i ↦ subset_closure)
    have hwpos (x : M) : 0 < w x := finsum_pos (fun i ↦ hφnonneg i x) (hφpos x) (hfinite x)
    let a (x : M) : V x →L[ℝ] W x := (w x)⁻¹ • t x
    have ha : ContMDiff 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] D)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] D) x (a x)) :=
      (hw.inv₀ fun x ↦ (hwpos x).ne').smul_section ht
    refine ⟨a, ha, ?_⟩
    intro x v
    -- All nonzero summands are genuine right inverses of this same Q at x.
    have ht_eval : Q x (t x v) = w x • v := by
      have hsum : t x = ∑ i ∈ (hfinite x).toFinset, φ i x • s i x := by
        apply finsum_eq_sum_of_support_subset
        intro i hi
        exact (hfinite x).mem_toFinset.mpr (left_ne_zero_of_smul hi)
      rw [hsum]
      simp only [sum_apply, smul_apply, map_sum, map_smul]
      calc
        ∑ i ∈ (hfinite x).toFinset, φ i x • Q x (s i x v) =
            ∑ i ∈ (hfinite x).toFinset, φ i x • v := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hQs i x (hφsupport i (subset_closure ((hfinite x).mem_toFinset.mp hi))) v]
        _ = w x • v := by
          rw [← Finset.sum_smul]
          congr 1
          exact (finsum_eq_sum_of_support_subset (fun i ↦ φ i x)
            (fun i hi ↦ (hfinite x).mem_toFinset.mpr hi)).symm
    change Q x ((w x)⁻¹ • t x v) = v
    rw [map_smul, ht_eval, smul_smul, inv_mul_cancel₀ (hwpos x).ne', one_smul]
  -- Evaluation of the smooth Hom-section gives the required original total-space map.
  choose a ha hQa using hglobal
  refine ⟨a, ?_, hQa⟩
  exact (ha.comp (contMDiff_proj (F := F) (E := V))).clm_bundle_apply contMDiff_id

end AtiyahSinger
