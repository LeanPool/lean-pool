/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.SectionFrontier
public import LeanPool.OpaqueSets.External.Tanaka.Defs

/-! A parallel line through a planar convex body meets its frontier in at
most two points for almost every perpendicular offset. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set PlanarOpaqueSets

private noncomputable def tangentAt (α : ℝ) : Space 2 := mkE2 (-Real.sin α) (Real.cos α)

private noncomputable def lineAt (α b : ℝ) : ℝ →ᵃ[ℝ] Space 2 :=
  (AffineEquiv.vaddConst ℝ (b • dirVec α)).toAffineMap.comp
    (LinearMap.toSpanSingleton ℝ (Space 2) (tangentAt α)).toAffineMap

private theorem lineAt_isometry (α b : ℝ) : Isometry (lineAt α b) := by
  have hv : ‖tangentAt α‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [PlanarOpaqueSets.norm_sq_eq, tangentAt, Real.sin_sq_add_cos_sq]
  apply Isometry.of_dist_eq
  intro a c
  change dist (a • tangentAt α + b • dirVec α) (c • tangentAt α + b • dirVec α) = dist a c
  rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, dist_eq_norm]

private theorem lineAt_range (α b : ℝ) : range (lineAt α b) = proj α ⁻¹' {b} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    change proj α (s • tangentAt α + b • dirVec α) = b
    rw [proj_add, proj_smul, proj_smul]
    have hz : proj α (tangentAt α) = 0 := by simp [proj, tangentAt]; ring
    have ho : proj α (dirVec α) = 1 := by
      simp only [proj, dirVec, mkE2_zero, mkE2_one, ← sq]
      exact Real.cos_sq_add_sin_sq α
    rw [hz, ho, mul_zero, mul_one, zero_add]
  · intro hx
    have h : b = proj α x := (show proj α x = b from hx).symm
    refine ⟨-x 0 * Real.sin α + x 1 * Real.cos α,?_⟩
    rw [h]
    ext i
    fin_cases i
    · change (-x 0 * Real.sin α + x 1 * Real.cos α) * (-Real.sin α) +
        (x 0 * Real.cos α + x 1 * Real.sin α) * Real.cos α = x 0
      linear_combination x 0 * Real.sin_sq_add_cos_sq α
    · change (-x 0 * Real.sin α + x 1 * Real.cos α) * Real.cos α +
        (x 0 * Real.cos α + x 1 * Real.sin α) * Real.sin α = x 1
      linear_combination x 1 * Real.sin_sq_add_cos_sq α

/-- Even when the boundary contains line segments, the fiber is finite and
has at most two elements for almost every signed offset in each fixed
direction. The extended cardinal also detects infinite exceptional fibers. -/
theorem planar_frontier_fiber_card {K : Set (Space 2)} (hK : FullBody K) (α : ℝ) :
    ∀ᵐ b ∂(volume : Measure ℝ), (frontier K ∩ (proj α ⁻¹' {b})).encard ≤ 2 := by
  let A : Space 2 →ₗ[ℝ] ℝ := {toFun := proj α, map_add' := proj_add α, map_smul' := proj_smul α}
  let D := proj α '' interior K
  have hcv : Convex ℝ D := hK.2.1.interior.linear_image A
  have hproj : proj α '' K ⊆ closure D := by
    have hsub : K ⊆ closure (interior K) := by
      rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2]
      exact subset_closure
    exact (image_mono hsub).trans (image_closure_subset_closure_image (continuous_proj α))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hcv.addHaar_frontier volume)] with b hb
  let T := frontier K ∩ (proj α ⁻¹' {b})
  rcases T.eq_empty_or_nonempty with ht | ⟨x, hx⟩
  · change T.encard ≤ 2
    simp [ht]
  · have hcl : b ∈ closure D := hproj ⟨x, hK.1.isClosed.frontier_subset hx.1, hx.2⟩
    have hbin : b ∈ D := interior_subset (by
      by_contra h
      exact hb (show b ∈ frontier D from ⟨hcl, h⟩))
    obtain ⟨p, hp, hb'⟩ := hbin
    let e := lineAt α b
    have he := lineAt_isometry α b
    have hp' : p ∈ range e := by rw [lineAt_range]; exact hb'
    obtain ⟨a, ha⟩ := hp'
    have hne : (e ⁻¹' interior K).Nonempty := ⟨a, by change e a ∈ interior K; rwa [ha]⟩
    let S := e ⁻¹' K
    have hc : IsCompact S := he.isClosedEmbedding.isCompact_preimage hK.1
    have hs : S.Nonempty := hne.mono (preimage_mono interior_subset)
    have hconv : Convex ℝ S := hK.2.1.affine_preimage e
    have hI : S = Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact (hconv.isConnected hs) hc
    have hab := csInf_le_csSup hs hc.bddBelow hc.bddAbove
    have hfr : frontier S = e ⁻¹' frontier K := (frontier_affine_section_of_interior hK e
      he.continuous hne).2
    have hfront : frontier S = {sInf S, sSup S} := by
      calc
        _ = frontier (Icc (sInf S) (sSup S)) := congrArg frontier hI
        _ = _ := frontier_Icc hab
    have hsub : T ⊆ e '' frontier S := by
      intro y hy
      have hyr : y ∈ range e := by rw [lineAt_range]; exact hy.2
      obtain ⟨s, hs'⟩ := hyr
      refine ⟨s,?_, hs'⟩
      rw [hfr]
      change e s ∈ frontier K
      rw [hs']
      exact hy.1
    change T.encard ≤ 2
    apply (encard_mono hsub).trans
    rw [he.injective.encard_image, hfront]
    by_cases heq : sInf S = sSup S
    · simp [heq]
    · exact (encard_pair heq).le

theorem planar_frontier_fiber_finite_ncard {K : Set (Space 2)} (hK : FullBody K) (α : ℝ) :
    ∀ᵐ b ∂(volume : Measure ℝ), (frontier K ∩ (proj α ⁻¹' {b})).Finite ∧
      (frontier K ∩ (proj α ⁻¹' {b})).ncard ≤ 2 := by
  filter_upwards [planar_frontier_fiber_card hK α] with b hb
  exact encard_le_coe_iff_finite_ncard_le.mp hb

end OpaqueSets
