/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarWidth
public import Mathlib.Analysis.Convex.Measure

/-! Almost every parallel section of a convex body either is empty or has
planar interior. At those same offsets the planar frontier is exactly the
pullback of the ambient frontier. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory Metric
open scoped Topology

/-- A plane that meets the ambient interior has exactly the expected interior
and frontier. This remains true beside vertical facets and at nonsmooth
boundary points. -/
theorem frontier_affine_section_of_interior {d : ℕ} {K : Set (Space d)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hK : FullBody K) (e : E →ᵃ[ℝ] Space d) (he : Continuous e) (hne :
      (e ⁻¹' interior K).Nonempty) :
    interior (e ⁻¹' K) = e ⁻¹' interior K ∧ frontier (e ⁻¹' K) = e ⁻¹' frontier K := by
  let W := e ⁻¹' interior K
  have ho : IsOpen W := isOpen_interior.preimage he
  have hc : Convex ℝ W := hK.2.1.interior.affine_preimage e
  obtain ⟨a, ha⟩ := hne
  have hsub : e ⁻¹' K ⊆ closure W := by
    intro x hx
    have hseg : openSegment ℝ a x ⊆ W := by
      intro z hz
      apply hK.2.1.openSegment_interior_self_subset_interior ha hx
      rw [← image_openSegment ℝ e]
      exact ⟨z, hz, rfl⟩
    exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ..))
  have hni : (interior W).Nonempty := by rw [ho.interior_eq]; exact ⟨a, ha⟩
  have hcl : interior (closure W) = W :=
    (hc.interior_closure_eq_interior_of_nonempty_interior hni).trans ho.interior_eq
  have heq : interior (e ⁻¹' K) = W := subset_antisymm
    ((interior_mono hsub).trans hcl.subset) (preimage_interior_subset_interior_preimage he)
  refine ⟨heq,?_⟩
  rw [frontier, frontier, (hK.1.isClosed.preimage he).closure_eq, hK.1.isClosed.closure_eq,
    heq]
  rfl

theorem frontier_plane_section_of_interior {m : ℕ} {K : Set (Space (m + 2))}
    (hK : FullBody K) (e : PlaneChart m) (hne : (e ⁻¹' interior K).Nonempty) :
    interior (e ⁻¹' K) = e ⁻¹' interior K ∧ frontier (e ⁻¹' K) = e ⁻¹' frontier K :=
  frontier_affine_section_of_interior hK e.toAffineMap e.continuous hne

theorem planar_fullBody_diam_pos {L : Set (Space 2)} (hL : FullBody L) : 0 < diam L := by
  obtain ⟨x, hx⟩ := hL.2.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨v, hv⟩ := exists_norm_eq (Space 2) (show 0 ≤ r / 2 by positivity)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hv.trans_gt (by positivity))
  have hb : x + v ∈ ball x r := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, hv] using half_lt_self hr
  exact diam_pos ⟨x, interior_subset hx, x + v, hball hb, fun he => hv0 (by simpa using he.symm)⟩
    hL.1.isBounded

/-- The exceptional offsets are contained in the frontier of the projection
of the ambient interior. This frontier has zero Lebesgue measure by convexity;
no smoothness or finite face decomposition is required. -/
theorem plane_section_frontier_ae {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K)
    (A : Space (m + 2) →ᵃ[ℝ] Space m) (e : Space m → PlaneChart m)
    (hf : ∀ y, range (e y) = A ⁻¹' {y}) :
    ∀ᵐ y ∂(volume : Measure (Space m)),
      frontier (e y ⁻¹' K) = e y ⁻¹' frontier K ∧
      (e y ⁻¹' K = ∅ ∨ (FullBody (e y ⁻¹' K) ∧ 0 < diam (e y ⁻¹' K))) := by
  let D := A '' interior K
  have hD : Convex ℝ D := hK.2.1.interior.affine_image A
  have hnull := hD.addHaar_frontier volume
  have hproj : A '' K ⊆ closure D := by
    have hk : K ⊆ closure (interior K) := by
      rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2]
      exact subset_closure
    exact (image_mono hk).trans (image_closure_subset_closure_image
      A.continuous_of_finiteDimensional)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  rcases (e y ⁻¹' K).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · have hfempty : e y ⁻¹' frontier K = ∅ :=
      eq_empty_of_subset_empty ((preimage_mono hK.1.isClosed.frontier_subset).trans hempty.subset)
    simp [hempty, hfempty]
  · have he : A (e y x) = y := show e y x ∈ A ⁻¹' {y} by
      rw [← hf]; exact mem_range_self _
    have hcl := hproj ⟨e y x, hx, he⟩
    have hyD : y ∈ D := interior_subset (by
      by_contra h
      exact hy (show y ∈ frontier D from ⟨hcl, h⟩))
    obtain ⟨z, hz, hA⟩ := hyD
    have hzr : z ∈ range (e y) := by rw [hf]; exact hA
    obtain ⟨u, hu⟩ := hzr
    have hne : (e y ⁻¹' interior K).Nonempty := ⟨u, by change e y u ∈ interior K; rwa [hu]⟩
    obtain ⟨hi, hfr⟩ := frontier_plane_section_of_interior hK (e y) hne
    have hbody : FullBody (e y ⁻¹' K) := ⟨(e y).isometry.isClosedEmbedding.isCompact_preimage hK.1,
      hK.2.1.affine_preimage (e y).toAffineMap, hi.symm ▸ hne⟩
    exact ⟨hfr, Or.inr ⟨hbody, planar_fullBody_diam_pos hbody⟩⟩

/-- The section/frontier theorem for the very same centered, rotated charts
that enter the John-ellipsoid width and diameter estimates. -/
theorem haarPlane_section_frontier_ae {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K)
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (Q : FrameOrthogonal (m + 2)) :
    ∀ᵐ y ∂(volume : Measure (Space m)),
      frontier (haarPlaneChart c U Q y ⁻¹' K) = haarPlaneChart c U Q y ⁻¹' frontier K ∧
      (haarPlaneChart c U Q y ⁻¹' K = ∅ ∨
        (FullBody (haarPlaneChart c U Q y ⁻¹' K) ∧ 0 < diam (haarPlaneChart c U Q y ⁻¹' K))) := by
  let L : Space (m + 2) →ₗ[ℝ] Space m :=
    { toFun := fun x => offsetBlock (haarFrameCoordinates Q (U x))
      map_add' := fun x y => by ext j; simp [offsetBlock]
      map_smul' := fun a x => by ext j; simp [offsetBlock] }
  let A := L.toAffineMap.comp (AffineEquiv.vaddConst ℝ (-c)).toAffineMap
  have hA (x) : A x = offsetBlock (haarFrameCoordinates Q (U (x - c))) := by
    change offsetBlock (haarFrameCoordinates Q (U (x + -c))) = _
    rw [sub_eq_add_neg]
  apply plane_section_frontier_ae hK A
  intro y
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change A (haarPlaneChart c U Q y z) = y
    rw [hA, haarPlaneChart_apply, add_sub_cancel_right, U.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, offsetBlock_join]
  · intro hx
    have hy : offsetBlock (haarFrameCoordinates Q (U (x - c))) = y := (hA x).symm.trans hx
    refine ⟨planeBlock (haarFrameCoordinates Q (U (x - c))),?_⟩
    rw [haarPlaneChart_apply, ← hy, frameJoin_blocks, LinearIsometryEquiv.symm_apply_apply,
      U.symm_apply_apply, sub_add_cancel]

end OpaqueSets
