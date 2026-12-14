/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PolygonTransport
public import LeanPool.OpaqueSets.AffineTriangles
public import LeanPool.OpaqueSets.RectangleSections
public import LeanPool.OpaqueSets.CenteredPolytopes

/-! Affine transport of the unrestricted Hausdorff Jones deficit, by inner polygons. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Pointwise Topology

theorem fullBody_affine_image {d : ℕ} (e : Space d ≃ᵃ[ℝ] Space d) {K : Set (Space d)}
    (hK : FullBody K) : FullBody (e '' K) := by
  let H : Space d ≃ₜ Space d :=
    ⟨e.toEquiv, e.continuous_of_finiteDimensional, e.symm.continuous_of_finiteDimensional⟩
  refine ⟨hK.1.image H.continuous, hK.2.1.affine_image e.toAffineMap,?_⟩
  change (interior (H '' K)).Nonempty
  rw [← H.image_interior]
  exact hK.2.2.image H

private theorem infimum_le_segment_sum {ι : Type*} [Fintype ι] (a b : ι → Space 2)
    {K : Set (Space 2)} (hop : BlocksLines K (⋃ i, segment ℝ (a i) (b i))) :
    (barrierInf K).toReal ≤ ∑ i, dist (a i) (b i) := by
  let J i := segment ℝ (a i) (b i)
  have hf i : hmeasure 1 (J i) ≠ ∞ := by
    change hmeasure 1 (segment ℝ (a i) (b i)) ≠ ∞
    rw [hmeasure_segment]
    exact edist_ne_top _ _
  have hr i : Rectifiable 1 (J i) := by
    have hc : IsCompact (J i) := by
      change IsCompact (segment ℝ (a i) (b i))
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hrect := rectifiable_plane_section_of_compact_convex hc (convex_segment (a i) (b i))
      (AffineIsometryEquiv.refl ℝ (Space 2)).toAffineIsometry (hf i)
    exact hrect
  have hl := (barrierInf_le_measure (Rectifiable.iUnion hr) hop).trans
    (measure_iUnion_fintype_le (hmeasure 1) J)
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => hf i)) hl
  rw [ENNReal.toReal_sum (fun i _ => hf i)] at h
  simpa only [J, hmeasure_segment, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h

private theorem affine_polygon_limit {ι : Type*} [Fintype ι] {K : Set (Space 2)} (hK : FullBody K)
    (e : Space 2 ≃ᵃ[ℝ] Space 2) (a b : ι → Space 2)
    (hop : BlocksLines (e '' K) (⋃ i, segment ℝ (a i) (b i))) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) :
    (s ^ 3 / |e.linear.toLinearMap.det|) * planarJonesGap K + (hmeasure 1).real (frontier
      (e '' K)) / 2 ≤
      ∑ i, dist (a i) (b i) := by
  let factor := s ^ 3 / |e.linear.toLinearMap.det|
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  let a' i := e.symm (a i)
  let b' i := e.symm (b i)
  have hop' := pullback_segment_opacity e a b hop
  have hInf := infimum_le_segment_sum a' b' hop'
  obtain ⟨c, hc⟩ := hK.2.2
  let S := (hmeasure 1).real (frontier (e '' K))
  have hstep (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      factor * planarJonesGap K + t * S / 2 ≤ ∑ i, dist (a i) (b i) := by
    obtain ⟨V, hsml, hbig⟩ := polytope_at_center hK c hc t ht ht1
    let P := convexHull ℝ (V : Set (Space 2))
    have hP := fullBody_of_contracted_subset hK V c ht hsml
    have hpb : BlocksLines P (⋃ i, segment ℝ (a' i) (b' i)) := fun x hx => hop' x (hbig hx)
    have hp := polygon_segment_excess_transport V hP a' b' hpb e hs hmin
    simp only [a', b', e.apply_symm_apply] at hp
    have hsurf := ENNReal.toReal_mono (fullBody_surface_finite (m := 0) hK)
      (hmeasure_frontier_mono 1 hP.1 (hP.2.2.mono interior_subset) hP.2.1 hK.1 hbig)
    have hg : factor * planarJonesGap K ≤ factor * ((∑ i, dist (a' i) (b' i)) - (hmeasure 1).real
      (frontier P) / 2) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      change (barrierInf K).toReal - (hmeasure 1).real (frontier K) / 2 ≤ _
      change (hmeasure 1).real (frontier P) ≤ (hmeasure 1).real (frontier K) at hsurf
      linarith
    have him : AffineMap.homothety (e c) t '' (e '' K) ⊆ e '' P := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, hsml ⟨x, hx, rfl⟩,?_⟩
      change e (t • (x -ᵥ c) +ᵥ c) = t • (e x -ᵥ e c) +ᵥ e c
      rw [e.map_vadd, map_smul]
      have hsub : e.linear (x -ᵥ c) = e x -ᵥ e c :=
        e.toAffineMap.linear_apply_vsub x c
      rw [hsub]
    have hh := contracted_surface (m := 0) (fullBody_affine_image e hK) (fullBody_affine_image e hP)
      (e c) ht him
    have hscaled : t * S ≤ (hmeasure 1).real (frontier (e '' P)) := by
      simpa only [Nat.zero_add, pow_one, S] using hh
    change factor * ((∑ i, dist (a' i) (b' i)) - (hmeasure 1).real (frontier P) / 2) ≤ _ at hp
    linarith only [hg, hp, hscaled]
  have hlim : Tendsto (fun t : ℝ => factor * planarJonesGap K + t * S / 2) (𝓝[<] 1)
      (𝓝 (factor * planarJonesGap K + S / 2)) := by
    have hc' : Continuous (fun t : ℝ => factor * planarJonesGap K + t * S / 2) := by fun_prop
    have hl := (hc'.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    change Tendsto (fun t : ℝ => factor * planarJonesGap K + t * S / 2) (𝓝[<] 1)
      (𝓝 (factor * planarJonesGap K + 1 * S / 2)) at hl
    simpa only [one_mul] using hl
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hp
  exact hstep t hp ht

/-- For an affine map with singular values s and S the multiplier is s²/S.
The displayed formulation uses an inverse-adjoint bound and applies without
choosing singular vectors. -/
theorem unrestricted_affine_jones_transport {K : Set (Space 2)} (hK : FullBody K)
    (e : Space 2 ≃ᵃ[ℝ] Space 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) :
    (s ^ 3 / |e.linear.toLinearMap.det|) * planarJonesGap K ≤ planarJonesGap (e '' K) := by
  let L := e '' K
  have hL := fullBody_affine_image e hK
  let z := (s ^ 3 / |e.linear.toLinearMap.det|) * planarJonesGap K + (hmeasure 1).real
    (frontier L) / 2
  have hb : ENNReal.ofReal z ≤ barrierInf L := by
    rw [← rectangleInf_eq_barrierInf (m := 0) hL.1]
    apply le_sInf
    rintro M ⟨ι, I, F, hop, hF, rfl⟩
    choose f w hi he using hF
    choose a b hsub hlen using fun i => planar_rectangle_segment (f i) (hi i) (w i)
    have hop' : BlocksLines L (⋃ i, segment ℝ (a i) (b i)) := by
      intro p hp v hv
      obtain ⟨t, ht⟩ := hop p hp v hv
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact ⟨t, mem_iUnion.mpr ⟨i, hsub i ((he i) ▸ hi)⟩⟩
    have hedge (i : ι) : edist (a i) (b i) = hmeasure 1 (F i) :=
      (hmeasure_segment _ _).symm.trans ((hlen i).trans (congrArg (hmeasure 1) (he i).symm))
    have h := ENNReal.ofReal_le_ofReal (affine_polygon_limit hK e a b hop' hs hmin)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at h
    simpa only [← edist_dist, hedge] using h
  have hf := (finite_planar_costs hL.1 (hL.2.2.mono interior_subset) hL.2.1).1
  have h := (ENNReal.ofReal_le_iff_le_toReal hf).mp hb
  change z ≤ (barrierInf L).toReal at h
  change _ ≤ (barrierInf L).toReal - (hmeasure 1).real (frontier L) / 2
  dsimp [z] at h
  linarith

end OpaqueSets
