/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.InnerPolytopes
public import LeanPool.OpaqueSets.ConvexSurface

/-! Finite polytopes between a convex body and its contraction about
any interior center, with control of Euclidean surface area. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric Filter
open scoped ENNReal Pointwise Topology BigOperators

theorem polytope_at_center {d : ℕ} {K : Set (Space d)} (hK : FullBody K)
    (c : Space d) (hc : c ∈ interior K) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ V : Finset (Space d), (AffineMap.homothety c t '' K ⊆ convexHull ℝ (V : Set (Space d))) ∧
      convexHull ℝ (V : Set (Space d)) ⊆ K := by
  classical
  let e := AffineEquiv.vaddConst ℝ c
  let K₀ := e ⁻¹' K
  have he : Continuous e := (Homeomorph.addRight c).continuous
  have hk₀ : IsCompact K₀ := (Homeomorph.addRight c).isClosedEmbedding.isCompact_preimage hK.1
  have hc₀ : Convex ℝ K₀ := hK.2.1.affine_preimage e.toAffineMap
  have h0 : (0 : Space d) ∈ interior K₀ := preimage_interior_subset_interior_preimage he
    (show e 0 ∈ interior K by simpa [e] using hc)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsmall : closedBall (0 : Space d) (r / 2) ⊆ K₀ := (closedBall_subset_ball
    (half_lt_self hr)).trans hrb
  obtain ⟨W, hleft, hright⟩ := inner_polytope_sandwich hk₀ hc₀ (half_pos hr)
    (sub_pos.mpr ht1) (by linarith : 1 - t ≤ 1) hsmall
  rw [show 1 - (1 - t) = t by ring] at hleft
  let V := W.image (fun x => e x)
  have hP : convexHull ℝ (V : Set (Space d)) = e '' convexHull ℝ (W : Set (Space d)) := by
    rw [show (V : Set (Space d)) = e '' (W : Set (Space d)) from Finset.coe_image]
    exact (e.toAffineMap.image_convexHull _).symm
  refine ⟨V,?_,?_⟩ <;> rw [hP]
  · rintro _ ⟨x, hx, rfl⟩
    have hx₀ : x - c ∈ K₀ := by change x - c + c ∈ K; simpa using hx
    exact ⟨t • (x - c), hleft ⟨x - c, hx₀, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hright hx

theorem homothety_homeo {d : ℕ} (c : Space d) {t : ℝ} (ht : 0 < t) :
    IsHomeomorph (AffineMap.homothety c t) := by
  have h := (Homeomorph.addRight c).isHomeomorph.comp
    ((isHomeomorph_smul₀ (α := Space d) ht.ne').comp (Homeomorph.addRight (-c)).isHomeomorph)
  change IsHomeomorph (fun x : Space d => t • (x - c) + c)
  simp only [sub_eq_add_neg]
  exact h

theorem contracted_surface {m : ℕ} {K P : Set (Space (m + 2))} (hK : FullBody K)
    (hP : FullBody P) (c : Space (m + 2)) {t : ℝ} (ht : 0 < t)
    (hsub : AffineMap.homothety c t '' K ⊆ P) :
    t ^ (m + 1) * (hmeasure (m + 1)).real (frontier K) ≤ (hmeasure (m + 1)).real (frontier P) := by
  let H := AffineMap.homothety c t
  have hH := homothety_homeo c ht
  have hmono := hmeasure_frontier_mono (m + 1) (hK.1.image hH.continuous)
    ((hK.2.2.mono interior_subset).image H) (hK.2.1.affine_image H) hP.1 hsub
  have hv := ENNReal.toReal_mono (fullBody_surface_finite hP) hmono
  rw [← hH.image_frontier, MeasureTheory.euclideanHausdorffMeasure_homothety_image
    (m + 1) c ht.ne'] at hv
  simpa only [Measure.real, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.coe_pow,
    ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, abs_of_pos ht] using hv

theorem fullBody_of_contracted_subset {d : ℕ} {K : Set (Space d)} (hK : FullBody K)
    (V : Finset (Space d)) (c : Space d) {t : ℝ} (ht : 0 < t)
    (hsmall : AffineMap.homothety c t '' K ⊆ convexHull ℝ (V : Set (Space d))) :
    FullBody (convexHull ℝ (V : Set (Space d))) := by
  have hH := homothety_homeo c ht
  have hn : (interior (AffineMap.homothety c t '' K)).Nonempty := by
    rw [← hH.image_interior]
    exact hK.2.2.image _
  exact ⟨V.finite_toSet.isCompact_convexHull ℝ, convex_convexHull _ _, hn.mono
    (interior_mono hsmall)⟩

end OpaqueSets
