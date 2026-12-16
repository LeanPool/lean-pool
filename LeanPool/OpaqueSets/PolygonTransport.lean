/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarCauchy
public import LeanPool.OpaqueSets.PlanarContactDirections
public import LeanPool.OpaqueSets.TriangleTransport
public import LeanPool.OpaqueSets.PlanarSeed
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Affine transport of the full perimeter excess of any planar polygon. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory PlanarOpaqueSets
open scoped ENNReal Pointwise BigOperators InnerProductSpace

private theorem model_image_measure (p v : Space 2) (D : Set ℝ) :
    hmeasure 1 ((fun t : ℝ => p + t • v) '' D) = ENNReal.ofReal ‖v‖ * volume D := by
  let L := LinearMap.toSpanSingleton ℝ (Space 2) v
  have hnorm : L.normDet = ‖v‖ := by
    apply (sq_eq_sq₀ L.normDet_nonneg (norm_nonneg v)).mp
    have h := L.normDet_sq_eq_det_gram (OrthonormalBasis.singleton Unit ℝ)
    simpa [L, Matrix.det_unique, Matrix.gram_apply, OrthonormalBasis.singleton_apply,
      real_inner_self_eq_norm_sq] using h
  let shift := fun q : Space 2 => p + q
  have hshift : Isometry shift := Isometry.of_dist_eq fun x y => by simp [shift]
  have himg : (fun t : ℝ => p + t • v) '' D = shift '' (L '' D) := by
    rw [Set.image_image]
    rfl
  rw [himg, hmeasure, hshift.euclideanHausdorffMeasure_image]
  simpa only [Module.finrank_self, hnorm] using
    L.euclideanHausdorffMeasure_image_eq_normDet_mul_volume D

private theorem patch_vectors (F : Set (Space 2)) (hm : MeasurableSet F)
    (u : Space 2) (hu : ‖u‖ = 1) (b : ℝ) (hline : ∀ z ∈ F, ⟪u, z⟫_ℝ = b)
    (e : Space 2 ≃ᵃ[ℝ] Space 2) : ∃ v : Space 2, ‖v‖ = 1 ∧
      (∀ α, volume (proj α '' F) = ENNReal.ofReal |proj α v| * hmeasure 1 F) ∧
      hmeasure 1 (e '' F) = ENNReal.ofReal ‖e.linear v‖ * hmeasure 1 F := by
  obtain ⟨v, D, hv, _, he, hD⟩ := flat_line_model F hm u hu b hline
  refine ⟨v, hv,?_,?_⟩
  · intro α
    have he' : proj α '' F = (fun t : ℝ => b * proj α u + t) '' ((proj α v) • D) := by
      rw [← he, Set.image_image]
      change _ = (fun t => b * proj α u + t) '' ((fun t : ℝ => (proj α v) • t) '' D)
      rw [Set.image_image]
      congr 1
      funext t
      simp [proj_add, proj_smul, mul_comm]
    rw [he', image_add_left, measure_preimage_add, Measure.addHaar_smul, Module.finrank_self,
      pow_one, hD]
  · have he' : e '' F = (fun t : ℝ => e (b • u) + t • e.linear v) '' D := by
      rw [← he, Set.image_image]
      congr 1
      funext t
      calc
        _ = e (t • v +ᵥ b • u) := congrArg e (add_comm _ _)
        _ = e.linear (t • v) +ᵥ e (b • u) := e.map_vadd _ _
        _ = _ := by change e.linear (t • v) + e (b • u) = _; rw [map_smul, add_comm]
    rw [he', model_image_measure, hD]

/-- Express the denominator-free angular shadow bound in every covector. -/
private theorem polygon_projected_variation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → Space 2) (v : κ → Space 2) (l : κ → ℝ)
    (hangle : ∀ α, ∑ j, l j * |proj α (v j)| ≤ 2 * ∑ i, |proj α (a i - b i)|)
    (x : Space 2) : ∑ j, l j * |⟪x, v j⟫_ℝ| ≤ 2 * ∑ i, |⟪x, a i - b i⟫_ℝ| := by
  let α := (Seg.mk 0 x).angle
  have hx : x = ‖x‖ • dirVec α := by simpa [α] using segment_diff_dir 0 x
  have hp (y : Space 2) : |⟪x, y⟫_ℝ| = ‖x‖ * |proj α y| := by
    rw [show ⟪x, y⟫_ℝ = ⟪‖x‖ • dirVec α, y⟫_ℝ from congrArg (fun z => ⟪z, y⟫_ℝ) hx,
      real_inner_smul_left, real_inner_comm y (dirVec α), ← proj_eq_inner, abs_mul, abs_of_nonneg
        (norm_nonneg _)]
  simp_rw [hp]
  calc
    _ = ‖x‖ * ∑ j, l j * |proj α (v j)| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ ‖x‖ * (2 * ∑ i, |proj α (a i - b i)|) :=
      mul_le_mul_of_nonneg_left (hangle α) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem polygon_segment_excess_transport {ι : Type*} [Fintype ι] (V : Finset (Space 2))
    (hP : FullBody (convexHull ℝ (V : Set (Space 2)))) (a b : ι → Space 2)
    (hop : BlocksLines (convexHull ℝ (V : Set (Space 2))) (⋃ i, segment ℝ (a i) (b i)))
    (e : Space 2 ≃ᵃ[ℝ] Space 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) :
    s ^ 3 / |e.linear.toLinearMap.det| * ((∑ i, dist (a i) (b i)) -
       (hmeasure 1).real (frontier (convexHull ℝ (V : Set (Space 2)))) / 2) ≤
      (∑ i, dist (e (a i)) (e (b i))) -
       (hmeasure 1).real (frontier (e '' convexHull ℝ (V : Set (Space 2)))) / 2 := by
  classical
  let P := convexHull ℝ (V : Set (Space 2))
  obtain ⟨n, F, u, b₀, hm, hd, he, hu, hF, _⟩ := polytope_boundary_patches V hP
  choose v hv hp hi using fun j => patch_vectors (F j) (hm j) (u j) (hu j) (b₀ j) (hF j) e
  let l j := (hmeasure 1).real (F j)
  have hfin j : hmeasure 1 (F j) ≠ ∞ := ne_top_of_le_ne_top (fullBody_surface_finite (m := 0) hP)
    (measure_mono (show F j ⊆ frontier P from he ▸ subset_iUnion F j))
  have hmeasureF j α : MeasurableSet (proj α '' F j) :=
    (flat_shadow_mass (F j) (hm j) (u j) (hu j) (b₀ j) (hF j)).1 α
  have hangle (α : ℝ) : ∑ j, l j * |proj α (v j)| ≤ 2 * ∑ i, |proj α (a i - b i)| := by
    have hc : proj α '' P ⊆ ⋃ i, proj α '' segment ℝ (a i) (b i) := by
      intro t ht
      obtain ⟨w, hw, hwt⟩ := hop.tanakaOpaque α t ht
      obtain ⟨i, hwi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i, w, hwi, hwt⟩
    have hseg (i) : volume (proj α '' segment ℝ (a i) (b i)) =
        ENNReal.ofReal |proj α (a i - b i)| := by
      let z : Seg := ⟨a i, b i⟩
      rw [show segment ℝ (a i) (b i) = z.toSet from rfl, z.proj_image_toSet, z.volume_projInterval,
        Seg.projLen, proj_sub, abs_sub_comm]
    have hmeas := (angular_overlap_bound hP F hd he hmeasureF α).trans
      (mul_le_mul_of_nonneg_left ((measure_mono hc).trans (measure_iUnion_fintype_le volume _))
        bot_le)
    simp_rw [hp, hseg] at hmeas
    have hfL (j : Fin n) : ENNReal.ofReal |proj α (v j)| * hmeasure 1 (F j) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j)
    have hfR (i : ι) : ENNReal.ofReal |proj α (a i - b i)| ≠ ∞ := ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr (fun i _ => hfR i))) hmeas
    rw [ENNReal.toReal_sum (fun j _ => hfL j), ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun i _ => hfR i)] at h
    simpa only [l, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (abs_nonneg _), mul_comm] using h
  let z : ι ⊕ Fin n → Space 2 := Sum.elim (fun i => a i - b i) v
  let w : ι ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun j => -(l j / 2))
  have hsum (r : ι → ℝ) (q : Fin n → ℝ) :
      (∑ i : ι ⊕ Fin n, w i * Sum.elim r q i) = (∑ i, r i) - (∑ j, l j * q j) / 2 := by
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul]
    have hneg : (∑ j, -(l j / 2) * q j) = -((∑ j, l j * q j) / 2) := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hneg, sub_eq_add_neg]
  have hn (x : Space 2) : 0 ≤ ∑ i, w i * |⟪x, z i⟫_ℝ| := by
    have h := polygon_projected_variation a b v l hangle x
    have h' := hsum (fun i => |⟪x, a i - b i⟫_ℝ|) (fun j => |⟪x, v j⟫_ℝ|)
    have hh i : |⟪x, z i⟫_ℝ| = Sum.elim (fun i => |⟪x, a i - b i⟫_ℝ|) (fun j => |⟪x, v j⟫_ℝ|) i :=
      by cases i <;> rfl
    simp_rw [hh]; rw [h']; linarith
  have ht := dualDisk_signed_length_transport w z e.linear hs hmin hn
  have hbefore : (∑ i, w i * ‖z i‖) = (∑ i, dist (a i) (b i)) - (∑ j, l j) / 2 := by
    have hh i : ‖z i‖ = Sum.elim (fun i => dist (a i) (b i)) (fun _ => (1 : ℝ)) i := by
      cases i with
      | inl i => exact (dist_eq_norm _ _).symm
      | inr j => exact hv j
    simp_rw [hh]; rw [hsum]; simp
  have hafter : (∑ i, w i * ‖e.linear (z i)‖) =
      (∑ i, dist (e (a i)) (e (b i))) - (∑ j, l j * ‖e.linear (v j)‖) / 2 := by
    have hh i : ‖e.linear (z i)‖ = Sum.elim (fun i => dist (e (a i)) (e (b i))) (fun j => ‖e.linear
      (v j)‖) i := by
      cases i with
      | inl i =>
        change ‖e.linear (a i - b i)‖ = dist (e (a i)) (e (b i))
        rw [dist_eq_norm]
        exact congrArg norm (e.toAffineMap.linear_apply_vsub _ _)
      | inr j => rfl
    simp_rw [hh]; rw [hsum]
  have hsurf : (hmeasure 1).real (frontier P) = ∑ j, l j := by
    rw [← he, Measure.real, measure_iUnion hd hm, tsum_fintype, ENNReal.toReal_sum (fun j _ =>
      hfin j)]
    rfl
  let E : Space 2 ≃ₜ Space 2 := ⟨e.toEquiv, e.continuous_of_finiteDimensional,
    e.symm.continuous_of_finiteDimensional⟩
  have hhome : IsHomeomorph e := E.isHomeomorph
  have hf' : (hmeasure 1).real (frontier (e '' P))= ∑ j, l j * ‖e.linear (v j)‖ := by
    rw [← hhome.image_frontier, ← he, image_iUnion, Measure.real, measure_iUnion, tsum_fintype]
    · simp_rw [hi]
      rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), l, Measure.real,
        mul_comm]
    · exact fun i j hij => Set.disjoint_image_of_injective e.injective (hd hij)
    · exact fun i => E.measurableEmbedding.measurableSet_image.mpr (hm i)
  rw [hbefore, hafter, ← hsurf, ← hf'] at ht
  exact ht

end OpaqueSets
