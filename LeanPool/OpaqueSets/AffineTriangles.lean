/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.TriangleTransport
public import LeanPool.OpaqueSets.EquilateralInfimum

/-! An explicit positive Jones gap for every affine image of the unit equilateral
triangle, for the unrestricted barrier infimum. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory PlanarOpaqueSets
open scoped ENNReal

private theorem affine_eq_add {e : Space 2 ≃ᵃ[ℝ] Space 2} (p v : Space 2) :
    e (p + v) = e p + e.linear v := by
  rw [add_comm p v, add_comm (e p)]
  exact e.map_vadd p v

theorem pullback_segment_opacity {ι : Type*} (e : Space 2 ≃ᵃ[ℝ] Space 2)
    (a b : ι → Space 2) {K : Set (Space 2)}
    (hop : BlocksLines (e '' K) (⋃ i, segment ℝ (a i) (b i))) :
    BlocksLines K (⋃ i, segment ℝ (e.symm (a i)) (e.symm (b i))) := by
  intro p hp v hv
  obtain ⟨t, ht⟩ := hop (e p) ⟨p, hp, rfl⟩ (e.linear v) (fun h => hv
    (e.linear.injective (h.trans (map_zero e.linear).symm)))
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  have he : e (p + t • v) = e p + t • e.linear v := by rw [affine_eq_add, map_smul]
  rw [← he] at hi
  have him := mem_image_of_mem e.symm hi
  rw [e.symm_apply_apply] at him
  have hmap : e.symm '' segment ℝ (a i) (b i) = segment ℝ (e.symm (a i)) (e.symm (b i)) :=
    image_segment ℝ e.symm.toAffineMap _ _
  rw [hmap] at him
  exact ⟨t, mem_iUnion.mpr ⟨i, him⟩⟩

theorem triangle_frontier_cost (e : Space 2 ≃ᵃ[ℝ] Space 2)
    (p q r : Space 2) {K : Set (Space 2)}
    (h : frontier K ⊆ (segment ℝ p q ∪ segment ℝ q r) ∪ segment ℝ p r) :
    (hmeasure 1).real (frontier (e '' K)) ≤ dist (e p) (e q) + dist (e q) (e r) + dist (e r)
      (e p) := by
  let H : Space 2 ≃ₜ Space 2 :=
    ⟨e.toEquiv, e.continuous_of_finiteDimensional, e.symm.continuous_of_finiteDimensional⟩
  have hfr : e '' frontier K = frontier (e '' K) := H.image_frontier K
  have he (a b : Space 2) : e '' segment ℝ a b = segment ℝ (e a) (e b) :=
    image_segment ℝ e.toAffineMap a b
  have hh := image_mono (f := e) h
  rw [hfr, image_union, image_union, he, he, he] at hh
  have hm := (measure_mono (μ := hmeasure 1) hh).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  simp only [hmeasure_segment] at hm
  have hfin : edist (e p) (e q) + edist (e q) (e r) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩
  have hv := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, edist_ne_top _ _⟩) hm
  rw [ENNReal.toReal_add hfin (edist_ne_top _ _),
    ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _)] at hv
  simpa only [Measure.real, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    dist_comm (e p) (e r)] using hv

/-- The edge-sum bound on an arbitrary finite segment barrier, with its actual
three-sided target. The factor holds for every lower bound on the least
singular value furnished in dual coordinates. -/
theorem affine_equilateral_segment_sum_lower {ι : Type*} [Fintype ι]
    (e : Space 2 ≃ᵃ[ℝ] Space 2) (a b : ι → Space 2)
    (hop : BlocksLines (e '' unitEquilateralTriangle) (⋃ i, segment ℝ (a i) (b i)))
    {s : ℝ} (hs : 0 < s) (hmin : ∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) :
    (hmeasure 1).real (frontier (e '' unitEquilateralTriangle)) / 2 +
      (s ^ 3 / |e.linear.toLinearMap.det|) * (166 / 10 ^ 6) ≤ ∑ i, dist (a i) (b i) := by
  let p := mkE2 0 0
  let q := mkE2 1 0
  let r := mkE2 (1 / 2) (Real.sqrt 3 / 2)
  let a' := fun i => e.symm (a i)
  let b' := fun i => e.symm (b i)
  have hpop := pullback_segment_opacity e a b hop
  have hK : Convex ℝ unitEquilateralTriangle := convex_convexHull _ _
  have hmem : ({p, q, r} : Set (Space 2)) ⊆ unitEquilateralTriangle := subset_convexHull ℝ _
  have hp := hmem (show p ∈ ({p, q, r} : Set _) by simp)
  have hq := hmem (show q ∈ ({p, q, r} : Set _) by simp)
  have hr := hmem (show r ∈ ({p, q, r} : Set _) by simp)
  obtain ⟨hedges, hpq, hqr, hpr⟩ := equilateral_edge_data
  have hfr := triangle_frontier_cost e p q r hedges
  have hseed := finite_equilateral_barrier_lower (Finset.univ : Finset ι) a' b' (by simpa [a', b']
    using hpop)
  simp only [Finset.mem_univ, iUnion_true] at hseed
  have hc := hseed.trans (measure_iUnion_fintype_le (hmeasure 1) (fun i => segment ℝ (a' i) (b' i)))
  simp only [hmeasure_segment] at hc
  have hlen := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => edist_ne_top _ _) hc
  rw [ENNReal.toReal_sum (fun i _ => edist_ne_top (a' i) (b' i))] at hlen
  have hseed' : 3 / 2 + 166 / 10 ^ 6 ≤ ∑ i, dist (a' i) (b' i) := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2 + 166 / 10 ^ 6),
      edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hlen
  have h := triangle_segment_excess_transport hK a' b' hpop p q r hp hq hr e.linear hs hmin
  have he (x y : Space 2) : e.linear (x - y) = e x - e y := e.toAffineMap.linear_apply_vsub x y
  simp only [he, ← dist_eq_norm] at h
  simp only [a', b', e.apply_symm_apply] at h
  change dist p q = 1 at hpq
  change dist q r = 1 at hqr
  change dist p r = 1 at hpr
  rw [hpq, hqr, dist_comm r p, hpr] at h
  have hfactor : 0 ≤ s ^ 3 / |e.linear.toLinearMap.det| := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hseed' hfactor
  dsimp only [a', b'] at hscaled
  nlinarith only [hscaled, hfr, h]

/-- The same bound in the unrestricted normalized Hausdorff formulation. -/
theorem affine_equilateral_jones_lower (e : Space 2 ≃ᵃ[ℝ] Space 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) :
    ENNReal.ofReal ((hmeasure 1).real (frontier (e '' unitEquilateralTriangle)) / 2 +
      (s ^ 3 / |e.linear.toLinearMap.det|) * (166 / 10 ^ 6)) ≤ barrierInf
        (e '' unitEquilateralTriangle) := by
  have hK := isCompact_unitEquilateralTriangle.image e.continuous_of_finiteDimensional
  rw [← rectangleInf_eq_barrierInf (m := 0) hK]
  apply le_sInf
  rintro z ⟨ι, I, F, hop, hf, rfl⟩
  choose f w hi hF using hf
  choose a b hsub hlen using fun i => planar_rectangle_segment (f i) (hi i) (w i)
  have hblock : BlocksLines (e '' unitEquilateralTriangle) (⋃ i, segment ℝ (a i) (b i)) := by
    intro p hp v hv
    obtain ⟨t, ht⟩ := hop p hp v hv
    obtain ⟨i, hq⟩ := mem_iUnion.mp ht
    exact ⟨t, mem_iUnion.mpr ⟨i, hsub i ((hF i) ▸ hq)⟩⟩
  have he (i) : edist (a i) (b i) = hmeasure 1 (F i) :=
    (hmeasure_segment _ _).symm.trans ((hlen i).trans (congrArg (hmeasure 1) (hF i).symm))
  have h := ENNReal.ofReal_le_ofReal (affine_equilateral_segment_sum_lower e a b hblock hs hmin)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at h
  simpa only [← edist_dist, he] using h

/-- Every invertible affine image of the equilateral triangle admits a strictly
positive numerical Jones excess, without a condition-number hypothesis. -/
theorem affine_equilateral_positive_excess (e : Space 2 ≃ᵃ[ℝ] Space 2) :
    ∃ g : ℝ, 0 < g ∧ ENNReal.ofReal ((hmeasure 1).real (frontier (e ''
      unitEquilateralTriangle)) / 2 + g) ≤
      barrierInf (e '' unitEquilateralTriangle) := by
  let L := (planarAdjoint e.linear).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let s := (1 + ‖L‖)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hm (x : Space 2) : ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖ := by
    have h := L.le_opNorm x
    have hb : ‖L‖ ≤ 1 + ‖L‖ := by linarith
    change ‖L x‖ ≤ s⁻¹ * ‖x‖
    simpa [s] using h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg x))
  refine ⟨s ^ 3 / |e.linear.toLinearMap.det| * (166 / 10 ^ 6),?_, affine_equilateral_jones_lower e
    hs hm⟩
  have hh := abs_pos.mpr e.linear.isUnit_det'.ne_zero
  positivity

/-- In ordinary real units the unrestricted Jones gap is bounded below for
every individual affine triangle. -/
theorem affine_equilateral_gap_pos (e : Space 2 ≃ᵃ[ℝ] Space 2) :
    0 < planarJonesGap (e '' unitEquilateralTriangle) := by
  let K := e '' unitEquilateralTriangle
  have hK : IsCompact K := isCompact_unitEquilateralTriangle.image e.continuous_of_finiteDimensional
  have hc : Convex ℝ K := (convex_convexHull ℝ _).affine_image e.toAffineMap
  have hn : K.Nonempty := (show unitEquilateralTriangle.Nonempty from
    ⟨mkE2 0 0, subset_convexHull ℝ _ (by simp)⟩).image e
  have hbar := (finite_planar_costs hK hn hc).1
  obtain ⟨g, hg, h⟩ := affine_equilateral_positive_excess e
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hbar).mp h
  change (hmeasure 1).real (frontier K) / 2 + g ≤ (barrierInf K).toReal at hreal
  change 0 < (barrierInf K).toReal - (hmeasure 1).real (frontier K) / 2
  linarith

/-- The extended-real statement uses the original normalized Hausdorff perimeter. -/
theorem affine_equilateral_jones_measure (e : Space 2 ≃ᵃ[ℝ] Space 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) :
    hmeasure 1 (frontier (e '' unitEquilateralTriangle)) / 2 +
      ENNReal.ofReal ((s ^ 3 / |e.linear.toLinearMap.det|) * (166 / 10 ^ 6)) ≤
      barrierInf (e '' unitEquilateralTriangle) := by
  let K := e '' unitEquilateralTriangle
  have hK : IsCompact K := isCompact_unitEquilateralTriangle.image e.continuous_of_finiteDimensional
  have hc : Convex ℝ K := (convex_convexHull ℝ _).affine_image e.toAffineMap
  have hn : K.Nonempty := (show unitEquilateralTriangle.Nonempty from
    ⟨mkE2 0 0, subset_convexHull ℝ _ (by simp)⟩).image e
  have hfinite := (finite_planar_costs hK hn hc).2
  have h := affine_equilateral_jones_lower e hs hmin
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
    Measure.real, ENNReal.ofReal_toReal hfinite] at h
  norm_num at h ⊢
  exact h

end OpaqueSets
