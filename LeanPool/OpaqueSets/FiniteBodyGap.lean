/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FiniteHaarLower
public import LeanPool.OpaqueSets.CenteredPolytopes
public import LeanPool.OpaqueSets.PlanarCompletion

/-! Uniform strictness for each fixed body, by compact planar normalization and finite coarea. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric Filter
open scoped ENNReal BigOperators Pointwise Topology

private theorem chart_center_distance {m : ℕ} (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (Q : FrameOrthogonal (m + 2)) (y : Space m) :
    dist (haarPlaneChart c U Q y 0) c ≤ ‖y‖ := by
  rw [haarPlaneChart_apply, dist_eq_norm, add_sub_cancel_right, U.symm.norm_map,
    LinearIsometryEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [frameJoin_norm_sq]

/-- Pointwise planar strictness alone implies a uniform positive gap for the
unrestricted infimum of each full-dimensional compact convex body. -/
theorem fixedBodyGap_of_planar_strict
    (hstrict : ∀ L : Set (Space 2), FullBody L → 0 < planarJonesGap L)
    {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K) :
    ∃ g : ℝ, 0 < g ∧ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  classical
  obtain ⟨c, r, R, hr, hR, hin, hout⟩ := fullBody_ball_radii hK
  let r₀ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  obtain ⟨t, ht, hcentral⟩ := uniform_planar_deficit_between_disks
    (R := R + r₀ / 2) (half_pos hr₀) hstrict
  let g := volume.real (closedBall (0 : Space m) (r₀ / 2)) * t
  have hg : 0 < g := mul_pos (ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : Space m) (half_pos hr₀)).ne' measure_closedBall_lt_top.ne)
      ht
  refine ⟨g, hg,?_⟩
  rw [← rectangleInf_eq_barrierInf hK.1]
  apply le_sInf
  rintro M ⟨ι, I, F, hop, hF, rfl⟩
  let : Fintype ι := I
  have hface i : hmeasure (m + 1) (F i) ≠ ∞ := by
    obtain ⟨f, w, hi, he⟩ := hF i
    rw [he]
    exact rectangle_measure_ne_top f hi w
  have hsum : (∑ i, hmeasure (m + 1) (F i)) ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => hface i)
  let B := ⋃ i, F i
  let S := (hmeasure (m + 1)).real (frontier K)
  have hb := measure_iUnion_fintype_le (hmeasure (m + 1)) F
  have hfinite : hmeasure (m + 1) B ≠ ∞ := ne_top_of_le_ne_top hsum hb
  have hc : c ∈ interior K := interior_mono hin (ball_subset_interior_closedBall (mem_ball_self hr))
  have hstep (v : ℝ) (hv : 1 / 2 < v) (hv1 : v < 1) :
      g + v ^ (m + 1) * S / 2 ≤ (hmeasure (m + 1)).real B := by
    have hv0 : 0 < v := by linarith
    obtain ⟨V, hs, hb'⟩ := polytope_at_center hK c hc v hv0 hv1
    let P := convexHull ℝ (V : Set (Space (m + 2)))
    have hP := fullBody_of_contracted_subset hK V c hv0 hs
    have hball : closedBall c r₀ ⊆ P := by
      intro y hy
      let x := v⁻¹ • (y - c) + c
      have hx : dist x c ≤ r := by
        rw [dist_eq_norm, show x - c = v⁻¹ • (y - c) by simp [x], norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv0), ← div_eq_inv_mul, div_le_iff₀ hv0]
        have hz : ‖y - c‖ ≤ r / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
        exact hz.trans (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hv.le)])
      refine hs ⟨x, hin (mem_closedBall.mpr hx),?_⟩
      change v • (x - c) + c = y
      simp [x, smul_smul, hv0.ne']
    let U := LinearIsometryEquiv.refl ℝ (Space (m + 2))
    have hbp : BlocksLines P B := fun p hp => hop p (hb' hp)
    have hco := finite_polytope_coarea V hP F hF c U hfinite
    have hgap := competitor_gap_of_central_sections (orthogonalHaar (m + 2)) c hr₀ ht hball
      (hb'.trans hout) hstrict hcentral (haarPlaneChart c U) (chart_center_distance c U) hbp hco
    have hsurf := contracted_surface hK hP c hv0 hs
    change g ≤ (hmeasure (m + 1)).real B - (hmeasure (m + 1)).real (frontier P) / 2 at hgap
    change v ^ (m + 1) * S ≤ (hmeasure (m + 1)).real (frontier P) at hsurf
    linarith
  have hlim : Tendsto (fun v : ℝ => g + v ^ (m + 1) * S / 2) (𝓝[<] 1) (𝓝 (g + S / 2)) := by
    have hc' : Continuous (fun v : ℝ => g + v ^ (m + 1) * S / 2) := by fun_prop
    have hvalue : g + (1 : ℝ) ^ (m + 1) * S / 2 = g + S / 2 := by simp
    rw [← hvalue]
    exact hc'.continuousAt.continuousWithinAt
  have hfinal : g + S / 2 ≤ (hmeasure (m + 1)).real B := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with v hv1 hv
    exact hstep v hv hv1
  have hsurfFinite := fullBody_surface_finite hK
  have hhalf : hmeasure (m + 1) (frontier K) / 2 ≠ ∞ := by finiteness
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hhalf, ENNReal.ofReal_ne_top⟩) hsum).mp
  rw [ENNReal.toReal_add hhalf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hg.le,
    ENNReal.toReal_div,
    ENNReal.toReal_ofNat, add_comm]
  exact hfinal.trans (ENNReal.toReal_mono hsum hb)

end OpaqueSets
