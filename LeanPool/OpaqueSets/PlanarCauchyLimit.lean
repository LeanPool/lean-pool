/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.CenteredPolytopes
public import LeanPool.OpaqueSets.External.Tanaka.Defs

/-! The planar Cauchy perimeter inequality passes from polygons to all
convex bodies by inner homothetic approximation. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric Filter PlanarOpaqueSets
open scoped Topology ENNReal

/-- Each angular shadow is at most the diameter, so its integral over a
half-turn is finite for bounded sets, with the exact upper factor π. -/
theorem planar_projection_integral_le (K : Set (Space 2)) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)) ≤ ediam K * ENNReal.ofReal Real.pi := by
  have hproj (θ : ℝ) : LipschitzWith 1 (proj θ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← proj_sub, Real.norm_eq_abs] using
      (show |proj θ (x - y)| ≤ ‖x - y‖ from abs_proj_le_norm θ _)
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) Real.pi, ediam K := lintegral_mono fun θ =>
      (Real.volume_le_diam _).trans (by simpa using (hproj θ).ediam_image_le K)
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]

theorem planar_projection_integral_ne_top {K : Set (Space 2)} (hb : Bornology.IsBounded K) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hb.ediam_ne_top ENNReal.ofReal_ne_top)
    (planar_projection_integral_le K)

/-- Every genuine polygonal Cauchy inequality for finite vertex hulls extends
to arbitrary full-dimensional compact convex bodies in the plane. -/
theorem planar_cauchy_of_polytopes
    (hpoly : ∀ (V : Finset (Space 2)), FullBody (convexHull ℝ (V : Set (Space 2))) →
      hmeasure 1 (frontier (convexHull ℝ (V : Set (Space 2)))) ≤
        ∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' convexHull ℝ (V : Set (Space 2))))
    {K : Set (Space 2)} (hK : FullBody K) :
    hmeasure 1 (frontier K) ≤ ∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K) := by
  let A := ∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)
  let L := (hmeasure 1).real (frontier K)
  have hfin : A ≠ ∞ := planar_projection_integral_ne_top hK.1.isBounded
  obtain ⟨c, hc⟩ := hK.2.2
  have hstep (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : t * L ≤ A.toReal := by
    obtain ⟨V, hsmall, hbig⟩ := polytope_at_center hK c hc t ht ht1
    have hP := fullBody_of_contracted_subset hK V c ht hsmall
    have hle := (hpoly V hP).trans
      (show (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' convexHull ℝ (V : Set (Space 2))))
        ≤ A from
        lintegral_mono fun θ => measure_mono (image_mono hbig))
    have hS := contracted_surface (m := 0) hK hP c ht hsmall
    have hS' : t * L ≤ (hmeasure 1).real (frontier (convexHull ℝ (V : Set (Space 2)))) := by
      simpa only [Nat.zero_add, pow_one, L] using hS
    exact hS'.trans (ENNReal.toReal_mono hfin hle)
  have hlim : Tendsto (fun t : ℝ => t * L) (𝓝[<] 1) (𝓝 L) := by
    have hf : Continuous (fun t : ℝ => t * L) := continuous_id.mul continuous_const
    have hh := (hf.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    change Tendsto (fun t : ℝ => t * L) (𝓝[<] 1) (𝓝 (1 * L)) at hh
    simpa only [one_mul] using hh
  apply (ENNReal.toReal_le_toReal (fullBody_surface_finite (m := 0) hK) hfin).mp
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hp
  exact hstep t hp ht

theorem planar_cauchy_real_of_polytopes
    (hpoly : ∀ (V : Finset (Space 2)), FullBody (convexHull ℝ (V : Set (Space 2))) →
      hmeasure 1 (frontier (convexHull ℝ (V : Set (Space 2)))) ≤
        ∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' convexHull ℝ (V : Set (Space 2))))
    {K : Set (Space 2)} (hK : FullBody K) :
    (hmeasure 1).real (frontier K) ≤ (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal :=
  ENNReal.toReal_mono (planar_projection_integral_ne_top hK.1.isBounded)
    (planar_cauchy_of_polytopes hpoly hK)

end OpaqueSets
