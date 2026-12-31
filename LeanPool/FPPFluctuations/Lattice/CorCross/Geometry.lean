/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorCover.Interpolant
import LeanPool.FPPFluctuations.Lattice.CorTube.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! Chart bounds for the orientation and enumeration of corridor crossings. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corCross_radius_smul (k : ℤ) (t : ℝ) (x : Pt 1) :
    corPointRadius k (t • x) = |t| * corPointRadius k x := by
  simp only [corPointRadius_eq_max, map_smul, smul_eq_mul, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg t)).symm

theorem corCross_radius_le_norm {k : ℤ} (hk : |k| ≤ 1) (x : Pt 1) :
    corPointRadius k x ≤ 2 * ‖x‖ := by
  have hk' : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
  unfold corPointRadius
  refine max_le ?_ ((stripCompare_abs_snd_le_norm x).trans (by linarith [norm_nonneg x]))
  calc
    |x.fst + (k : ℝ) * x.snd 0| ≤ |x.fst| + |(k : ℝ)| * |x.snd 0| := by
      simpa only [abs_mul] using abs_add_le x.fst ((k : ℝ) * x.snd 0)
    _ ≤ ‖x‖ + ‖x‖ := add_le_add (stripCompare_abs_fst_le_norm x)
      ((mul_le_of_le_one_left (abs_nonneg _) hk').trans (stripCompare_abs_snd_le_norm x))
    _ = _ := by ring

private theorem corCross_norm_le_radius {k : ℤ} (hk : |k| ≤ 1) (x : Pt 1) :
    ‖x‖ ≤ 3 * corPointRadius k x := by
  have hk' : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
  have hn : ‖x‖ ≤ |x.fst| + |x.snd 0| := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith only [sq_abs x.fst, sq_abs (x.snd 0), mul_nonneg (abs_nonneg x.fst) (abs_nonneg
      (x.snd 0))]
  have hf : |x.fst| ≤ 2 * corPointRadius k x := by
    calc
      |x.fst| = |(x.fst + (k : ℝ) * x.snd 0) - (k : ℝ) * x.snd 0| :=
        congrArg abs (add_sub_cancel_right _ _).symm
      _ ≤ |x.fst + (k : ℝ) * x.snd 0| + |(k : ℝ)| * |x.snd 0| := by
        rw [sub_eq_add_neg]
        simpa only [abs_neg, abs_mul] using abs_add_le (x.fst + (k : ℝ) * x.snd 0)
          (-((k : ℝ) * x.snd 0))
      _ ≤ corPointRadius k x + corPointRadius k x :=
        add_le_add (le_max_left _ _)
          ((mul_le_of_le_one_left (abs_nonneg _) hk').trans (le_max_right _ _))
      _ = _ := by ring
  linarith only [hn, hf, show |x.snd 0| ≤ corPointRadius k x from le_max_right _ _]

private theorem corCross_chord_cost_of_order (μ : PtNorm 1) {B : ℝ}
    (hB : 0 ≤ B) (hμ : ∀ x : Pt 1, μ.val x ≤ B * ‖x‖)
    {k : ℤ} (hk : |k| ≤ 1) {z u v : Vertex 1} {h s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
    (hu : corPointRadius k (point u - s • point z) ≤ h)
    (hv : corPointRadius k (point v - t • point z) ≤ h) :
    μ.val (point (v - u)) + μ.val (point (z - (v - u))) ≤ μ.val (point z) + (12 * B) * h := by
  let e := (point v - t • point z) - (point u - s • point z)
  have he : ‖e‖ ≤ 6 * h := by
    have hu' := (corCross_norm_le_radius hk (point u - s • point z)).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))
    have hv' := (corCross_norm_le_radius hk (point v - t • point z)).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))
    exact (norm_sub_le _ _).trans (by linarith only [hu', hv'])
  have hm : μ.val e ≤ B * (6 * h) := (hμ e).trans (mul_le_mul_of_nonneg_left he hB)
  have hq : point (v - u) = (t - s) • point z + e := by
    rw [point_sub, sub_smul]
    dsimp only [e]
    abel
  have hd : point (z - (v - u)) = (1 - (t - s)) • point z + -e := by
    rw [point_sub, hq, sub_smul (1 : ℝ), one_smul]
    abel
  have hq' := map_add_le_add μ.val ((t - s) • point z) e
  have hd' := map_add_le_add μ.val ((1 - (t - s)) • point z) (-e)
  rw [← hq, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr hst)] at hq'
  rw [← hd, map_smul_eq_mul, Real.norm_of_nonneg (by linarith only [hs, ht]), map_neg_eq_map]
    at hd'
  linarith only [hq', hd', hm]

/-- At least one orientation of each pair of tube endpoints admits a cheap
completion parallel to the chord, up to the transverse error. -/
theorem corCross_chord_cost (μ : PtNorm 1) {B : ℝ}
    (hB : 0 ≤ B) (hμ : ∀ x : Pt 1, μ.val x ≤ B * ‖x‖)
    {k : ℤ} (hk : |k| ≤ 1) {z u v : Vertex 1} {h : ℝ}
    (hu : u ∈ corTube k z h) (hv : v ∈ corTube k z h) :
    μ.val (point (v - u)) + μ.val (point (z - (v - u))) ≤ μ.val (point z) + (12 * B) * h ∨
      μ.val (point (u - v)) + μ.val (point (z - (u - v))) ≤ μ.val (point z) + (12 * B) * h := by
  obtain ⟨s, hs, hu⟩ := hu
  obtain ⟨t, ht, hv⟩ := hv
  rcases le_total s t with hst | hts
  · exact Or.inl (corCross_chord_cost_of_order μ hB hμ hk hs.1 ht.2 hst hu hv)
  · exact Or.inr (corCross_chord_cost_of_order μ hB hμ hk ht.1 hs.2 hts hv hu)

theorem corCross_tube_subset_box {k : ℤ} {z : Vertex 1} {h : ℝ}
    (hh : h ≤ corRadius k z) :
    corTube k z h ⊆ corBox k 0 (2 * corRadius k z) := by
  rintro x ⟨t, ht, hx⟩
  have h' : corPointRadius k (t • point z) ≤ corRadius k z := by
    rw [corCross_radius_smul, corPointRadius_point, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht.2
  have he : point x = (point x - t • point z) + t • point z := (sub_add_cancel _ _).symm
  have H := (corTube_radius_add_le k (point x - t • point z) (t • point z)).trans
    (add_le_add hx h')
  rw [← he, corPointRadius_point] at H
  have hc : (corRadius k x : ℝ) ≤ ((2 * corRadius k z : ℕ) : ℝ) := by
    push_cast
    linarith only [H, hh]
  simpa only [corBox, mem_ofPred_eq, sub_zero] using
    (Nat.cast_le.mp hc : corRadius k x ≤ 2 * corRadius k z)

end FPPLattice
