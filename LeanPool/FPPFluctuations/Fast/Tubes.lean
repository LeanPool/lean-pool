/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Chain
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Separation of dilated segment tubes -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric Filter
open scoped ENNReal Pointwise

namespace FPPFluctuations.Fast

theorem fast_dist_smul {r : ℝ} (hr : 0 ≤ r) (x y : Pt 1) :
    dist (r • x) (r • y) = r * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, ← dist_eq_norm]

theorem fast_scaled_segment (r : ℝ) (x y : Pt 1) :
    (fun z : Pt 1 => r • z) '' segment ℝ x y = segment ℝ (r • x) (r • y) := by
  exact image_segment ℝ (r • LinearMap.id : Pt 1 →ₗ[ℝ] Pt 1).toAffineMap x y

private theorem fast_tube_point {r b : ℝ} {a d z : Pt 1}
    (hz : z ∈ fastSegmentTube (r • a) (r • d) b) :
    ∃ x ∈ segment ℝ a d, dist z (r • x) ≤ b := by
  obtain ⟨y, hy, v, hv, h⟩ := hz
  rw [← fast_scaled_segment] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, hx, ?_⟩
  rw [← h, dist_eq_norm, add_sub_cancel_left]
  exact mem_closedBall_zero_iff.mp hv

private theorem fast_dist_to_tube_eventually {a d a' d' : Pt 1}
    (h : Disjoint (segment ℝ a d) (segment ℝ a' d')) (b : ℝ) :
    ∀ᶠ r : ℝ in atTop, Disjoint (fastSegmentTube (r • a) (r • d) b)
      (fastSegmentTube (r • a') (r • d') b) := by
  have hc (x y : Pt 1) : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨e, he, hsep⟩ := exists_pos_forall_lt_edist (hc a d) (hc a' d').isClosed h
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (2 * b / (e : ℝ))] with r hr hbr
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x, hx, hxz⟩ := fast_tube_point hz
  obtain ⟨y, hy, hyz⟩ := fast_tube_point hz'
  have hxy : (e : ℝ) < dist x y := by
    refine lt_of_not_ge fun hle => (not_le_of_gt (hsep x hx y hy)) ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  have hdist := dist_triangle (r • x) z (r • y)
  rw [fast_dist_smul hr.le, dist_comm (r • x) z] at hdist
  linarith only [hdist, hxz, hyz, (div_lt_iff₀ he').mp hbr, mul_lt_mul_of_pos_left hxy hr]

/-- At sufficiently large dilation, fixed-width tubes of disjoint compact segments are disjoint. -/
theorem fast_tubes_disjoint_eventually {ι : Type} [Finite ι] (a d : ι → Pt 1)
    (h : Pairwise (Function.onFun Disjoint fun i => segment ℝ (a i) (d i))) (b : ℝ) :
    ∀ᶠ r : ℝ in atTop, Pairwise (Function.onFun Disjoint
      fun i => fastSegmentTube (r • a i) (r • d i) b) := by
  simp only [Pairwise, Function.onFun, eventually_all]
  intro i j hij
  exact fast_dist_to_tube_eventually (h hij) b

/-- A fixed-width tube fits inside the ball when its undilated endpoints have a fixed margin. -/
theorem fast_tube_subset_ball {a d : Pt 1} {r b ε : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ 1 - ε) (hd : ‖d‖ ≤ 1 - ε) (hb : b ≤ r * ε) :
    fastSegmentTube (r • a) (r • d) b ⊆ closedBall 0 r := by
  intro z hz
  obtain ⟨x, hx, hxz⟩ := fast_tube_point hz
  have hxn : ‖x‖ ≤ 1 - ε := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0 : Pt 1) (1 - ε)).segment_subset
      (mem_closedBall_zero_iff.mpr ha) (mem_closedBall_zero_iff.mpr hd) hx)
  have hz0 := dist_triangle z (r • x) 0
  rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at hz0
  exact mem_closedBall_zero_iff.mpr
    (by linarith only [hz0, hxz, mul_le_mul_of_nonneg_left hxn hr, hb])

end FPPFluctuations.Fast
