/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
public import LeanPool.FPPFluctuations.Lattice.CorErase.Costs
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale

/-! Geometric consequences of the old field's coarse certificates. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corErase_radius_symm (k : ℤ) (x y : Vertex 1) :
    corRadius k (x - y) = corRadius k (y - x) := by
  simp only [corRadius, corColumn_sub, Prod.snd_sub, Pi.sub_apply]
  have h (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
    rw [← Int.natAbs_neg (a - b), neg_sub]
  rw [h (corColumn k x), h (x.2 0)]

theorem corErase_radius_self (k : ℤ) (p : Vertex 1) : corRadius k (p - p) = 0 := by
  simp [corRadius, corColumn]

theorem corErase_radius_le_norm {k : ℤ} (hk : |k| ≤ 1) (z : Vertex 1) :
    (corRadius k z : ℝ) ≤ 2 * ‖point z‖ := by
  have hc : (corColumn k z).natAbs ≤ z.1.natAbs + (z.2 0).natAbs := by
    unfold corColumn
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul]
    have hk' : k.natAbs ≤ 1 := by obtain ⟨hl, hu⟩ := abs_le.mp hk; omega
    apply Nat.add_le_add_left
    simpa only [one_mul] using Nat.mul_le_mul_right (z.2 0).natAbs hk'
  have hr : corRadius k z ≤ l1Dist 0 z := by
    change max (corColumn k z).natAbs (z.2 0).natAbs ≤
      (0 - z.1).natAbs + ∑ i : Fin 1, (0 - z.2 i).natAbs
    simp only [Fin.sum_univ_one, zero_sub, Int.natAbs_neg]
    exact max_le hc (Nat.le_add_left _ _)
  have hl : (l1Dist 0 z : ℝ) ≤ 2 * ‖point z‖ := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using l1Dist_zero_le_norm_point z
  exact (by exact_mod_cast hr : (corRadius k z : ℝ) ≤ l1Dist 0 z).trans hl

theorem corErase_radius_vtx (k l i : ℤ) (p : Vertex 1) :
    corRadius k (corVtx k l i - p) = max (l - corColumn k p).natAbs (i - p.2 0).natAbs := by
  simp only [corRadius, corColumn_sub, corColumn_corVtx, Prod.snd_sub, Pi.sub_apply, corVtx_height]

theorem corErase_point_chart_sub (k : ℤ) (x y : Vertex 1) :
    point (y - x) = (((corColumn k y : ℝ) - corColumn k x) • pt2 1 0) +
      (((y.2 0 : ℝ) - x.2 0) • point (corVtx k 0 1)) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change ((y.1 - x.1 : ℤ) : ℝ) =
      ((corColumn k y : ℝ) - corColumn k x) * 1 +
        ((y.2 0 : ℝ) - x.2 0) * (((0 - k * 1 : ℤ) : ℝ))
    simp only [corColumn, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_zero, Int.cast_one]
    ring
  · apply PiLp.ext
    intro i
    rw [Subsingleton.elim i 0]
    change ((y.2 0 - x.2 0 : ℤ) : ℝ) =
      ((corColumn k y : ℝ) - corColumn k x) * 0 + ((y.2 0 : ℝ) - x.2 0) * ((1 : ℤ) : ℝ)
    simp only [Int.cast_sub, Int.cast_one, mul_zero, mul_one, zero_add]

theorem corErase_vertical_le_norm_add (μ : PtNorm 1) (k : ℤ) (x y : Vertex 1) :
    corVertical μ k * |(y.2 0 : ℝ) - x.2 0| ≤
      μ.val (point (y - x)) + μ.val (pt2 1 0) * |(corColumn k y : ℝ) - corColumn k x| := by
  let a := (corColumn k y : ℝ) - corColumn k x
  let b := (y.2 0 : ℝ) - x.2 0
  have h := map_add_le_add μ.val (point (y - x)) (-(a • pt2 1 0))
  rw [show point (y - x) + -(a • pt2 1 0) = b • point (corVtx k 0 1) by
      rw [corErase_point_chart_sub k x y]
      change a • pt2 1 0 + b • point (corVtx k 0 1) + -(a • pt2 1 0) = _
      abel,
    map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa only [corVertical, a, b, mul_comm] using h

theorem corErase_regular_dist_bounds {μ : PtNorm 1} {k N : ℤ} {ε C : ℝ}
    {K r s : ℕ} {ω : Config 1} {p x y : Vertex 1} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (hK : 2 ≤ K) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hreg : corRegularAbove μ k N ε C K ω p r)
    (hrs : r ≤ s) (hs : 1 ≤ s) (hx : x ∈ corBox k p s) (hy : y ∈ corBox k p s)
    (hxs : corInStrip k 0 N x) (hys : corInStrip k 0 N y) :
    μ.val (point (y - x)) - 2 * ε * s ≤ corEraseDist k N ω x y ∧
      corEraseDist k N ω x y ≤ 2 * C * s := by
  obtain ⟨hl, hu⟩ := corRegularAbove_time_bounds hk hK hε hC hreg hrs hs hx hy hxs hys
  constructor
  · rw [← corErase_dist_coe hk hN ω hxs hys, EReal.coe_le_coe_iff] at hl
    exact hl
  · have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hu
    rw [← corErase_dist_coe hk hN ω hxs hys, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity), EReal.coe_le_coe_iff] at h
    exact h

theorem corErase_crosses_radius {k : ℤ} (hk : |k| ≤ 1) {p x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) {b : ℕ}
    (hx : corRadius k (x - p) ≤ b) (hy : b ≤ corRadius k (y - p)) :
    ∃ z ∈ γ.support, corRadius k (z - p) = b := by
  induction γ with
  | nil => exact ⟨_, Walk.start_mem_support _, le_antisymm hx hy⟩
  | @cons x u y h γ ih =>
    by_cases hu : corRadius k (u - p) ≤ b
    · obtain ⟨z, hz, he⟩ := ih hu hy
      exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
    · have hstep := corCoarse_radius_sub_le_add k p x u
      rw [corRadius_eq_one_of_adj hk h] at hstep
      exact ⟨x, Walk.start_mem_support _, by omega⟩

end FPPLattice
