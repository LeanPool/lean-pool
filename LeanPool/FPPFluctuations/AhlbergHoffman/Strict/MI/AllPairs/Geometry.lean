/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Endpoints
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.Rate.Lattice

/-!
# Deterministic metric-graph lower-bound transfer

Removing partial end traversals costs only two unit-edge shape norms, irrespective of the
random edge weights.
-/

@[expose] public noncomputable section

open Set unitInterval
open scoped NNReal

namespace AhlbergHoffman.Strict.AllPairs

theorem muMax_nonneg (μ : PlaneNorm) : 0 ≤ muMax μ :=
  (apply_nonneg μ.val _).trans (le_max_left _ _)

theorem seminorm_le_muMax (μ : PlaneNorm) (x : Plane) : μ.val x ≤ muMax μ * planeL1 x := by
  have he0 : Convex.e0 = toPlane (1, 0) := by apply (Convex.eq_iff _ _).2; simp [Convex.e0, toPlane]
  have he1 : Convex.e1 = toPlane (0, 1) := by apply (Convex.eq_iff _ _).2; simp [Convex.e1, toPlane]
  calc μ.val x = μ.val (x 0 • Convex.e0 + x 1 • Convex.e1) := by rw [← Convex.decomp x]
    _ ≤ μ.val (x 0 • Convex.e0) + μ.val (x 1 • Convex.e1) := map_add_le_add _ _ _
    _ = |x 0| * μ.val (toPlane (1, 0)) + |x 1| * μ.val (toPlane (0, 1)) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1]
    _ ≤ |x 0| * muMax μ + |x 1| * muMax μ := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ = _ := by unfold planeL1; ring

theorem planeL1_adj {u v : ℤ × ℤ} (h : grid.Adj u v) : planeL1 (toPlane v - toPlane u) = 1 := by
  have h' : Planar.squareLattice.Adj u v := by rwa [← Glue.grid_eq_squareLattice]
  have hh := Planar.squareLattice_adj.1 h'
  have hh' : |v.1 - u.1| + |v.2 - u.2| = 1 := by
    simpa only [abs_sub_comm] using hh
  change |(v.1 : ℝ) - (u.1 : ℝ)| + |(v.2 : ℝ) - (u.2 : ℝ)| = 1
  exact_mod_cast hh'

theorem seminorm_adj_le (μ : PlaneNorm) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    μ.val (toPlane v - toPlane u) ≤ muMax μ := by
  simpa only [planeL1_adj h, mul_one] using seminorm_le_muMax μ (toPlane v - toPlane u)

theorem representation_start_distance_le (μ : PlaneNorm) {x : MetricGraphPoint}
    (r : MetricGraph.Representation x) : μ.val (x.val - toPlane r.startVertex) ≤ muMax μ := by
  have heq : x.val - toPlane r.startVertex =
      (r.fraction : ℝ) • (toPlane r.endVertex - toPlane r.startVertex) := by
    rw [r.point_eq, AffineMap.lineMap_apply_module']
    abel
  rw [heq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg r.fraction.property.1]
  exact (mul_le_mul_of_nonneg_left (seminorm_adj_le μ r.adjacent) r.fraction.property.1).trans
    (mul_le_of_le_one_left (muMax_nonneg μ) r.fraction.property.2)

theorem representation_end_distance_le (μ : PlaneNorm) {x : MetricGraphPoint}
    (r : MetricGraph.Representation x) : μ.val (x.val - toPlane r.endVertex) ≤ muMax μ := by
  have heq : x.val - toPlane r.endVertex =
      (1 - (r.fraction : ℝ)) • (toPlane r.startVertex - toPlane r.endVertex) := by
    rw [r.point_eq, AffineMap.lineMap_apply_module]
    module
  rw [heq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 r.fraction.property.2)]
  exact (mul_le_mul_of_nonneg_left (seminorm_adj_le μ r.adjacent.symm)
      (sub_nonneg.2 r.fraction.property.2)).trans
    (mul_le_of_le_one_left (muMax_nonneg μ) (by linarith only [r.fraction.property.1]))

theorem representation_endpoint_distance_le (μ : PlaneNorm) {x : MetricGraphPoint}
    (r : MetricGraph.Representation x) {u : ℤ × ℤ}
    (hu : u = r.startVertex ∨ u = r.endVertex) : μ.val (x.val - toPlane u) ≤ muMax μ := by
  rcases hu with rfl | rfl
  · exact representation_start_distance_le μ r
  · exact representation_end_distance_le μ r

theorem norm_comparison_endpoints (μ : PlaneNorm) {x y : MetricGraphPoint}
    (rx : MetricGraph.Representation x) (ry : MetricGraph.Representation y)
    {u v : ℤ × ℤ} (hu : u = rx.startVertex ∨ u = rx.endVertex)
    (hv : v = ry.startVertex ∨ v = ry.endVertex) :
    μ.val (y.val - x.val) ≤ μ.val (toPlane v - toPlane u) + 2 * muMax μ := by
  have hx := representation_endpoint_distance_le μ rx hu
  have hy := representation_endpoint_distance_le μ ry hv
  have heq : y.val - x.val = (y.val - toPlane v) +
      (toPlane v - toPlane u) + (toPlane u - x.val) := by abel
  have h : μ.val ((y.val - toPlane v) + (toPlane v - toPlane u) + (toPlane u - x.val)) ≤
      μ.val (y.val - toPlane v) + μ.val (toPlane v - toPlane u) + μ.val (toPlane u - x.val) :=
    (map_add_le_add μ.val _ _).trans (add_le_add (map_add_le_add μ.val _ _) le_rfl)
  rw [heq]
  have hneg : μ.val (toPlane u - x.val) = μ.val (x.val - toPlane u) := by
    rw [← neg_sub x.val (toPlane u), map_neg_eq_map]
  rw [hneg] at h
  linarith only [h, hx, hy]

/-- A common vertex lower bound transfers to the two actual fractional endpoints. -/
theorem metricGraph_lower_of_vertex_lower (μ : PlaneNorm) (ω : Config)
    {x y : MetricGraphPoint} (rx : MetricGraph.Representation x) (ry : MetricGraph.Representation y)
    {t : ℝ} (ht : 0 ≤ t)
    (hvertex : ∀ u v : ℤ × ℤ, (u = rx.startVertex ∨ u = rx.endVertex) →
      (v = ry.startVertex ∨ v = ry.endVertex) →
      μ.val (toPlane v - toPlane u) - t ≤ (passageTime ω u v : ℝ)) :
    μ.val (y.val - x.val) - t - 2 * muMax μ ≤ (metricGraphPassageTime ω x y : ℝ) := by
  by_cases he : s(rx.startVertex, rx.endVertex) = s(ry.startVertex, ry.endVertex)
  · have hseg := MetricGraph.segment_eq_of_edge_eq he
    have hy : y.val ∈ segment ℝ (toPlane rx.startVertex) (toPlane rx.endVertex) := by
      rw [hseg, ry.point_eq]
      exact lineMap_mem_segment ℝ _ _ ry.fraction.property
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨s, hs, hsy⟩ := hy
    have hd : y.val - x.val = (s - (rx.fraction : ℝ)) •
        (toPlane rx.endVertex - toPlane rx.startVertex) := by
      rw [← hsy, rx.point_eq, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      module
    have habs : |s - (rx.fraction : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith only [hs.1,
      rx.fraction.property.2],
      by linarith only [hs.2, rx.fraction.property.1]⟩
    have hmu : μ.val (y.val - x.val) ≤ muMax μ := by
      rw [hd, map_smul_eq_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (seminorm_adj_le μ rx.adjacent) (abs_nonneg _)).trans
        (mul_le_of_le_one_left (muMax_nonneg μ) habs)
    have hT : 0 ≤ (metricGraphPassageTime ω x y : ℝ) := NNReal.coe_nonneg _
    linarith only [hmu, ht, muMax_nonneg μ, hT]
  · have hm : min (min (passageTime ω rx.startVertex ry.startVertex)
        (passageTime ω rx.startVertex ry.endVertex))
        (min (passageTime ω rx.endVertex ry.startVertex) (passageTime ω rx.endVertex ry.endVertex))
          ≤
        metricGraphPassageTime ω x y :=
      MetricGraph.min_endpoint_passageTime_le ω rx.adjacent ry.adjacent
        (rx.point_eq ▸ lineMap_mem_segment ℝ _ _ rx.fraction.property)
        (ry.point_eq ▸ lineMap_mem_segment ℝ _ _ ry.fraction.property) he
    have hb : ∀ u v, (u = rx.startVertex ∨ u = rx.endVertex) →
        (v = ry.startVertex ∨ v = ry.endVertex) →
        μ.val (y.val - x.val) - t - 2 * muMax μ ≤ (passageTime ω u v : ℝ) := by
      intro u v hu hv
      have h := norm_comparison_endpoints μ rx ry hu hv
      have hv' := hvertex u v hu hv
      linarith only [h, hv']
    have hb' := le_min (le_min (hb _ _ (Or.inl rfl) (Or.inl rfl)) (hb _ _ (Or.inl rfl) (Or.inr
      rfl)))
      (le_min (hb _ _ (Or.inr rfl) (Or.inl rfl)) (hb _ _ (Or.inr rfl) (Or.inr rfl)))
    exact hb'.trans (by exact_mod_cast hm)

theorem representation_start_l1_le {x : MetricGraphPoint} (r : MetricGraph.Representation x) :
    planeL1 (x.val - toPlane r.startVertex) ≤ 1 := by
  have heq : x.val - toPlane r.startVertex =
      (r.fraction : ℝ) • (toPlane r.endVertex - toPlane r.startVertex) := by
    rw [r.point_eq, AffineMap.lineMap_apply_module']; abel
  rw [heq, Rate.planeL1_smul, planeL1_adj r.adjacent, mul_one,
    abs_of_nonneg r.fraction.property.1]
  exact r.fraction.property.2

theorem representation_end_l1_le {x : MetricGraphPoint} (r : MetricGraph.Representation x) :
    planeL1 (x.val - toPlane r.endVertex) ≤ 1 := by
  have heq : x.val - toPlane r.endVertex =
      (1 - (r.fraction : ℝ)) • (toPlane r.startVertex - toPlane r.endVertex) := by
    rw [r.point_eq, AffineMap.lineMap_apply_module]; module
  rw [heq, Rate.planeL1_smul, planeL1_adj r.adjacent.symm, mul_one,
    abs_of_nonneg (sub_nonneg.2 r.fraction.property.2)]
  linarith only [r.fraction.property.1]

theorem representation_endpoint_l1_le {x : MetricGraphPoint} (r : MetricGraph.Representation x)
    {u : ℤ × ℤ} (hu : u = r.startVertex ∨ u = r.endVertex) : planeL1 (x.val - toPlane u) ≤ 1 := by
  rcases hu with rfl | rfl
  · exact representation_start_l1_le r
  · exact representation_end_l1_le r

theorem endpoint_in_enlarged_box {R : ℝ} {x : MetricGraphPoint}
    (r : MetricGraph.Representation x) (hx : InMetricGraphBox R x) {u : ℤ × ℤ}
    (hu : u = r.startVertex ∨ u = r.endVertex) :
    ∀ i : Fin 2, |toPlane u i| ≤ R + 1 := by
  have hd := representation_endpoint_l1_le r hu
  intro i
  have hc : |x.val i - toPlane u i| ≤ 1 := by
    change |x.val 0 - toPlane u 0| + |x.val 1 - toPlane u 1| ≤ 1 at hd
    fin_cases i
    · change |x.val 0 - toPlane u 0| ≤ 1
      linarith only [hd, abs_nonneg (x.val 1 - toPlane u 1)]
    · change |x.val 1 - toPlane u 1| ≤ 1
      linarith only [hd, abs_nonneg (x.val 0 - toPlane u 0)]
  have ha := abs_sub_le (toPlane u i) (x.val i) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ha
  linarith only [ha, hc, hx i]

end AhlbergHoffman.Strict.AllPairs
