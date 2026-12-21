/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFiniteFrontier
public import LeanPool.TwoHarmonicPrice.NativePhysicalMomentSteering

/-! An affine chart of actual generator moments with a globally positive continuous extension. -/
@[expose] public section

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace C201.AppendixB.Selector.Chart

/-- Computes the barycentric weights of a moment pair in the correcting triangle. -/
def bary (p : Plane) (i : Fin 3) : ℝ :=
  frontierCorrectingWeight p.2 i +
    (if i = 0 then 0 else if i = 1 then -1 else 1) *
      ((p.1 - 1) / (frontierCorrectingB - frontierCorrectingA))

theorem bary_cont (i : Fin 3) : Continuous (fun p => bary p i) := by
  fin_cases i <;> norm_num [bary, frontierCorrectingWeight] <;> fun_prop

theorem bary_sum (p : Plane) : ∑ i, bary p i = 1 := by
  simp only [bary, Finset.sum_add_distrib, frontierCorrectingWeight_sum]
  norm_num [Fin.sum_univ_succ]

theorem bary_value (p : Plane) :
    (∑ i, bary p i * (frontierVector (frontierCorrectingGenerator i)).1,
        ∑ i, bary p i * (frontierVector (frontierCorrectingGenerator i)).2.1) =
      p := by
  have h : frontierCorrectingB - frontierCorrectingA ≠ 0 :=
    ne_of_gt (by linarith [frontierCorrectingA_pos_lt_one.2, frontierCorrectingB_gt_one])
  simp only [bary, add_mul, Finset.sum_add_distrib, frontierCorrectingWeight_moment_one,
    frontierCorrectingWeight_moment_two]
  norm_num [Fin.sum_univ_succ, frontierCorrectingGenerator]
  rw [frontierCorrectingLow_vector, frontierCorrectingHigh_vector]
  apply Prod.ext <;> simp
  field_simp [h]
  ring

/-- Clamps both moment coordinates to the square of radius `R` about `y`. -/
def clip (y : Plane) (R : ℝ) (p : Plane) : Plane :=
  (max (y.1 - R) (min (y.1 + R) p.1), max (y.2 - R) (min (y.2 + R) p.2))

theorem clip_mem (y p : Plane) {R : ℝ} (hR : 0 < R) : clip y R p ∈ closedBall y R := by
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, clip]
  constructor <;> constructor <;> grind

theorem clip_eq {y p : Plane} {R : ℝ} (h : p ∈ closedBall y R) : clip y R p = p := by
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at h
  apply Prod.ext <;> simp only [clip] <;> grind

theorem positive_chart {r : ℝ} (hr : 0 < r) (hr4 : r < 4) :
    ∃ (R : ℝ) (u : Plane → Fin 3 → ℝ),
      0 < R ∧
        Continuous u ∧
          (∀ p i, frontierCorrectingWeight r i / 2 ≤ u p i) ∧
            (∀ p, ∑ i, u p i = 1) ∧
              ∀ p ∈ closedBall ((1 : ℝ), r) R,
                (∑ i, u p i * (frontierVector (frontierCorrectingGenerator i)).1,
                    ∑ i, u p i * (frontierVector (frontierCorrectingGenerator i)).2.1) =
                  p := by
  let y : Plane := (1, r)
  have ev : ∀ᶠ p in 𝓝 y, ∀ i, frontierCorrectingWeight r i / 2 < bary p i := by
    rw [eventually_all]
    intro i
    exact
      (bary_cont i).continuousAt.eventually
        (lt_mem_nhds
          (by
            simp only [bary, y, sub_self, zero_div, mul_zero, add_zero]
            linarith [frontierCorrectingWeight_pos hr hr4 i]))
  obtain ⟨R, hR, h⟩ := nhds_basis_closedBall.mem_iff.mp ev
  refine
    ⟨R, fun p => bary (clip y R p), hR,
      continuous_pi fun i => (bary_cont i).comp (by unfold clip; fun_prop), fun p i =>
      (h (clip_mem y p hR) i).le, fun p => bary_sum _, fun p hp => ?_⟩
  exact (bary_value (clip y R p)).trans (clip_eq hp)

end C201.AppendixB.Selector.Chart
