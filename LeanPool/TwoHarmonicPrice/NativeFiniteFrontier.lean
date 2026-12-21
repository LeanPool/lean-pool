/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFrontierEpigraph
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite families for the literal Appendix B frontier

No optimizer or physical-model attainment is assumed here. The finite family
comes from the definition of the closed convex upper hull. Raised energy
coordinates are removed after approximation, keeping the two moments exact.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators ENNReal

namespace C201.AppendixB

/-- The low and high antipodal atoms used for the correcting triangle. -/
def frontierCorrectingLow : FrontierGenerator :=
  .excursion Real.pi 0 Real.pi_pos le_rfl le_rfl

/-- The correcting excursion of length π with tilt parameter π². -/
def frontierCorrectingHigh : FrontierGenerator :=
  .excursion Real.pi (Real.pi ^ 2) Real.pi_pos le_rfl (sq_nonneg _)

/-- The first harmonic moment of the zero-tilt correcting excursion. -/
def frontierCorrectingA : ℝ :=
  4 / Real.pi ^ 2
/-- The first harmonic moment of the high-tilt correcting excursion. -/
def frontierCorrectingB : ℝ :=
  frontierMoment 1 Real.pi (Real.pi ^ 2)

theorem frontierMoment_pi_two (u : ℝ) : frontierMoment 2 Real.pi u = 0 := by
  simp [frontierMoment, Real.cos_two_pi]

theorem frontierMoment_pi_one (u : ℝ) :
    frontierMoment 1 Real.pi u = frontierTilt u * (4 / Real.pi ^ 2) := by
  norm_num [frontierMoment, Real.cos_pi]

theorem frontierCorrectingLow_vector :
    frontierVector frontierCorrectingLow = (frontierCorrectingA, 0, 0) := by
  simp [frontierCorrectingLow, frontierVector, frontierMoment_pi_one, frontierMoment_pi_two,
    frontierTilt, frontierEnergy, frontierCorrectingA]

theorem frontierCorrectingHigh_vector :
    frontierVector frontierCorrectingHigh =
      (frontierCorrectingB, 0, frontierEnergy Real.pi (Real.pi ^ 2)) :=
  by simp [frontierCorrectingHigh, frontierVector, frontierMoment_pi_two, frontierCorrectingB]

theorem frontierCorrectingA_pos_lt_one : 0 < frontierCorrectingA ∧ frontierCorrectingA < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 4 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  constructor
  · exact div_pos (by norm_num) (sq_pos_of_pos hpi)
  · exact (div_lt_one (sq_pos_of_pos hpi)).2 hsq

private theorem frontier_tanh_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq]
  exact
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- This explicit high atom lies strictly to the right of first moment one. -/
theorem frontierCorrectingB_gt_one : 1 < frontierCorrectingB := by
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have ht : 0 < Real.tanh (Real.pi ^ 2) := frontier_tanh_pos hp
  have htilt : Real.pi ^ 2 ≤ frontierTilt (Real.pi ^ 2) := by
    rw [frontierTilt, ite_eq_right hp.ne']
    exact (le_div_iff₀ ht).2 (mul_le_of_le_one_right hp.le (Real.tanh_lt_one _).le)
  have hb : 4 ≤ frontierCorrectingB := by
    rw [frontierCorrectingB, frontierMoment_pi_one, ← mul_div_assoc]
    exact (le_div_iff₀ hp).2 (by nlinarith)
  linarith

/-- The actual three vertices, in Brownian/low/high order. -/
def frontierCorrectingGenerator (i : Fin 3) : FrontierGenerator :=
  if i = 0 then .brownian else if i = 1 then frontierCorrectingLow else frontierCorrectingHigh

/-- Literal barycentric weights for the target first two moments (1,r). -/
def frontierCorrectingWeight (r : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then r / 4
  else
    if i = 1 then
      (1 - r / 4) * (frontierCorrectingB - 1) / (frontierCorrectingB - frontierCorrectingA)
    else (1 - r / 4) * (1 - frontierCorrectingA) / (frontierCorrectingB - frontierCorrectingA)

theorem frontierCorrectingWeight_pos {r : ℝ} (hr : 0 < r) (hr4 : r < 4) :
    ∀ i, 0 < frontierCorrectingWeight r i := by
  have ha := frontierCorrectingA_pos_lt_one
  have hb := frontierCorrectingB_gt_one
  have hd : 0 < frontierCorrectingB - frontierCorrectingA := by linarith
  have hrem : 0 < 1 - r / 4 := by linarith
  intro i
  fin_cases i <;> simp only [frontierCorrectingWeight] <;> norm_num
  · positivity
  · exact div_pos (mul_pos hrem (by linarith)) hd
  · exact div_pos (mul_pos hrem (by linarith)) hd

theorem frontierCorrectingWeight_sum (r : ℝ) : ∑ i, frontierCorrectingWeight r i = 1 := by
  have hd : frontierCorrectingB - frontierCorrectingA ≠ 0 :=
    ne_of_gt (by linarith [frontierCorrectingA_pos_lt_one.2, frontierCorrectingB_gt_one])
  simp only [Fin.sum_univ_succ, frontierCorrectingWeight]
  norm_num
  field_simp [hd]
  ring

theorem frontierCorrectingWeight_moment_one (r : ℝ) :
    ∑ i, frontierCorrectingWeight r i * (frontierVector (frontierCorrectingGenerator i)).1 =
      1 := by
  have hd : frontierCorrectingB - frontierCorrectingA ≠ 0 :=
    ne_of_gt (by linarith [frontierCorrectingA_pos_lt_one.2, frontierCorrectingB_gt_one])
  norm_num [Fin.sum_univ_succ, frontierCorrectingWeight, frontierCorrectingGenerator]
  rw [frontierCorrectingLow_vector, frontierCorrectingHigh_vector]
  change
    r / 4 * 1 +
        ((1 - r / 4) * (frontierCorrectingB - 1) /
              (frontierCorrectingB - frontierCorrectingA) *
            frontierCorrectingA +
          (1 - r / 4) * (1 - frontierCorrectingA) /
              (frontierCorrectingB - frontierCorrectingA) *
            frontierCorrectingB) =
      1
  field_simp [hd]
  ring

theorem frontierCorrectingWeight_moment_two (r : ℝ) :
    ∑ i, frontierCorrectingWeight r i * (frontierVector (frontierCorrectingGenerator i)).2.1 =
      r := by
  norm_num [Fin.sum_univ_succ, frontierCorrectingWeight, frontierCorrectingGenerator]
  rw [frontierCorrectingLow_vector, frontierCorrectingHigh_vector]
  change r / 4 * 4 + (_ * 0 + _ * 0) = r
  ring

/-- Every manuscript-interior slice has an explicit finite-cost probability
combination of actual generators. -/
theorem frontier_interior_slice_nonempty {r : ℝ} (hr : 0 < r) (hr4 : r < 4) :
    ∃ e : ℝ, (1, r, e) ∈ frontierEpigraph := by
  let w := frontierCorrectingWeight r
  let g := frontierCorrectingGenerator
  let e := ∑ i, w i * (frontierVector (g i)).2.2
  refine ⟨e, ?_⟩
  have hsum : ∑ i, w i • frontierVector (g i) = (1, r, e) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using
        frontierCorrectingWeight_moment_one r
    · apply Prod.ext
      · simpa only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
          smul_eq_mul] using frontierCorrectingWeight_moment_two r
      · simp [e, Prod.snd_sum]
  apply convexHull_subset_closedConvexHull
  exact
    mem_convexHull_of_exists_fintype w (fun i => frontierVector (g i))
      (fun i => (frontierCorrectingWeight_pos hr hr4 i).le) (frontierCorrectingWeight_sum r)
      (fun i => ⟨g i, rfl, rfl, le_rfl⟩) hsum

theorem lowerFrontier_interior_ne_top {r : ℝ} (hr : 0 < r) (hr4 : r < 4) :
    lowerFrontier r ≠ ∞ := by
  intro ht
  exact lowerFrontier_eq_top_iff.mp ht (frontier_interior_slice_nonempty hr hr4)

/-- The determinant of the actual two-moment correction map is nonzero.
The columns are low minus Brownian and high minus Brownian. -/
theorem frontierCorrecting_moment_determinant :
    (frontierCorrectingA - 1) * (-4) - (frontierCorrectingB - 1) * (-4) =
        4 * (frontierCorrectingB - frontierCorrectingA) ∧
      4 * (frontierCorrectingB - frontierCorrectingA) ≠ 0 := by
  constructor
  · ring
  · have : 0 < frontierCorrectingB - frontierCorrectingA := by
      linarith [frontierCorrectingA_pos_lt_one.2, frontierCorrectingB_gt_one]
    positivity

/-- The literal correcting weights have a positive disk of admissible
low/high weight perturbations; the Brownian weight is the remainder. -/
theorem frontierCorrecting_positive_weight_disk {r : ℝ} (hr : 0 < r) (hr4 : r < 4) :
    ∃ R : ℝ,
      0 < R ∧
        ∀ w : ℝ × ℝ,
          w ∈
              Metric.closedBall (frontierCorrectingWeight r 1, frontierCorrectingWeight r 2)
                R →
            0 < w.1 ∧ 0 < w.2 ∧ 0 < 1 - w.1 - w.2 := by
  let wB := frontierCorrectingWeight r 0
  let wL := frontierCorrectingWeight r 1
  let wH := frontierCorrectingWeight r 2
  have hB : 0 < wB := frontierCorrectingWeight_pos hr hr4 0
  have hL : 0 < wL := frontierCorrectingWeight_pos hr hr4 1
  have hH : 0 < wH := frontierCorrectingWeight_pos hr hr4 2
  let R := min wB (min wL wH) / 4
  have hR : 0 < R := div_pos (lt_min hB (lt_min hL hH)) (by norm_num)
  have hRB : R ≤ wB / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hRL : R ≤ wL / 4 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hRH : R ≤ wH / 4 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hsum : wB + wL + wH = 1 := by
    simpa [Fin.sum_univ_succ, wB, wL, wH, add_assoc] using frontierCorrectingWeight_sum r
  refine ⟨R, hR, ?_⟩
  intro w hw
  change w ∈ Metric.closedBall (wL, wH) R at hw
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff] at hw
  have hwL := abs_le.mp hw.1
  have hwH := abs_le.mp hw.2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Any closed-upper-hull point can be approximated in both moments by a finite
probability family of actual generators, at no more than its energy plus ε.
There is no bound on the number of generators. -/
theorem frontierEpigraph_finite_approximation {x : FrontierTriple} (hx : x ∈ frontierEpigraph)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (g : ι → FrontierGenerator),
      (∀ i, 0 ≤ w i) ∧
        (∑ i, w i = 1) ∧
          |(∑ i, w i * (frontierVector (g i)).1) - x.1| < ε ∧
            |(∑ i, w i * (frontierVector (g i)).2.1) - x.2.1| < ε ∧
              (∑ i, w i * (frontierVector (g i)).2.2) < x.2.2 + ε := by
  classical
  rw [frontierEpigraph, closedConvexHull_eq_closure_convexHull] at hx
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨ι, hι, w, z, hw, hsum, hz, hbar⟩ := mem_convexHull_iff_exists_fintype.mp hy
  let : Fintype ι := hι
  choose g hg₁ hg₂ hge using hz
  have heq₁ : (∑ i, w i * (frontierVector (g i)).1) = y.1 := by
    have := congrArg Prod.fst hbar
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hg₁] using this
  have heq₂ : (∑ i, w i * (frontierVector (g i)).2.1) = y.2.1 := by
    have := congrArg (fun q : FrontierTriple => q.2.1) hbar
    simpa only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      hg₂] using this
  have heq₃ : (∑ i, w i * (z i).2.2) = y.2.2 := by
    have := congrArg (fun q : FrontierTriple => q.2.2) hbar
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using this
  have henergy : (∑ i, w i * (frontierVector (g i)).2.2) ≤ y.2.2 := by
    rw [← heq₃]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hge i) (hw i)
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hdist
  refine ⟨ι, hι, w, g, hw, hsum, ?_, ?_, ?_⟩
  · rw [heq₁, abs_sub_comm]
    exact hdist.1
  · rw [heq₂, abs_sub_comm]
    exact hdist.2.1
  · have := (abs_lt.mp hdist.2.2).1
    linarith

/-- A finite actual-generator family is arbitrarily close to both selected
moments and the true least slice cost. This is not finite-model attainment. -/
theorem lowerFrontier_finite_near_optimal {r ε : ℝ} (hr : 0 < r) (hr4 : r < 4) (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (g : ι → FrontierGenerator),
      (∀ i, 0 ≤ w i) ∧
        (∑ i, w i = 1) ∧
          |(∑ i, w i * (frontierVector (g i)).1) - 1| < ε ∧
            |(∑ i, w i * (frontierVector (g i)).2.1) - r| < ε ∧
              (∑ i, w i * (frontierVector (g i)).2.2) < (lowerFrontier r).toReal + ε := by
  obtain ⟨e, he, hvalue⟩ := lowerFrontier_attained (frontier_interior_slice_nonempty hr hr4)
  have he0 : 0 ≤ e := frontierEpigraph_energy_nonneg he
  have hreal : (lowerFrontier r).toReal = e := by rw [hvalue, ENNReal.toReal_ofReal he0]
  simpa only [hreal] using frontierEpigraph_finite_approximation he hε

end C201.AppendixB
