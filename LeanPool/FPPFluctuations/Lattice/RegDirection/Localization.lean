/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPaths
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Exponential localization of every self-avoiding free geodesic to the rounded target. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_direction_target_height_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    |(round ((n : ℝ) * t) : ℝ)| ≤ 2 * n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : |(n : ℝ) * t| ≤ n := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have he := abs_sub_round ((n : ℝ) * t)
  have htri := abs_sub_le (round ((n : ℝ) * t) : ℝ) ((n : ℝ) * t) 0
  rw [sub_zero, sub_zero, abs_sub_comm (round ((n : ℝ) * t) : ℝ)] at htri
  linarith only [hn', hmul, he, htri]

/-- Every self-avoiding minimizer stays within distance `M * n` outside an exponential
exception. A single prescribed path bounds the cost of all the minimizers. -/
theorem exists_reg_measure_geodesic_radius_failure_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW 1 F) :
    ∃ (M : ℕ) (B c : ℝ), 0 < M ∧ 0 < B ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, 1 ≤ n →
          P {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
            w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
              ∃ x ∈ w.support, (M : ℝ) * n < ‖point x‖} ≤
            ENNReal.ofReal (B * Real.exp (-(c * n))) := by
  obtain ⟨a, b, B, ha, hb, hB, hlong⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨A, d, hA, hd, hcost⟩ := measure_walkCost_gt_le F hW.1
  let M := ⌈(3 * A + 1) / a⌉₊ + 1
  have hM : 0 < M := Nat.zero_lt_succ _
  have hMcost : 3 * A + 1 ≤ a * M := by
    have hceil := (Nat.le_ceil ((3 * A + 1) / a)).trans
      (show (⌈(3 * A + 1) / a⌉₊ : ℝ) ≤ M by
        exact_mod_cast Nat.le_succ ⌈(3 * A + 1) / a⌉₊)
    linarith only [(div_le_iff₀ ha).mp hceil]
  let c := min b d
  refine ⟨M, A + B, c, hM, add_pos hA hB, lt_min hb hd, ?_⟩
  intro P _ hP t ht n hn
  let y := regTarget n t
  obtain ⟨q, hqPath, hqLen⟩ := exists_isPath_length_eq_l1Dist (0 : Vertex 1) y
  have hqLength : (q.length : ℝ) ≤ 3 * n := by
    rw [hqLen]
    have h := stripCompare_l1Dist_faces (a := 0) (i := 0) (n := n)
      (z := round ((n : ℝ) * t)) (L := 2)
      (by simpa only [Int.cast_zero, sub_zero] using reg_direction_target_height_le hn ht)
    have hThree : (1 : ℝ) + 2 = 3 := by norm_num
    simpa only [y, regTarget, Int.zero_add, show vtx 0 0 = 0 from rfl, hThree] using h
  let E : Set (Config 1) := {ω | A * q.length + n < (walkCost ω q : ℝ)}
  let G : Set (Config 1) := {ω | ∃ (v : Vertex 1) (w : (latticeGraph 1).Walk 0 v),
    w.IsPath ∧ M * n ≤ w.length ∧ (walkCost ω w : ℝ) ≤ a * w.length}
  have hE : P E ≤ ENNReal.ofReal (A * Real.exp (-(c * n))) := by
    refine (hcost P hP q hqPath.isTrail n (Nat.cast_nonneg _)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr A * Real.exp ?_
    apply neg_le_neg
    calc
      c * n ≤ d * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ d * (q.length + n) := by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hG : P G ≤ ENNReal.ofReal (B * Real.exp (-(c * n))) := by
    refine (hlong P hP 0 (M * n)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr B * Real.exp ?_
    apply neg_le_neg
    calc
      c * n ≤ b * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ b * ((M * n : ℕ) : ℝ) := by
        gcongr
        exact Nat.le_mul_of_pos_left n hM
  have hsub : {ω | ∃ w : (latticeGraph 1).Walk 0 y,
      w.IsPath ∧ walkCost ω w = passageTime ω 0 y ∧
        ∃ x ∈ w.support, (M : ℝ) * n < ‖point x‖} ⊆ E ∪ G := by
    rintro ω ⟨w, hw, hwCost, x, hx, hrad⟩
    by_cases hbad : ω ∈ E
    · exact Or.inl hbad
    have hxlen := norm_point_sub_le_length_of_mem w hx
    rw [point_zero, sub_zero] at hxlen
    have hlen : M * n ≤ w.length := by
      exact_mod_cast (show ((M * n : ℕ) : ℝ) ≤ w.length by
        push_cast
        exact hrad.le.trans hxlen)
    have hcmp : (walkCost ω w : ℝ) ≤ walkCost ω q := by
      exact_mod_cast hwCost ▸ CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω q
    have hqUpper : (walkCost ω q : ℝ) ≤ A * q.length + n := le_of_not_gt hbad
    refine Or.inr ⟨y, w, hw, hlen, ?_⟩
    calc
      _ ≤ A * q.length + n := hcmp.trans hqUpper
      _ ≤ (3 * A + 1) * n := by
        nlinarith only [mul_le_mul_of_nonneg_left hqLength hA.le]
      _ ≤ a * ((M * n : ℕ) : ℝ) := by
        push_cast
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hMcost (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) ha.le
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hE hG).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul])))

end FPPLattice
