/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TriangleDecoder

/-! # Triangle Local Error -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

theorem contest_exp_split (α B d w L : ℝ) (ha : 0 ≤ α) (hB : 0 ≤ B) (hdw : d ≤ w)
    (hgeom : w / L ≤ Real.sqrt w) :
    Real.exp (-α * w / 8) + Real.exp (-B * Real.sqrt w) ≤
      Real.exp (-α * d / 16) * Real.exp (-(α / 16) * w) +
        Real.exp (-B * Real.sqrt d / 2) * Real.exp (-(B / (2 * L)) * w) :=
  by
  rw [← Real.exp_add, ← Real.exp_add]
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · nlinarith [mul_le_mul_of_nonneg_left hdw ha]
  · have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdw) hB
    have h₂ := mul_le_mul_of_nonneg_left hgeom hB
    have h₃ : B * (w / L) / 2 = (B / (2 * L)) * w := by ring
    linarith only [h₁, h₂, h₃]

/-- Conditional end-to-end local target error bound in the actual finite triangle.
The sole probability premise is the exact two-term pairwise contest inequality
from the physical detector/thermal argument. -/
theorem local_target_error_bound (s r : ℕ) (hr : 64 ≤ r) (hN : 6 * r ≤ triangleSize s)
    (u : Child (triangleSize s)) (μ : TriangleOutput (triangleSize s) → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (α B : ℝ) (ha : 0 ≤ α) (hB : 0 ≤ B) (hα : 16384 / (2 : ℝ) ^ s ≤ α / 16)
    (hβ : 16384 / (2 : ℝ) ^ s ≤ B / (2 * ((triangleSize s : ℝ) + 1)))
    (hcontest :
      ∀ v ∈ oppositeWords r u,
        triangleContest u v μ ≤
          Real.exp (-α * (codeWeight (u - v) : ℝ) / 8) +
            Real.exp (-B * Real.sqrt (codeWeight (u - v) : ℝ))) :
    nearestTargetError r u μ ≤
      Real.exp (-α * ((r : ℝ) / 64) ^ interiorExponent / 16) +
        Real.exp (-B * Real.sqrt (((r : ℝ) / 64) ^ interiorExponent) / 2) :=
  by
  let d := ((r : ℝ) / 64) ^ interiorExponent
  let A := Real.exp (-α * d / 16)
  let C := Real.exp (-B * Real.sqrt d / 2)
  let N := triangleSize s
  let β := B / (2 * ((N : ℝ) + 1))
  change nearestTargetError r u μ ≤ A + C
  calc
    _ ≤ ∑ v ∈ oppositeWords r u, triangleContest u v μ :=
      nearestTargetError_le_contests r u μ hμ
    _ ≤
        ∑ v ∈ oppositeWords r u,
          (A * Real.exp (-(α / 16) * (codeWeight (u - v) : ℝ)) +
            C * Real.exp (-β * (codeWeight (u - v) : ℝ))) :=
      by
      apply sum_le_sum
      intro v hv
      have hh : codeTargetBit r u ≠ codeTargetBit r v := (mem_filter.mp hv).2.symm
      have hd : d ≤ (codeWeight (u - v) : ℝ) := codeTargetBit_distance r hr hN u v hh
      exact
        (hcontest v hv).trans
          (contest_exp_split α B d (codeWeight (u - v) : ℝ) ((N : ℝ) + 1) ha hB hd
            (weight_le_side_mul_sqrt (u - v)))
    _ ≤ A + C := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      apply add_le_add
      · have h :=
          (sum_opposite_partition_le r u (α / 16)).trans (trianglePartition_le_one s _ hα)
        simpa [A] using mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-α * d / 16))
      · have h := (sum_opposite_partition_le r u β).trans (trianglePartition_le_one s _ hβ)
        simpa [C] using mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-B * Real.sqrt d / 2))

end
end U1.OpenFace
