/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.ContinuousInterpolation

/-! # Integer primitives and monotone occurrence interpolation -/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

/-- Signed partial-sum primitive of a two-sided sequence, fixed to zero at the origin. -/
def integerPrimitive (w : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ j ∈ Finset.Ico 0 k, w j else -∑ j ∈ Finset.Ico k 0, w j

@[simp] theorem integerPrimitive_zero (w : ℤ → ℝ) : integerPrimitive w 0 = 0 := by
  simp only [integerPrimitive, le_refl, ite_eq_left, Finset.Ico_self, Finset.sum_empty]

theorem integerPrimitive_add_one (w : ℤ → ℝ) (k : ℤ) :
    integerPrimitive w (k + 1) = integerPrimitive w k + w k := by
  classical
  by_cases hk : 0 ≤ k
  · simp only [integerPrimitive, ite_eq_left hk, ite_eq_left (show 0 ≤ k + 1 by omega)]
    have he : Finset.Ico 0 (k + 1) = insert k (Finset.Ico 0 k) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    ring
  · have he : Finset.Ico k 0 = insert k (Finset.Ico (k + 1) 0) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Ico (k + 1) 0 := by simp only [Finset.mem_Ico]; omega
    by_cases hk1 : k + 1 = 0
    · rw [hk1, integerPrimitive_zero, integerPrimitive, ite_eq_right hk, he, Finset.sum_insert
      hnot, hk1]
      simp only [Finset.Ico_self, Finset.sum_empty]
      ring
    · simp only [integerPrimitive, ite_eq_right hk, ite_eq_right (show ¬0 ≤ k + 1 by omega)]
      rw [he, Finset.sum_insert hnot]
      ring

theorem monotone_interpolateSequence {f : ℤ → ℝ} (hf : Monotone f) :
    Monotone (interpolateSequence f) := by
  intro x y hxy
  have hfloor : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  by_cases he : ⌊x⌋ = ⌊y⌋
  · have hs := hf (show ⌊x⌋ ≤ ⌊x⌋ + 1 by omega)
    have hh := mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hs)
    unfold interpolateSequence
    rw [← he]
    nlinarith only [hh]
  · exact (interpolateSequence_bounds hf x).2.trans
      ((hf (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega)).trans (interpolateSequence_bounds hf y).1)

theorem interpolateSequence_sub_sequence (f g : ℤ → ℝ) (u : ℝ) :
    interpolateSequence (fun k => f k - g k) u = interpolateSequence f u - interpolateSequence g u
      := by
  unfold interpolateSequence
  ring

end AhlbergHoffman.Strict.Roads
