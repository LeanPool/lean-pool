/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173StepAssembly
public import Mathlib.Analysis.Real.Sqrt

/-! Convert the quadratic and sixth moment bounds to weighted `s√s` errors. -/

@[expose] public section

open MeasureTheory MvPolynomial

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private theorem sqrt_cube {s : ℝ} (hs : 0 ≤ s) : √(s ^ (3 : ℕ)) = s * √s := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]

/-- An `s³` second moment gives the weighted `s√s` linear freezing error. -/
theorem weighted_linearTaylor_time_le {μ : Measure Ω} {A : Ω → ℝ} {X D : Ω → ι → ℝ}
    (p : MvPolynomial ι ℝ) (hA : MemLp (fun w ↦ |A w| * linearTaylorWeight p (X w)) 2 μ)
    (hD : MemLp D 2 μ) {s M F : ℝ} (hs : 0 ≤ s) (hF0 : 0 ≤ F)
    (hM : (∫ w, (|A w| * linearTaylorWeight p (X w)) ^ (2 : ℕ) ∂μ) ≤ M)
    (hF : (∫ w, ‖D w‖ ^ (2 : ℕ) ∂μ) ≤ F * s ^ (3 : ℕ)) :
    |∫ w, A w * linearTaylor p (X w) (D w) ∂μ| ≤ √M * √F * (s * √s) := by
  have hb := weighted_linearTaylor_le p hA hD
  have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [← Real.sqrt_eq_rpow] at hb
  simp only [htwo, Real.rpow_natCast] at hb
  refine hb.trans ?_
  calc
    _ ≤ √M * √(F * s ^ (3 : ℕ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hF)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hF0, sqrt_cube hs, ← mul_assoc]

/-- An `s³` sixth moment gives the weighted `s√s` Taylor remainder. -/
theorem weighted_quadraticRemainder_time_le (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ {μ : Measure Ω} {X D : Ω → ι → ℝ} {A : Ω → ℝ},
      MemLp (fun w ↦ |A w| * (1 + ‖X w‖ + ‖D w‖) ^ k) 2 μ →
      MemLp (fun w ↦ ‖D w‖ ^ (3 : ℕ)) 2 μ →
      ∀ {s M F : ℝ}, 0 ≤ s → 0 ≤ F →
        (∫ w, (|A w| * (1 + ‖X w‖ + ‖D w‖) ^ k) ^ (2 : ℕ) ∂μ) ≤ M →
        (∫ w, ‖D w‖ ^ (6 : ℕ) ∂μ) ≤ F * s ^ (3 : ℕ) →
        |∫ w, A w * quadraticRemainder p (X w) (D w) ∂μ| ≤ C * √M * √F * (s * √s) := by
  obtain ⟨C, hC, k, hb⟩ := weighted_quadraticRemainder_le (Ω := Ω) p
  refine ⟨C, hC, k, ?_⟩
  intro μ X D A hA hD s M F hs hF0 hM hF
  have h := hb hA hD
  simp only [← Real.sqrt_eq_rpow] at h
  refine h.trans ?_
  calc
    _ ≤ C * √M * √(F * s ^ (3 : ℕ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) hC)
        (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = _ := by rw [Real.sqrt_mul hF0, sqrt_cube hs, ← mul_assoc]

end C173
