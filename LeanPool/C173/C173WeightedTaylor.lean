/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PolynomialTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Cauchy–Schwarz controls the weighted one-step polynomial Taylor remainder. -/

@[expose] public section

open MeasureTheory MvPolynomial

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Remainder between the exact increment of `p` and its terms through degree two. -/
noncomputable def quadraticRemainder (p : MvPolynomial ι ℝ) (x d : ι → ℝ) : ℝ :=
  eval (x + d) p - eval x p - (∑ i, eval x (pderiv i p) * d i) -
    (1 / 2 : ℝ) * ∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j

/-- The exact weighted remainder is bounded by the sixth increment moment and
the second moment of the weighted polynomial growth factor. -/
theorem weighted_quadraticRemainder_le (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ {μ : Measure Ω} {X D : Ω → ι → ℝ} {A : Ω → ℝ},
      MemLp (fun ω ↦ |A ω| * (1 + ‖X ω‖ + ‖D ω‖) ^ k) 2 μ →
      MemLp (fun ω ↦ ‖D ω‖ ^ 3) 2 μ →
      |∫ ω, A ω * quadraticRemainder p (X ω) (D ω) ∂μ| ≤
        C * (∫ ω, (|A ω| * (1 + ‖X ω‖ + ‖D ω‖) ^ k) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫ ω, ‖D ω‖ ^ 6 ∂μ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, k, hp⟩ := polynomial_taylor_two_bound p
  refine ⟨C, hC, k, ?_⟩
  intro μ X D A hF hG
  let F (ω : Ω) : ℝ := |A ω| * (1 + ‖X ω‖ + ‖D ω‖) ^ k
  let G (ω : Ω) : ℝ := ‖D ω‖ ^ 3
  have hF0 : ∀ ω, 0 ≤ F ω := by intro ω; dsimp [F]; positivity
  have hG0 : ∀ ω, 0 ≤ G ω := by intro ω; dsimp [G]; positivity
  have hFG : Integrable (fun ω ↦ F ω * G ω) μ :=
    memLp_one_iff_integrable.mp (hF.fun_mul hG)
  have hpoint (ω : Ω) : ‖A ω * quadraticRemainder p (X ω) (D ω)‖ ≤ C * (F ω * G ω) := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |A ω| * (C * (1 + ‖X ω‖ + ‖D ω‖) ^ k * ‖D ω‖ ^ 3) :=
        mul_le_mul_of_nonneg_left (hp (X ω) (D ω)) (abs_nonneg _)
      _ = _ := by unfold F G; ring
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hF0) (Filter.Eventually.of_forall hG0)
    (by simpa only [ENNReal.ofReal_ofNat] using hF)
    (by simpa only [ENNReal.ofReal_ofNat] using hG)
  have hGpow : (fun ω ↦ G ω ^ (2 : ℝ)) = fun ω ↦ ‖D ω‖ ^ (6 : ℕ) := by
    funext ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change (‖D ω‖ ^ (3 : ℕ)) ^ (2 : ℕ) = _
    rw [← pow_mul]
  have hFpow : (fun ω ↦ F ω ^ (2 : ℝ)) = fun ω ↦ F ω ^ (2 : ℕ) := by
    ext ω
    norm_cast
  rw [hGpow, hFpow] at hcs
  calc
    _ ≤ ∫ ω, ‖A ω * quadraticRemainder p (X ω) (D ω)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C * (F ω * G ω) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hFG.const_mul C) (Filter.Eventually.of_forall hpoint)
    _ = C * ∫ ω, F ω * G ω ∂μ := integral_const_mul _ _
    _ ≤ C * ((∫ ω, F ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, ‖D ω‖ ^ 6 ∂μ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs hC
    _ = _ := by rw [mul_assoc]

end C173
