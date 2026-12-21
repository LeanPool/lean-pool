/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePeriodicMobilityFactor

/-! # A bounded whitening coefficient on the periodic lift -/

@[expose] public section

noncomputable section

namespace C201.AppendixB.Path

/-- On the original compact rectangular torus, the inverse square factor
is bounded on the entire lift and whitens the given covariance at every point. -/
theorem native_periodic_mobility_whitener {d : ℕ} (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hp : ∀ x, (M x).PosDef) (hc : ∀ i j, ContDiff ℝ 1 fun x ↦ M x i j)
    (periodic : ∀ x z, M (x + nativeRectPeriod period z) = M x) :
    ∃ σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, ContDiff ℝ 1 fun x ↦ σ x i j) ∧
        (∀ x z, σ (x + nativeRectPeriod period z) = σ x) ∧
          (∀ x, σ x * (σ x).transpose = M x) ∧
            (∀ i j, ContDiff ℝ 1 fun x ↦ (σ x)⁻¹ i j) ∧
              (∀ x z, (σ (x + nativeRectPeriod period z))⁻¹ = (σ x)⁻¹) ∧
                (∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖(σ x)⁻¹ i j‖ ≤ C) ∧
                  (∀ x, (σ x)⁻¹ * σ x = 1 ∧ σ x * (σ x)⁻¹ = 1) ∧
                    (∀ x, (σ x)⁻¹ * M x * ((σ x)⁻¹).transpose = 1) := by
  obtain ⟨σ, sc, sp, cov, detNe, ic, ip⟩ :=
    native_periodic_mobility_square_factor period M hp hc periodic
  obtain ⟨C, _, _, hC, _, hInv, _, _⟩ :=
    native_periodic_lift_euler_coefficients period pp (fun _ _ ↦ 0)
      (fun x ↦ ((σ x)⁻¹ : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ contDiff_const) ic
      (fun _ _ ↦ rfl) ip
  have leftInv (x) := Matrix.nonsing_inv_mul (σ x) (isUnit_iff_ne_zero.mpr (detNe x))
  refine
    ⟨σ, sc, sp, cov, ic, ip, ⟨C, hC, hInv⟩, fun x ↦
      ⟨leftInv x, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (detNe x))⟩, ?_⟩
  intro x
  rw [← cov x]
  calc
    _ = ((σ x)⁻¹ * σ x) * ((σ x)⁻¹ * σ x).transpose := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [leftInv]; simp

end C201.AppendixB.Path
