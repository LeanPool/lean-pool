/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Distribution.TestFunction
public import LeanPool.LiYau.FourierRegularity

/-! # Uniform bounds for all derivatives after Fourier inversion -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real FourierTransform
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {f : S → H → ℂ}

/-- Rapid decay in the Fourier variable with bounds uniform in the parameter. -/
def Decay (f : S → H → ℂ) :=
  ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ξ, (1+‖ξ‖)^n * ‖f s ξ‖ ≤ B

omit [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ H] [InnerProductSpace ℝ H] in
theorem Decay.rapid (a : Decay f) (s : S) : Regularity.Rapid (f s) := by
  intro n
  obtain ⟨B,p,b⟩ := a n
  exact ⟨B,p,b s⟩

theorem Decay.moments (a : Decay f) (c : ∀ s, Continuous (f s)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, (∫ x, ‖x‖^n * ‖f s x‖) ≤ B := by
  let d := Module.finrank ℝ H + 1
  obtain ⟨C,p,k⟩ := a (d+n)
  have g : Integrable (fun x : H => (1 + ‖x‖) ^ (-(d : ℝ))) volume :=
    integrable_one_add_norm (by simp [d])
  refine ⟨_,integral_nonneg (f:=fun x : H => C * (1+‖x‖)^(-(d:ℝ))) (fun x => by positivity),
    fun s => integral_mono ((a.rapid s).moment (c s) n) (g.const_mul C) ?_⟩
  intro x
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have l := k s x
  rw [pow_add,mul_assoc] at l
  rw [mul_comm]
  exact le_trans (by gcongr; linarith) l

theorem Decay.bound (a : Decay f) (c : ∀ s, Continuous (f s)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s x, ‖iteratedFDeriv ℝ n (𝓕 (f s)) x‖ ≤ B := by
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  obtain ⟨B,p,k⟩ := a.moments c n
  refine ⟨(2*π*‖L‖)^n * B,by positivity,fun s x => ?_⟩
  have b := (a.rapid s).moment (c s)
  have h := (c s).aestronglyMeasurable (μ:=volume)
  rw [Real.iteratedFDeriv_fourier (N:=⊤) (fun m _ => b m) h (by simp)]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (k s) (by positivity : 0 ≤ (2*π*‖L‖)^n))
  rw [← integral_const_mul]
  apply integral_mono (VectorFourier.integrable_fourierPowSMulRight L (b n) h).norm
    ((b n).const_mul _)
  intro z
  exact (VectorFourier.norm_fourierPowSMulRight_le L _ z n).trans_eq (mul_assoc _ _ _)

end
end LiYau.Varying
