/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153PhysicalMovingWitness
/-! # Total variation at the actual moving Fourier witness, for fixed s -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The Fourier observation is a contraction on the actual absolutely
summable integer mass, with no finite-support assumption. -/
theorem norm_massFourier_le_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖massFourier z hz‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖∑' k : ℤ, (f k : ℂ) * z ^ k‖ ≤ 1 * ‖f‖
  rw [one_mul]
  have hs : HasSum (fun k : ℤ ↦ ‖f k‖) ‖f‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f)
  rw [← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · apply hs.summable.congr
    intro k
    rw [norm_mul, norm_zpow, hz, one_zpow, mul_one, Complex.norm_real]
  · exact tsum_congr (fun k ↦ by
      rw [norm_mul, norm_zpow, hz, one_zpow, mul_one, Complex.norm_real])

theorem fourier_witness_le_twice_tv {z : ℂ} (hz : ‖z‖ = 1) (f g : Mass) :
    ‖massFourier z hz f - massFourier z hz g‖ ≤ 2 * tv f g := by
  rw [← map_sub, tv]
  have h := (massFourier z hz).le_of_opNorm_le (norm_massFourier_le_one hz) (f - g)
  linarith

private theorem endpoint_tv_le_E {s : ℝ≥0} (hs : 6 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    tv (jointLaw s (n : ℝ≥0)) (convPower (jointLaw s 1) n) ≤ E s := by
  apply le_csSup
  · refine ⟨(5 * Real.pi / 16 + 15 / 32) / (s : ℝ) +
      24 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact D8_total_variation_upper hs m.val m.property
  · exact ⟨⟨n, hn⟩, rfl⟩

/-- This one (not necessarily maximizing) Fourier frequency already yields
the full asymptotic coefficient of the printed lower bound. -/
def fixedWitnessLower (s : ℝ≥0) : ℝ :=
  (Real.exp (-1) - Real.exp (-1 - varianceDefect s / varianceRate s)) / 2

/-- Exact positive fixed-s witness lower bound, by passing n→∞ before
varying the physical generator parameter s. -/
theorem fixedWitnessLower_le_error {s : ℝ≥0} (hs : 6 ≤ s) : fixedWitnessLower s ≤ E s := by
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ≥0) < 6).trans_le hs
  have hn : ∀ᶠ n in atTop, ‖trueWitness s n - repeatedWitness s n‖ ≤ 2 * E s := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rw [trueWitness, repeatedWitness, ← sub_mul, norm_mul, witnessPhase_norm, mul_one]
    exact (fourier_witness_le_twice_tv (witnessZ_norm s n) _ _).trans
      (mul_le_mul_of_nonneg_left (endpoint_tv_le_E hs n hn) (by norm_num))
  have h := le_of_tendsto ((trueWitness_limit hs₀).sub (repeatedWitness_limit hs₀)).norm hn
  have hv : 0 ≤ varianceDefect s / varianceRate s :=
    div_nonneg (varianceDefect_pos hs).le (varianceRate_pos hs₀).le
  have he : 0 ≤ Real.exp (-1) - Real.exp (-1 - varianceDefect s / varianceRate s) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hsame : Complex.exp (-1) - Complex.exp (-1 - (varianceDefect s : ℂ) / (varianceRate s : ℂ)) =
      ((Real.exp (-1) - Real.exp (-1 - varianceDefect s / varianceRate s) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsame, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he] at h
  unfold fixedWitnessLower
  linarith

end C153.SharpWitness
