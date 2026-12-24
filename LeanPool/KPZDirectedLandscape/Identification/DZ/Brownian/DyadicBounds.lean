/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.DyadicChain

/-! # Geometric bounds at dyadic times

Specialization of `lyapunov_chain_measure_le` to the dyadic times `2^{-i}`, `i ∈ S`. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

/-- The dyadic time `2^{-i}`. -/
@[expose] noncomputable def dyadicTime (i : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ i

theorem dyadicTime_pos (i : ℕ) : 0 < dyadicTime i := pow_pos (by norm_num) i

theorem dyadicTime_strictAnti : StrictAnti dyadicTime :=
  pow_right_strictAnti₀ (by norm_num) (by norm_num)

theorem coe_dyadicTime (i : ℕ) : (dyadicTime i : ℝ) = (1 / 2 : ℝ) ^ i := by
  simp [dyadicTime]

private theorem two_mul_dyadicTime_le {i j : ℕ} (h : j < i) :
    2 * dyadicTime i ≤ dyadicTime j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_dyadicTime, coe_dyadicTime, pow_succ, pow_add]
  have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hj : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  push_cast
  nlinarith

/-- **Dyadic Lyapunov bound.** -/
theorem dyadic_measure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {θ γ ρ : ℝ} (hstep : LyapunovStep θ γ ρ) (hγ1 : γ ≤ 1)
    (S : Finset ℕ) :
    P {ω | ∀ i ∈ S, θ ≤ B (dyadicTime i) ω / √(dyadicTime i : ℝ)} ≤
      ENNReal.ofReal (2 * ρ ^ S.card) := by
  have hρ : 0 ≤ ρ := hstep.2.1
  have h := lyapunov_chain_measure_le hB hstep (S.image dyadicTime)
    (Finset.forall_mem_image.2 fun i _ => dyadicTime_pos i) (by
      simp only [Finset.forall_mem_image]
      intro i _ j _ hij
      exact two_mul_dyadicTime_le (dyadicTime_strictAnti.lt_iff_gt.1 hij))
  rw [Finset.card_image_of_injective _ dyadicTime_strictAnti.injective] at h
  refine le_trans (le_of_eq ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · congr 1
    ext ω
    simp only [mem_ofPred_eq, Finset.forall_mem_image]
  · have : 0 ≤ ρ ^ S.card := pow_nonneg hρ _
    nlinarith

end KPZIdentification.DZ.Brownian
