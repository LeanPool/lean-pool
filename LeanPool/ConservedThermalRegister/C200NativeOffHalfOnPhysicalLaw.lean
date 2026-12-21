/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CommonNativeChargeLaw
public import LeanPool.ConservedThermalRegister.GaussianZeroFree

/-! # Apply Appendix C at the literal original C200 physical charge law -/

@[expose] public section

noncomputable section
open U3 C200.Physical C200.Entropy.Pulse Filter Finset
open scoped Topology

namespace C200.NativeChargeJoin

/-- Appendix C's native strict-rate result at the original physical
temperature and charge law, without a computable tape-name premise. -/
theorem thermal_chargeMass_off_half_strict_rate (u T : ℝ) (tp : 0 < T) (off : ¬HalfGate u) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∃ K : ℕ,
          ∀ d : ℕ,
            K ≤ d → Code.H (chargeMass (thermalSite u T) d) ≤ (d : ℝ) * (Real.log 2 - δ) :=
  by
  have ha : 0 < (1 : ℝ) / (2 * T) := by positivity
  obtain ⟨δ, hδ, K, hK⟩ := off_half_gaussian_strict_rate ha u off
  refine ⟨δ, hδ, K, ?_⟩
  intro d hd
  rw [← thermal_registerLaw_eq_chargeMass u T tp d]
  exact hK d hd

/-- Bit normalization for the exact same entropy functional, including
zero atoms and zero depth. -/
theorem bit_entropy_eq_nats_div_log_two {X : Type*} [Fintype X] (p : X → ℝ) :
    Hfin p = Code.H p / Real.log 2 :=
  by
  unfold Hfin bitTerm Code.H
  rw [Finset.sum_div]
  simp only [Real.negMulLog_def, neg_mul, mul_neg]

/-- Appendix C's strict eventual deficit in bits per original site. Its
positive gap does not rely on choosing or operating any particular code. -/
theorem thermal_chargeMass_off_half_bits (u T : ℝ) (tp : 0 < T) (off : ¬HalfGate u) :
    ∃ ε : ℝ,
      0 < ε ∧
        ∃ K : ℕ, ∀ d : ℕ, K ≤ d → Hfin (chargeMass (thermalSite u T) d) ≤ (d : ℝ) * (1 - ε) :=
  by
  obtain ⟨δ, hδ, K, hK⟩ := thermal_chargeMass_off_half_strict_rate u T tp off
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨δ / Real.log 2, div_pos hδ hlog, K, ?_⟩
  intro d hd
  rw [bit_entropy_eq_nats_div_log_two]
  calc
    _ ≤ ((d : ℝ) * (Real.log 2 - δ)) / Real.log 2 :=
      div_le_div_of_nonneg_right (hK d hd) hlog.le
    _ = _ := by rw [mul_div_assoc, sub_div, div_self hlog.ne']

/-- Consequently the native spatial capacity used by the operated P6
theorem is positive at every fixed off-half gate and positive temperature. -/
theorem thermal_integerCapacity_pos_off_half (u T : ℝ) (tp : 0 < T) (off : ¬HalfGate u) :
    0 < integerCapacity (thermalSite u T) :=
  by
  obtain ⟨ε, hε, K, hK⟩ := thermal_chargeMass_off_half_bits u T tp off
  have hlim := (integer_spatial_limit (thermalSite u T) (thermalSite_norm u tp)).2
  have hfinal : 1 - integerCapacity (thermalSite u T) ≤ 1 - ε :=
    by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop K, eventually_gt_atTop (0 : ℕ)] with d hd hdpos
    have hdp : (0 : ℝ) < d := by exact_mod_cast hdpos
    apply (div_le_iff₀ hdp).2
    simpa only [mul_comm] using hK d hd
  linarith

end C200.NativeChargeJoin
