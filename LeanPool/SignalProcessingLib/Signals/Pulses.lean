/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.DiscreteImpulse
public import LeanPool.SignalProcessingLib.Signals.ContinuousImpulse

/-!
# Rectangular pulses

The half-open interval convention includes the rising edge and excludes the falling
edge. The last result is an exact sampling identity for grid-aligned pulse widths.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory

noncomputable section

/-- A unit-height pulse supported on the first `m` nonnegative integers. -/
def dtPulse (m : ℕ) : DTSignal ℝ := fun n => if n ∈ Finset.Ico 0 (m : ℤ) then 1 else 0

/-- A unit-height pulse on `[0,w)`. A nonpositive width gives the empty pulse. -/
def ctPulse (w : ℝ) : CTSignal ℝ := (Set.Ico 0 w).indicator (fun _ => 1)

theorem dtPulse_eq_steps (m : ℕ) : dtPulse m = dtStep - shift (m : ℤ) dtStep := by
  funext n
  simp only [dtPulse, Finset.mem_Ico, Pi.sub_apply, dtStep, shift, sub_nonneg]
  split_ifs <;> first | omega | norm_num

theorem ctPulse_eq_steps {w : ℝ} (hw : 0 ≤ w) : ctPulse w = ctStep - shift w ctStep := by
  funext t
  simp only [ctPulse, Set.indicator, Set.mem_Ico, Pi.sub_apply, ctStep, shift, sub_nonneg]
  split_ifs <;> grind

theorem dtPulse_energy (m : ℕ) : HasDTEnergy (dtPulse m) m := by
  let s := Finset.Ico 0 (m : ℤ)
  have hz : ∀ n ∉ s, ‖dtPulse m n‖ ^ 2 = 0 := by
    intro n hn
    rw [dtPulse, ite_eq_right hn]
    simp
  have hs : (∑ n ∈ s, ‖dtPulse m n‖ ^ 2) = m := by
    calc
      _ = ∑ _n ∈ s, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [dtPulse, ite_eq_left hn]
        simp
      _ = m := by simp [s, Int.card_Ico]
  exact hs ▸ hasSum_sum_of_ne_finset_zero hz

theorem ctPulse_energy {w : ℝ} (hw : 0 ≤ w) : HasCTEnergy (ctPulse w) w := by
  have he : (fun t => ‖ctPulse w t‖ ^ 2) = ctPulse w := by
    funext t
    by_cases ht : t ∈ Set.Ico 0 w <;> simp only [ctPulse, Set.indicator, ht] <;> simp
  rw [HasCTEnergy, he]
  constructor
  · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico 0 w) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    exact (integrable_indicator_iff measurableSet_Ico).2 hi
  · rw [ctPulse, integral_indicator measurableSet_Ico, setIntegral_const,
      Real.volume_real_Ico_of_le hw, smul_eq_mul, mul_one, sub_zero]

/-- A positive sampling grid with `m` cells across the pulse captures exactly `m` ones. -/
theorem sample_ctPulse (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sample τ (ctPulse (m * τ)) = dtPulse m := by
  funext n
  have hm : (n : ℝ) < m ↔ n < (m : ℤ) := by rw [← Int.cast_natCast, Int.cast_lt]
  simp [sample, ctPulse, dtPulse, Set.indicator, mul_nonneg_iff_of_pos_right hτ,
    mul_lt_mul_iff_left₀ hτ, hm]

end

end SignalProcessingLib
