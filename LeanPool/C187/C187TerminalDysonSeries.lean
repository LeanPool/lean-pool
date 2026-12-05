/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187OccupationRecurrence

/-! The terminal-weighted exponential series for native configuration paths. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace C187.PassB

private theorem ofReal_exp_nonneg_series {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.exp a) =
      ∑' n : ℕ, ENNReal.ofReal (a ^ n / (n.factorial : ℝ)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,
    hs.tsum_eq, Real.exp_eq_exp_ℝ]

attribute [local irreducible] configBrownian in
/-- The terminal-weighted positive exponential is the sum of the native Dyson
coefficients whenever the occupation is finite almost surely. -/
theorem lintegral_nativeTerminalExponential_eq_tsum_dyson {L : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (T : ℝ) (a : KatoConfiguration L)
    (hfin : ∀ᵐ ω ∂configBrownianMeasure L,
      (∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)) ≠ ∞) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)).toReal)) *
      F (configBrownian a T.toNNReal ω) ∂configBrownianMeasure L) =
        ∑' n : ℕ, configDysonMoment V F n T a := by
  let A (ω : BrownianConfigurationPaths L) :=
    ∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)
  let G (ω : BrownianConfigurationPaths L) := F (configBrownian a T.toNNReal ω)
  have hmA : Measurable A := measurable_configBrownianOccupation a T V hV
  have hfixed : Measurable (fun ω => configBrownian a T.toNNReal ω) := by
    have hpair : Measurable (fun ω : BrownianConfigurationPaths L => (T.toNNReal, ω)) :=
      measurable_const.prodMk measurable_id
    have hm := (measurable_configBrownian (L := L) a).comp hpair
    exact hm
  have hmG : Measurable G := hF.comp hfixed
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (A ω).toReal) * G ω ∂configBrownianMeasure L) = _
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, A ω ^ n * G ω / (n.factorial : ℝ≥0∞)
          ∂configBrownianMeasure L := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with ω hω
      rw [ofReal_exp_nonneg_series ENNReal.toReal_nonneg, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro n
      have hp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hω, ENNReal.ofReal_natCast]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = ∑' n : ℕ, ∫⁻ ω, A ω ^ n * G ω / (n.factorial : ℝ≥0∞)
          ∂configBrownianMeasure L := by
      apply lintegral_tsum
      exact fun n => (((hmA.pow_const n).mul hmG).div_const _).aemeasurable
    _ = _ := tsum_congr fun n =>
      lintegral_configBrownianOccupation_terminal_normalized V F hV hF n T a

end C187.PassB
