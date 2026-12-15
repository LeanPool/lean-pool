/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187OccupationRecurrence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Short-time exponential moment of physical Brownian occupation

The first occupation estimate ensures finiteness almost surely. The
normalized native moments then instantiate the existing Khasminskii bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

/-- The native Brownian occupation is finite almost surely and has the
Khasminskii exponential bound under the uniform first occupation estimate. -/
theorem configBrownian_khasminskii_shortTime {L : ℕ}
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V)
    {τ : ℝ} {q : ℝ≥0∞} (hq : q < 1)
    (hfirst : ∀ t ∈ Icc 0 τ, ∀ x : KatoConfiguration L,
      (∫⁻ s in Icc 0 t, ∫⁻ y, V y ∂configFreeLaw x s.toNNReal) ≤ q)
    (T : ℝ) (hT : T ∈ Icc 0 τ) (a : KatoConfiguration L) :
    (∀ᵐ ω ∂configBrownianMeasure L,
        (∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)) ≠ ∞) ∧
      (∫⁻ ω, ENNReal.ofReal
        (Real.exp ((∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)).toReal))
        ∂configBrownianMeasure L) ≤ (1 - q)⁻¹ := by
  let A (ω : BrownianConfigurationPaths L) :=
    ∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)
  have hA : Measurable A := measurable_configBrownianOccupation a T V hV
  have h1 : (∫⁻ ω, A ω ∂configBrownianMeasure L) ≤ q := by
    rw [show (∫⁻ ω, A ω ∂configBrownianMeasure L) =
      ∫⁻ s in Icc 0 T, ∫⁻ y, V y ∂configFreeLaw a s.toNNReal from
        lintegral_configBrownianOccupation a T V hV]
    exact hfirst T hT a
  have hfin : ∀ᵐ ω ∂configBrownianMeasure L, A ω ≠ ∞ :=
    (ae_lt_top hA (h1.trans_lt (hq.trans ENNReal.one_lt_top)).ne).mono fun _ h => h.ne
  refine ⟨hfin, ?_⟩
  have hmoment (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal ((A ω).toReal ^ n / (n.factorial : ℝ))
        ∂configBrownianMeasure L) =
      C187.orderedOccupationMoment (fun s x => configFreeLaw x s.toNNReal) V n T a := by
    calc
      _ = ∫⁻ ω, A ω ^ n / (n.factorial : ℝ≥0∞) ∂configBrownianMeasure L := by
        apply lintegral_congr_ae
        filter_upwards [hfin] with ω hω
        have hp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hω, ENNReal.ofReal_natCast]
      _ = _ := lintegral_configBrownianOccupation_normalized V hV n T a
  exact C187.khasminskii_exponential_moment_bound (fun s x => configFreeLaw x s.toNNReal)
    V hq hfirst T hT a (configBrownianMeasure L) (fun ω => (A ω).toReal)
    hA.ennreal_toReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hmoment

end C187.PassB
