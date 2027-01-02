/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.AffineTime
public import LeanPool.SignalProcessingLib.Signals.ToneSums
public import LeanPool.SignalProcessingLib.Signals.Jumps
public import LeanPool.SignalProcessingLib.Systems.FirstOrder
public import LeanPool.SignalProcessingLib.Systems.Causality
public import LeanPool.SignalProcessingLib.Systems.TimeMaps
public import LeanPool.SignalProcessingLib.Systems.Pointwise

/-!
# Chapter 1 applications

Selected combinations of topic results for the worked examples in the second
edition. The numbering in the companion guide identifies the mathematical ideas.
Graphical examples use identities for all input signals or finite lists of jumps.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter01

open Real

/-- An arbitrary pair of frequencies can be written in center and offset coordinates. -/
theorem two_tone_envelope (a b t : ℝ) :
    ‖ctTone a t + ctTone b t‖ = 2 * |cos ((a - b) / 2 * t)| := by
  have h := ctTone_sidebands_norm ((a + b) / 2) ((a - b) / 2) t
  rwa [show (a + b) / 2 + (a - b) / 2 = a by ring,
    show (a + b) / 2 - (a - b) / 2 = b by ring] at h

/-- Two unit tones with periods three and eight repeat for the first time at 24. -/
theorem two_tone_period_24 :
    FundamentalPeriod (dtTone (2 * π / 3) + dtTone (3 * π / 4)) 24 := by
  have h₁ : FundamentalPeriod (dtTone (2 * π / 3)) 3 := by
    let q : ℚ := ⟨1, 3, by decide, by decide⟩
    have h : 2 * π / 3 / (2 * π) = (q : ℝ) := by
      rw [Rat.cast_def]
      norm_num [q]
      field_simp
    exact fundamentalPeriod_dtTone h
  have h₂ : FundamentalPeriod (dtTone (3 * π / 4)) 8 := by
    let q : ℚ := ⟨3, 8, by decide, by decide⟩
    have h : 3 * π / 4 / (2 * π) = (q : ℝ) := by
      rw [Rat.cast_def]
      norm_num [q]
      field_simp
      norm_num
    exact fundamentalPeriod_dtTone h
  refine ⟨by decide, (dtTone_sum_periods h₁ h₂ _).mpr (by decide), ?_⟩
  intro N hn hN
  obtain ⟨h₃, h₈⟩ := (dtTone_sum_periods h₁ h₂ N).mp hN
  omega

/-- Each jump contributes its height times the test value. The slope term
remains an ordinary integral. Repeated breakpoints are permitted. -/
theorem piecewise_affine_derivative {ι : Type*} (s : Finset ι) (a b m : ι → ℝ) :
    HasWeakDerivative (∑ i ∈ s, switchedLine (a i) (b i) (m i))
      (fun φ => ∑ i ∈ s, (b i * φ (a i) + m i * ∫ t in Set.Ioi (a i), φ t)) := by
  have h := HasWeakDerivative.sum s (fun i => switchedLine (a i) (b i) (m i))
    (fun i φ => b i * φ (a i) + m i * ∫ t in Set.Ioi (a i), φ t)
    (fun i _ => switchedLine_derivative (a i) (b i) (m i))
  intro φ hφ hc
  simpa only [Finset.sum_apply] using h φ hφ hc

/-- After matching coefficients, the voltage and velocity models describe
the same relation on signals. This assumes the two respective balance laws. -/
theorem circuit_drag_equivalence {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (x y : CTSignal ℝ) :
    RCEquation R C x y ↔ DragEquation (R * C) 1 x y := by
  rw [rc_iff_firstOrder hR hC, drag_iff_firstOrder (mul_pos hR hC)]

/-- With a unit deposit multiplier the past balance and all subsequent deposits
have separate contributions. -/
theorem balance_after {r : ℝ} {x y : DTSignal ℝ} (h : Recurrence (1 + r) 1 x y) (m : ℕ) :
    y m = (1 + r) ^ m * y 0 + ∑ k ∈ Finset.range m, (1 + r) ^ k * x (m - (k : ℤ)) := by
  simpa using h.unroll m m

/-- Positive damping gives a strictly contractive coefficient in the backward
Euler recurrence. A common initial state then determines every later sample. -/
theorem backwardEuler_unique_after {a τ b : ℝ} {x y z : DTSignal ℝ} (ha : 0 < a) (ht : 0 < τ)
    (hy : BackwardEuler a b τ x y) (hz : BackwardEuler a b τ x z) (he : y 0 = z 0) :
    0 < 1 / (1 + a * τ) ∧ 1 / (1 + a * τ) < 1 ∧ ∀ n ≥ (0 : ℤ), y n = z n := by
  have hd : 0 < 1 + a * τ := by positivity
  rw [backwardEuler_iff ht hd.ne'] at hy hz
  refine ⟨by positivity, (div_lt_iff₀ hd).mpr ?_, fun n hn => hy.eq_after hz he hn⟩
  rw [one_mul]
  exact lt_add_of_pos_right _ (mul_pos ha ht)

/-- Reading a reversed sequence is invertible and bounded, but noncausal. -/
theorem time_reversal_properties :
    Recoverable (reflect : System ℤ ℝ) ∧ BIBOStable (reflect : System ℤ ℝ) ∧
      ¬ Causal (reflect : System ℤ ℝ) :=
  ⟨⟨reflect, fun x => reflect_reflect x⟩, biboStable_timeMap (fun n => -n), not_causal_reflect⟩

/-- Static nonlinearities and time-varying multipliers separate linearity
from time invariance in both directions. -/
theorem independent_properties :
    (Linear (multiplier (fun t : ℝ => t)) ∧ ¬ TimeInvariant (multiplier (fun t : ℝ => t))) ∧
    (TimeInvariant (pointwise (fun v : ℝ => v ^ 2) : System ℝ ℝ) ∧
      ¬ Linear (pointwise (fun v : ℝ => v ^ 2) : System ℝ ℝ)) := by
  refine ⟨⟨linear_multiplier _, ?_⟩, timeInvariant_pointwise _, not_linear_pointwise_square⟩
  rw [timeInvariant_multiplier_iff]
  exact fun h => one_ne_zero (h 1)

/-- A concrete affine response violates superposition but has linear increments. -/
theorem offset_response :
    ¬ Linear (biasedGain 2 3 : System ℤ ℝ) ∧
      ∀ x y : DTSignal ℝ, biasedGain 2 3 x - biasedGain 2 3 y = gain 2 (x - y) := by
  exact ⟨fun h => (by norm_num : (3 : ℝ) ≠ 0) ((linear_biasedGain_iff _ _).mp h),
    biasedGain_difference _ _⟩

end SignalProcessingLib.Books.Oppenheim.Chapter01
