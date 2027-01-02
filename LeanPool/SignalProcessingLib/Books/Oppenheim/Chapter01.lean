/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Books.Oppenheim.Examples01
public import LeanPool.SignalProcessingLib.Signals.SymmetryEnergy
public import LeanPool.SignalProcessingLib.Signals.SinusoidPower
public import LeanPool.SignalProcessingLib.Signals.Resampling
public import LeanPool.SignalProcessingLib.Signals.StepValues
public import LeanPool.SignalProcessingLib.Signals.OneSided
public import LeanPool.SignalProcessingLib.Systems.Accumulation
public import LeanPool.SignalProcessingLib.Signals.Waveforms
public import LeanPool.SignalProcessingLib.Signals.PeriodicPower
public import LeanPool.SignalProcessingLib.Signals.Sampling
public import LeanPool.SignalProcessingLib.Systems.DifferenceBound
public import LeanPool.SignalProcessingLib.Systems.Gain

/-!
# Signals and Systems, Chapter 1

A companion to A. V. Oppenheim, A. S. Willsky and S. H. Nawab, second edition.
Reusable results live in the topic modules. These applications combine several of them.
The file `Examples01` contributes a second set of applications. The chapter guide
maps all twenty worked-example topics to executable checks and documents their scope.

* 1.1 Signals, energy and power — `HasCTEnergy.zero_power` and `HasDTEnergy.zero_power`.
* 1.2 Time operations and symmetry — `affineTime_comp` and `even_odd_unique`.
* 1.3 Exponentials — `periodic_dtTone_iff_rational` and `sampled_tones_eq_iff`.
* 1.4 Steps and impulses — `impulse_expansion` and `ctStep_weak_derivative`.
* 1.5 Interconnections — `Causal.cascade` and `feedback_gain_unique`.
* 1.6 System properties — `causal_shift_iff` and `memoryless_lti_iff_gain`.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter01

/-- Sampling a right-continuous step on a positive grid gives the discrete step. -/
theorem sample_step {τ : ℝ} (hτ : 0 < τ) : sample τ ctStep = dtStep :=
  funext (sample_ctStep hτ)

/-- Differencing the samples detects the jump, with unit energy and zero average power. -/
theorem sampled_step_difference {τ : ℝ} (hτ : 0 < τ) :
    let y := firstDifference (sample τ ctStep)
    y = dtImpulse ∧ HasDTEnergy y 1 ∧ HasDTPower y 0 := by
  rw [sample_step hτ, firstDifference_step]
  exact ⟨rfl, by simpa using shifted_impulse_energy 0, by simpa using shifted_impulse_power 0⟩

/-- Sampling a complex tone preserves unit power, including when aliasing gives DC. -/
theorem sampled_tone_power (ω τ : ℝ) : HasDTPower (sample τ (ctTone ω)) 1 := by
  rw [sample_ctTone]
  exact dtTone_power _

/-- A causal and stable linear time-invariant system can lose information. -/
theorem difference_properties :
    let S : System ℤ ℝ := firstDifference
    Causal S ∧ BIBOStable S ∧ Linear S ∧ TimeInvariant S ∧ ¬ Memoryless S ∧ ¬ Recoverable S :=
  ⟨causal_firstDifference, biboStable_firstDifference, linear_firstDifference,
    timeInvariant_firstDifference, not_memoryless_firstDifference, not_recoverable_firstDifference⟩

/-- For an unrestricted representative, even zero total energy allows a sampled
tone of power one. A continuous representative would rule out this example. -/
theorem zero_energy_sampled_tone (Ω : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ x : CTSignal ℂ, HasCTEnergy x 0 ∧ sample τ x = dtTone Ω ∧ HasDTPower (sample τ x) 1 := by
  have he : HasCTEnergy (0 : CTSignal ℂ) 0 := by simp [HasCTEnergy]
  obtain ⟨x, _, hx, hs⟩ := he.with_samples hτ.ne' (dtTone Ω)
  exact ⟨x, hx, hs, hs.symm ▸ dtTone_power Ω⟩

/-- With a width aligned to the sampling grid, one pulse exhibits three distinct
energy scales. The time spacing converts the sample count into a duration. -/
theorem pulse_energies {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ) :
    let x := ctPulse (m * τ)
    HasCTEnergy x (m * τ) ∧ HasDTEnergy (sample τ x) m ∧
      HasDTEnergy (firstDifference (sample τ x)) 2 := by
  dsimp only
  rw [sample_ctPulse m hτ]
  exact ⟨ctPulse_energy (by positivity), dtPulse_energy m, firstDifference_dtPulse_energy hm⟩

/-- Injectivity on finite-energy sequences does not ensure bounded inverse gain. -/
theorem unique_recovery_without_energy_bound :
    Set.InjOn (firstDifference : System ℤ ℝ) {x | ∃ E, HasDTEnergy x E} ∧
      ¬ ∃ C : ℝ, ∀ (x : DTSignal ℝ) (E F : ℝ),
        HasDTEnergy x E → HasDTEnergy (firstDifference x) F → E ≤ C * F :=
  ⟨firstDifference_injOn_finiteEnergy, firstDifference_no_inverse_energy_bound⟩

end SignalProcessingLib.Books.Oppenheim.Chapter01
