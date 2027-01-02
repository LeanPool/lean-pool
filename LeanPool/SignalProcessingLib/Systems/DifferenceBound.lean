/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Pulses
public import LeanPool.SignalProcessingLib.Systems.DifferenceRecovery

/-!
# Energy cost of inverting the first difference

The first difference of a unit rectangle records only two transitions. Increasing
the width gives unbounded input energy at fixed output energy. This concerns gain
in the squared ℓ² norm, independently of BIBO stability of the forward system.
-/

@[expose] public section

namespace SignalProcessingLib

/-- The two edges of a rectangular pulse contribute impulses of opposite signs. -/
theorem firstDifference_dtPulse (m : ℕ) :
    firstDifference (dtPulse m) = dtImpulse - shift (m : ℤ) dtImpulse := by
  rw [dtPulse_eq_steps]
  funext n
  simp only [firstDifference, Pi.sub_apply, shift]
  rw [← dtStep_difference, ← dtStep_difference, sub_right_comm n 1 (m : ℤ)]
  abel

/-- The output energy is independent of the positive pulse width. -/
theorem firstDifference_dtPulse_energy {m : ℕ} (hm : 0 < m) :
    HasDTEnergy (firstDifference (dtPulse m)) 2 := by
  have hne : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have he (n : ℤ) : ‖firstDifference (dtPulse m) n‖ ^ 2 =
      (if n = 0 then 1 else 0) + (if n = (m : ℤ) then 1 else 0) := by
    rw [firstDifference_dtPulse]
    by_cases h : n = 0
    · subst n
      simp [shift, dtImpulse, hm.ne', hne.symm]
    · by_cases h' : n = (m : ℤ)
      · subst n
        simp [shift, dtImpulse, hm.ne']
      · simp [shift, dtImpulse, h, sub_eq_zero, h']
  unfold HasDTEnergy
  simp only [he]
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact (hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_ite_eq (m : ℤ) (1 : ℝ))

/-- On finite-energy inputs the inverse is unique, yet no fixed constant can
bound input energy by that constant times the energy of the first difference. -/
theorem firstDifference_no_inverse_energy_bound :
    ¬ ∃ C : ℝ, ∀ (x : DTSignal ℝ) (E F : ℝ),
      HasDTEnergy x E → HasDTEnergy (firstDifference x) F → E ≤ C * F := by
  rintro ⟨C, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (C * 2) 0)
  have hm' : 0 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hp : 0 < m := by exact_mod_cast hm'
  exact ((le_max_left _ _).trans_lt hm).not_ge
    (h _ _ _ (dtPulse_energy m) (firstDifference_dtPulse_energy hp))

end SignalProcessingLib
