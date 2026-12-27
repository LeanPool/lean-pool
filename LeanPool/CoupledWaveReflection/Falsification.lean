/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Attainment

/-! # Falsification kill criteria and capstone
Each criterion is a contrapositive of a proved statement about the
specified coupled evolution, so it rules out that behaviour inside
this model; it is not by itself a physical measurement claim:
reflected or transmitted energy exceeding incident energy in evolved states, a
reflection sign contradicting the impedance ordering, no reflection at
unmatched impedances, a coefficient outside its proved range, an outgoing
signal before the packet could have arrived, or a segment-energy jump unequal
to the boundary flux. Candidate model only.
Kai wrote most Lean proofs. Joe Bolle led the research, design, and review.
-/

namespace LeanPool.CoupledWaveReflection

public section

theorem reflected_energy_not_exceeding {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) : ¬ a * a / zL
      < outL zL zR a 0 * outL zL zR a 0 / zL := by
  have h := reflected_flux_le_incident hL hR a
  grind

theorem transmitted_energy_not_exceeding {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) : ¬ a * a / zL
      < outR zL zR a 0 * outR zL zR a 0 / zR := by
  have h := transmitted_flux_le_incident hL hR a
  grind

/-- Wrong-sign reflection kills the claimed ordering: a
positive incident amplitude reflected positively forces the right medium to be
higher-impedance, and reflected negatively forces it lower-impedance.
-/
theorem wrong_sign_kills_ordering {zL zR a : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (ha : 0 < a) : (0 < outL zL zR a 0 → zL < zR)
      ∧ (outL zL zR a 0 < 0 → zR < zL) ∧ (outL zL zR a 0 = 0 → zL = zR) := by
  have h : zL + zR ≠ 0 := by grind
  rw [outL_one_sided h]
  refine ⟨fun hpos => ?_, fun hneg => ?_, fun hzero => ?_⟩
  · by_cases hle : zL < zR
    · exact hle
    · exfalso
      have hc : reflCoeff zL zR ≤ 0 := by
        by_cases heq : zL = zR
        · have h0 := (reflCoeff_eq_zero_iff hL hR).mpr heq
          grind
        · have hlt : zR < zL := by grind
          have h0 := (reflCoeff_neg_iff hL hR).mpr hlt
          grind
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (show (0:Rat) ≤ a by grind) hc
      grind
  · by_cases hle : zR < zL
    · exact hle
    · exfalso
      have hc : 0 ≤ reflCoeff zL zR := by
        by_cases heq : zL = zR
        · have h0 := (reflCoeff_eq_zero_iff hL hR).mpr heq
          grind
        · have hlt : zL < zR := by grind
          have h0 := (reflCoeff_pos_iff hL hR).mpr hlt
          grind
      have hprod := Rat.mul_nonneg hc
        (show (0:Rat) ≤ a by grind)
      grind
  · have hc : reflCoeff zL zR = 0 := by
      cases Rat.mul_eq_zero.mp hzero with
      | inl h1 => exact h1
      | inr h1 => grind
    exact (reflCoeff_eq_zero_iff hL hR).mp hc

theorem coefficient_range_kill {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : ¬ 1 ≤ reflCoeff zL zR
      ∧ ¬ reflCoeff zL zR ≤ -1 ∧ ¬ 2 ≤ transCoeff zL zR
      ∧ ¬ transCoeff zL zR ≤ 0 ∧ ¬ 1 < transFrac zL zR
      ∧ ¬ reflFrac zL zR < 0 := by
  obtain ⟨h1, h2⟩ := reflCoeff_abs_bounds hL hR
  obtain ⟨h3, h4⟩ := transCoeff_bounds hL hR
  have h5 := transFrac_le_one hL hR
  have h6 := reflFrac_nonneg zL zR
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem early_signal_kill {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (A : Rat) (n t i : Nat)
    (ht : t ≤ n) : (evolve zL zR t (spikeState A n)).ll i = 0
      ∧ (evolve zL zR t (spikeState A n)).rr i = 0 := by
  have h : zL + zR ≠ 0 := by grind
  rw [evolve_spike_before h A n t ht]
  exact ⟨rfl, rfl⟩

theorem energy_jump_kill {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState)
    (n : Nat) {jump : Rat}
    (hjump : jump
      ≠ (s.lr (n + 1) * s.lr (n + 1)) / zL + (s.rl (n + 1) * s.rl (n + 1)) / zR
        - (s.ll n * s.ll n) / zL
        - (s.rr n * s.rr n) / zR) : segEnergy zL zR (step zL zR s) (n + 1)
        - segEnergy zL zR s (n + 1)
      ≠ jump := by
  rw [segEnergy_step hL hR s n]
  exact fun h => hjump h.symm

/-! ## Main declarations: falsification and capstone -/
/-- Main: model-internal kill criteria. Reflected or
transmitted energy exceeding incident, wrong-sign reflection against the
-/
theorem falsification_kill_criteria :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a : Rat) (n t i : Nat), ¬ a * a / zL
          < outL zL zR a 0 * outL zL zR a 0 / zL ∧ ¬ a * a / zL
            < outR zL zR a 0 * outR zL zR a 0 / zR
        ∧ (0 < a → 0 < outL zL zR a 0 → zL < zR)
        ∧ (0 < a → outL zL zR a 0 < 0 → zR < zL) ∧ ¬ 1 ≤ reflCoeff zL zR
        ∧ ¬ transCoeff zL zR ≤ 0 ∧ (t ≤ n
            → (evolve zL zR t (spikeState a n)).ll i = 0
              ∧ (evolve zL zR t (spikeState a n)).rr i = 0)
        ∧ (∀ s : WaveState, ∀ jump : Rat,
            jump ≠ (s.lr (n + 1) * s.lr (n + 1)) / zL
              + (s.rl (n + 1) * s.rl (n + 1)) / zR
              - (s.ll n * s.ll n) / zL
              - (s.rr n * s.rr n) / zR → segEnergy zL zR (step zL zR s) (n + 1)
                - segEnergy zL zR s (n + 1)
              ≠ jump) := by
  intro zL zR hL hR a n t i
  exact ⟨reflected_energy_not_exceeding hL hR a,
    transmitted_energy_not_exceeding hL hR a,
    fun ha => (wrong_sign_kills_ordering hL hR ha).1,
    fun ha => (wrong_sign_kills_ordering hL hR ha).2.1,
    (coefficient_range_kill hL hR).1, (coefficient_range_kill hL hR).2.2.2.1,
    fun ht => early_signal_kill hL hR a n t i ht,
    fun s jump hj => energy_jump_kill hL hR s n hj⟩

/-- Main: capstone. The coupled two-medium evolution
attains reflection and transmission at the BounceInterface coefficients, conserves
-/
theorem capstone_coupled_wave_reflection :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (A : Rat) (n k : Nat), evolve zL zR (n + 1 + k) (spikeState A n)
          = reflectedState (reflCoeff zL zR * A)
              (transCoeff zL zR * A) k ∧ outL zL zR A 0 * outL zL zR A 0 / zL
            + outR zL zR A 0 * outR zL zR A 0 / zR = A * A / zL
        ∧ reflFrac zL zR + transFrac zL zR = 1
        ∧ (reflCoeff zL zR = 0 ↔ zL = zR) ∧ (0 < reflCoeff zL zR ↔ zL < zR)
        ∧ zR / zL = (1 + reflCoeff zL zR) / (1 - reflCoeff zL zR)
        ∧ segEnergy zL zR
              (evolve zL zR (n + 1 + k) (spikeState A n))
              (k + 1) = segEnergy zL zR (spikeState A n) (n + 1) := by
  intro zL zR hL hR A n k
  have h : zL + zR ≠ 0 := by grind
  exact ⟨evolve_spike_after h A n k, flux_partition hL hR A,
    reflFrac_add_transFrac hL hR, reflCoeff_eq_zero_iff hL hR,
    reflCoeff_pos_iff hL hR, ratio_of_reflCoeff hL hR,
    packet_energy_conserved hL hR A n k⟩

end

end LeanPool.CoupledWaveReflection
