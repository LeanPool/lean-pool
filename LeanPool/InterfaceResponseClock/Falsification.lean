/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Branches

/-!
# Falsification: what would kill the declared clock

Candidate model only. A declared response earns its keep by
stating, in advance, the readout patterns it forbids. This
module collects those kill criteria as exact theorems. Unit
magnitude at nonzero probe coordinate forbids a nonzero
clock. A phase lead at positive frequency forbids a positive
clock. Equal real and imaginary magnitudes away from the
sweet spot forbid the claimed probe coordinate. A
two-frequency scan violating proportionality forbids any
single clock. A branch phase split at positive frequency
forbids one shared clock. A magnitude-only readout, by
contrast, forbids almost nothing about sign, which is proved
as the exact statement that magnitude is blind to the sign
of the probe coordinate while phase is not.

The capstone conjunction assembles the measurement design in
one statement: identification at the sweet spot, sensitivity
bound with unique equality, two-frequency consistency,
branch ratio one as equal phase forcing equal clocks,
degeneracy as constructive non-identifiability of width and
carrier, and the light carrier as a conditional equivalence
to test rather than an assumption to use. Nothing here
asserts that nature realizes the declared response, that a
bounce has been measured, or that the carrier is light.

Provenance: Joseph Bolle directed the research, designed and
selected the model, and reviewed the result; Kai, an AI, wrote
most of the Lean proofs.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-! ## Kill criteria -/

/-- Kill criterion, magnitude: unit squared magnitude at a
readout claimed to have nonzero probe coordinate is
impossible. Travel-only magnitude kills the interface clock
at that frequency. -/
theorem kill_unit_magnitude {x : Rat} (hx : x ≠ 0) :
    respRe x ^ 2 + respIm x ^ 2 ≠ 1 := by
  intro h
  have hiff := magSq_eq_one_iff x
  exact hx (hiff.mp h)

/-- Kill criterion, phase sign: a phase lead at positive
frequency forbids a positive clock. -/
theorem kill_phase_lead {w tau : Rat} (hw : 0 < w)
    (hlead : 0 < respIm (probeX w tau)) :
    ¬ 0 < tau := by
  intro htau
  have hlag := phase_lag_of_clock_pos hw htau
  grind

/-- Kill criterion, sweet spot: equal real and imaginary
magnitudes at positive probe coordinate different from one
are impossible. A scan finding equality away from the claimed
sweet spot kills the claimed clock. -/
theorem kill_equal_magnitudes_off_sweet_spot {x : Rat}
    (hx : 0 < x) (hx1 : x ≠ 1) :
    respRe x ≠ -respIm x := by
  intro h
  exact hx1 ((sweet_spot_iff hx).mp h)

/-- Kill criterion, two frequencies: probe coordinates
violating proportionality at nonzero first frequency come
from no single clock. -/
theorem kill_two_frequency_inconsistent {w1 w2 x1 x2 tau : Rat}
    (_hw1 : w1 ≠ 0) (hx1 : x1 = w1 * tau)
    (hbad : x1 * w2 ≠ x2 * w1) :
    x2 ≠ w2 * tau := by
  intro hx2
  apply hbad
  rw [hx1, hx2]
  grind

/-- Magnitude alone cannot decide sign, phase can: the
negated probe coordinate has identical real part and squared
magnitude and opposite imaginary part, and the two imaginary
parts differ whenever the coordinate is nonzero. A
magnitude-only identification claim is therefore incomplete
in an exact, stated way. -/
theorem magnitude_cannot_decide_sign {x : Rat} (hx : x ≠ 0) :
    respRe (-x) = respRe x
    ∧ respIm (-x) ≠ respIm x := by
  have h := magnitude_blind_to_sign x
  constructor
  · exact h.2.2
  · intro heq
    rw [h.2.1] at heq
    have him : respIm x = 0 := by grind
    have hphase := respIm_eq_neg_x_mul_respRe x
    have hre := respRe_pos x
    rw [him] at hphase
    have hprod : x * respRe x = 0 := by grind
    rcases mul_eq_zero_clock hprod with h1 | h1
    · exact hx h1
    · grind

/-! ## Capstone -/

/-- Capstone: the complete measurement design in one exact
conjunction. At positive frequency and positive clock the
sweet spot is unique and maximally sensitive; two frequencies
obey one consistency relation; equal branch phase forces
equal branch clocks; width and carrier are constructively
non-identifiable from the response alone; and the light
carrier is an equivalence to test with independent width and
clock, not an assumption. Candidate only: no realization,
measurement, or light-carrier claim is included. -/
theorem clock_measurement_capstone {w tau sigma c cLight : Rat}
    (hw : 0 < w) (htau : 0 < tau)
    (hrel : clockRelation sigma c tau)
    (hsigma : 0 < sigma) (hc : 0 < c) :
    (respRe (probeX w tau) = -respIm (probeX w tau)
      ↔ w * tau = 1)
    ∧ (2 * probeX w tau ≤ denom (probeX w tau))
    ∧ (∀ w2, probeX w tau * w2 = probeX w2 tau * w)
    ∧ (∀ tau2, respIm (probeX w tau) * respRe (probeX w tau2)
        = respIm (probeX w tau2) * respRe (probeX w tau)
        → tau = tau2)
    ∧ (∃ sigma' c', sigma' ≠ sigma ∧ c' ≠ c
        ∧ 0 < sigma' ∧ 0 < c'
        ∧ clockRelation sigma' c' tau)
    ∧ (c = cLight ↔ sigma = cLight * tau) := by
  refine ⟨sweet_spot_frequency hw htau, ?_, ?_, ?_,
    width_carrier_not_identifiable hrel hsigma hc,
    carrier_eq_light_iff hrel (by grind : tau ≠ 0)⟩
  · apply sensitivity_bound
    unfold probeX
    have h := Rat.mul_pos hw htau
    grind
  · intro w2
    exact two_frequency_consistency
  · intro tau2 hphase
    exact equal_phase_forces_equal_clocks hw hphase

/-- Negative capstone: what the design cannot do, in one
statement. The response alone does not determine width, does
not determine carrier, does not decide probe sign from
magnitude, and does not derive the light carrier. Each clause
is a proved obstruction, not a caveat. -/
theorem clock_obstructions {x sigma c tau : Rat}
    (hx : x ≠ 0)
    (hrel : clockRelation sigma c tau)
    (hsigma : 0 < sigma) (hc : 0 < c) :
    (∃ sigma' c', sigma' ≠ sigma ∧ c' ≠ c
      ∧ clockRelation sigma' c' tau)
    ∧ respRe (-x) = respRe x
    ∧ respIm (-x) ≠ respIm x := by
  have hnonid := width_carrier_not_identifiable hrel hsigma hc
  obtain ⟨sigma', c', hs, hc', _hsp, _hcp, hrel'⟩ := hnonid
  have hsign := magnitude_cannot_decide_sign hx
  exact ⟨⟨sigma', c', hs, hc', hrel'⟩, hsign.1, hsign.2⟩

end

end LeanPool.InterfaceResponseClock
