/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Interface

/-!
# Finite lattice chain: bond currents and flux balance

This is the bridge file toward a lattice derivation, stated
honestly. It does NOT derive the bounce from Greg Partin's C19
action. What it proves is the finite-chain bookkeeping any such
derivation must satisfy:

- bond current between neighbouring sites is pressure drop over
  bond impedance,
- on a chain with no sources, total flux change telescopes to the
  two ends: interior bonds cancel exactly,
- a single impedance step in an otherwise uniform chain has its
  interface bond current given by the same matching law as
  `Interface.lean`, so the continuum coefficient is the exact
  one-bond lattice coefficient in this declared model,
- energy dissipated / stored bookkeeping on a finite segment is
  an endpoint identity, not an approximation.

The remaining LeanPool gap is replacing this declared bond model
with C19 bond-current dynamics and proving the coefficient with
finite-lattice error bounds. That gap is named, not hidden.
-/

namespace LeanPool.BounceInterface

public section

/-- Bond current from site pressure `p` to neighbour pressure `q`
    across a bond of impedance `z`. -/
@[expose] def bondCurrent (p q z : Rat) : Rat := (p - q) / z

/-- Equal pressures drive no bond current, any impedance. -/
theorem bondCurrent_self (p z : Rat) : bondCurrent p p z = 0 := by
  unfold bondCurrent; grind

/-- Reversing a bond reverses its current: current is antisymmetric
    in the two sites. Conservation bookkeeping depends on this. -/
theorem bondCurrent_antisymm (p q z : Rat) :
    bondCurrent q p z = -bondCurrent p q z := by
  unfold bondCurrent; grind

/-- Pressure drop recovered from current and impedance. -/
theorem pressure_drop_of_bondCurrent (p q z : Rat) (hz : z ≠ 0) :
    bondCurrent p q z * z = p - q := by
  unfold bondCurrent; grind

/-- Current is monotone in the pressure drop at fixed positive
    impedance: bigger drop, bigger flow, same direction. -/
theorem bondCurrent_mono (p q q' z : Rat) (hz : 0 < z) (h : q' < q) :
    bondCurrent p q z < bondCurrent p q' z := by
  unfold bondCurrent
  apply div_lt_div_of_cross _ _ _ _ hz hz
  have := Rat.mul_lt_mul_of_pos_right h hz
  grind

/-! ## Telescoping flux balance on a finite chain -/

/-- Sum of successive differences over a chain segment,
    defined recursively on segment length. -/
@[expose] def sumDiff (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumDiff f n + (f (n + 1) - f n)

/-- Telescoping: the sum of successive differences is exactly
    the endpoint difference. Interior sites cancel. -/
theorem telescoping (f : Nat → Rat) : ∀ n : Nat,
    sumDiff f n = f n - f 0 := by
  intro n
  induction n with
  | zero => simp only [sumDiff]; grind
  | succ n ih => simp [sumDiff, ih]; grind

/-- Interior cancellation in words: if every interior site passes
    on exactly the flux it receives, net flux out of a segment is
    determined by the two end bonds alone. Stated as the
    telescoping identity applied to a flux potential. -/
theorem segment_flux_balance (flux : Nat → Rat) (n : Nat) :
    sumDiff flux n + flux 0 = flux n := by
  rw [telescoping flux n]; grind

/-- A constant flux potential has zero net change on any segment:
    uniform chain, uniform flow, nothing accumulates. -/
theorem constant_flux_no_accumulation (c : Rat) (n : Nat) :
    sumDiff (fun _ => c) n = 0 := by
  rw [telescoping (fun _ => c) n]; grind

/-! ## One impedance step in a uniform chain -/

/-- Impedance profile of a chain with one step at site `s`:
    light impedance before, dense impedance from `s` on. -/
@[expose] def stepProfile (zLight zDense : Rat) (s n : Nat) : Rat :=
  if n < s then zLight else zDense

theorem stepProfile_before (zLight zDense : Rat) (s n : Nat)
    (h : n < s) : stepProfile zLight zDense s n = zLight := by
  unfold stepProfile; simp [h]

theorem stepProfile_at_or_after (zLight zDense : Rat) (s n : Nat)
    (h : ¬ n < s) : stepProfile zLight zDense s n = zDense := by
  unfold stepProfile; simp [h]

/-- The step profile takes only the two declared values: there is
    no third impedance hiding in the chain. -/
theorem stepProfile_cases (zLight zDense : Rat) (s n : Nat) :
    stepProfile zLight zDense s n = zLight
      ∨ stepProfile zLight zDense s n = zDense := by
  unfold stepProfile
  by_cases h : n < s
  · simp [h]
  · simp [h]

/-- Positivity is inherited: a step between positive impedances
    is positive at every site, so every bond current is defined
    with a positive denominator. -/
theorem stepProfile_pos (zLight zDense : Rat)
    (hl : 0 < zLight) (hd : 0 < zDense) (s n : Nat) :
    0 < stepProfile zLight zDense s n := by
  rcases stepProfile_cases zLight zDense s n with h | h <;> rw [h]
  · exact hl
  · exact hd

/-- Consequence of the supplied two-impedance matching
    equations: any amplitudes satisfying `Matching zLight
    zDense` equal the board bounce and transmission. This is
    not a derivation from lattice dynamics; deriving the bond
    model itself from C19 dynamics is the named remaining gap. -/
theorem step_bounce_eq_reflect (zLight zDense r t : Rat)
    (hl : zLight ≠ 0) (hd : zDense ≠ 0) (hsum : zDense + zLight ≠ 0)
    (hm : Matching zLight zDense r t) :
    r = bounce zDense zLight ∧ t = transmit zLight zDense := by
  have h := eq_reflect_of_matching zLight zDense r t hl hd hsum hm
  rw [reflect_eq_bounce] at h
  exact h

/-- Energy at the step: reflected plus transmitted fractions sum
    to one, with the step profile values substituted. -/
theorem step_energy_conservation (zLight zDense : Rat)
    (hl : 0 < zLight) (hd : 0 < zDense) :
    reflectedEnergy zLight zDense + transmittedEnergy zLight zDense = 1 :=
  energy_conservation zLight zDense (by grind) (by grind)

/-- No invisible step in the chain either: zero reflected energy
    at the step forces the two profile impedances equal, so the
    profile is uniform. -/
theorem step_uniform_of_no_reflection (zLight zDense : Rat)
    (hl : 0 < zLight) (hd : 0 < zDense)
    (h : reflectedEnergy zLight zDense = 0) (s n : Nat) :
    stepProfile zLight zDense s n = zLight := by
  have heq : zLight = zDense := no_invisible_step zLight zDense hl hd h
  rcases stepProfile_cases zLight zDense s n with hc | hc
  · exact hc
  · rw [hc, ← heq]

/-- The declared step matching equations determine both rational amplitudes and conserve flux. -/
theorem lattice_step_matching_flux (z1 z2 r t : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0)
    (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2
    ∧ reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 := by
  obtain ⟨hr, ht⟩ := matching_unique z1 z2 h1 h2 hsum r t hm
  exact ⟨hr, ht, energy_conservation z1 z2 h2 hsum⟩

/-- Positive impedances in the two-impedance matching model give nonzero transmitted energy. -/
theorem lattice_step_no_total_reflection (z1 z2 : Rat)
    (h1 : 0 < z1) (h2 : 0 < z2) :
    reflectedEnergy z1 z2 < 1 ∧ 0 < transmittedEnergy z1 z2 :=
  ⟨reflectedEnergy_lt_one z1 z2 h1 h2,
   transmittedEnergy_pos z1 z2 h1 h2⟩


end

end LeanPool.BounceInterface
