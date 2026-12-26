/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Interface
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Finite lattice chain: bond currents and flux balance

A bond current is the pressure drop divided by the bond impedance. On a
finite segment, the sum of successive flux differences gives the difference
of its endpoints. Separately, amplitudes satisfying the declared pressure
and flow matching equations equal the sharp-interface coefficients.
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

open scoped BigOperators

/-- Sum of successive differences over a finite chain segment. -/
@[expose] def sumDiff (f : Nat → Rat) (n : Nat) : Rat :=
  ∑ i ∈ Finset.range n, (f (i + 1) - f i)

/-- Telescoping gives the endpoint difference. -/
theorem telescoping (f : Nat → Rat) : ∀ n : Nat,
    sumDiff f n = f n - f 0 :=
  Finset.sum_range_sub f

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

/-- Amplitudes satisfying the declared pressure and flow matching conditions
are the sharp-interface amplitudes. -/
theorem step_bounce_eq_reflect (zLight zDense r t : Rat)
    (hl : zLight ≠ 0) (hd : zDense ≠ 0) (hsum : zDense + zLight ≠ 0)
    (hm : Matching zLight zDense r t) :
    r = bounce zDense zLight ∧ t = transmit zLight zDense := by
  simpa only [reflect_eq_bounce] using
    eq_reflect_of_matching zLight zDense r t hl hd hsum hm

/-- The declared reflected and transmitted energy fractions sum to one. -/
theorem step_energy_conservation (zLight zDense : Rat)
    (hl : 0 < zLight) (hd : 0 < zDense) :
    reflectedEnergy zLight zDense + transmittedEnergy zLight zDense = 1 :=
  energy_conservation_of_sum_ne_zero zLight zDense (by grind)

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

end

end LeanPool.BounceInterface
