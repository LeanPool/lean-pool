/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Basic

/-!
# Interface matching: where the bounce coefficient comes from

The bounce coefficient is not asserted here. It is derived as the
unique solution of two matching conditions at a sharp interface
between two regions of positive impedance.

Model (declared, candidate only):
- incident pressure amplitude normalised to `1` in region 1,
- reflected pressure amplitude `r` in region 1,
- transmitted pressure amplitude `t` in region 2,
- pressure is continuous across the interface: `1 + r = t`,
- volume flow is continuous: `(1 - r) / z1 = t / z2`.
  The reflected wave carries flow with the opposite sign because it
  travels back into region 1.

From those two equations alone this file proves
`r = (z2 - z1) / (z2 + z1)` and `t = 2 * z2 / (z2 + z1)`,
existence and uniqueness of the pair, sign inversion when the two
regions are swapped, the equal-impedance no-bounce case, and the
exact energy-flux split. This is the continuum / coarse-grained
interface law. Deriving the same coefficient from C19 bond-current
dynamics, with finite-lattice error bounds, is the remaining
LeanPool gap and is NOT claimed here.
-/

namespace LeanPool.BounceInterface

public section

/-- The two interface matching conditions, as a structure so the
    hypotheses are named rather than smuggled. -/
structure Matching (z1 z2 r t : Rat) : Prop where
  pressure : 1 + r = t
  flow : (1 - r) / z1 = t / z2

/-- Reflection coefficient forced by matching, region 1 to region 2.
    Note the order: incident side first. `bounce zDense zLight` in
    Basic is this with dense as region 2. -/
@[expose] def reflect (z1 z2 : Rat) : Rat := (z2 - z1) / (z2 + z1)

/-- Transmission (pressure) coefficient forced by matching. -/
@[expose] def transmit (z1 z2 : Rat) : Rat := 2 * z2 / (z2 + z1)

/-- The derived coefficients really do satisfy both matching
    conditions. Existence half of the interface law. -/
theorem matching_of_reflect_transmit (z1 z2 : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) :
    Matching z1 z2 (reflect z1 z2) (transmit z1 z2) := by
  constructor <;> unfold reflect transmit <;> grind

/-- Any pair satisfying matching must be the derived pair.
    Uniqueness half: the coefficient is forced, not chosen. -/
theorem eq_reflect_of_matching (z1 z2 r t : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0)
    (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2 := by
  obtain ⟨hp, hf⟩ := hm
  unfold reflect transmit
  constructor <;> grind

/-- Headline: matching determines the bounce uniquely. -/
theorem matching_unique (z1 z2 : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0)
    (r t : Rat) (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2 :=
  eq_reflect_of_matching z1 z2 r t h1 h2 hsum hm

/-- Relation to Basic.bounce: reflecting off the dense region from
    the light side is exactly the board's bounce amplitude. -/
theorem reflect_eq_bounce (zLight zDense : Rat) :
    reflect zLight zDense = bounce zDense zLight := by
  unfold reflect bounce; grind

/-- Equal impedance: no bounce, full pressure transmission. -/
theorem reflect_self (z : Rat) (_hz : z ≠ 0) : reflect z z = 0 := by
  unfold reflect; grind

theorem transmit_self (z : Rat) (hz : z ≠ 0) : transmit z z = 1 := by
  unfold transmit; grind

/-- Sign inversion: swapping the regions negates the reflection.
    Going dense-to-light flips the reflected phase; light-to-dense
    does not. This is the phase-inversion readout. -/
theorem reflect_swap (z1 z2 : Rat) (_hsum : z2 + z1 ≠ 0) :
    reflect z2 z1 = -reflect z1 z2 := by
  unfold reflect; grind

/-- Transmission amplitudes in the two directions sum to 2. -/
theorem transmit_add_transmit_swap (z1 z2 : Rat) (hsum : z2 + z1 ≠ 0) :
    transmit z1 z2 + transmit z2 z1 = 2 := by
  unfold transmit; grind

/-- Pressure transmission is `1 + r`, directly from matching. -/
theorem transmit_eq_one_add_reflect (z1 z2 : Rat) (hsum : z2 + z1 ≠ 0) :
    transmit z1 z2 = 1 + reflect z1 z2 := by
  unfold transmit reflect; grind

/-- Sign of the bounce is the sign of the impedance step. -/
theorem reflect_pos_iff (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    0 < reflect z1 z2 ↔ z1 < z2 := by
  unfold reflect
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < z2 + z1)]
  constructor <;> intro h <;> grind

theorem reflect_neg_iff (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    reflect z1 z2 < 0 ↔ z2 < z1 := by
  unfold reflect
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < z2 + z1)]
  constructor <;> intro h <;> grind

theorem reflect_eq_zero_iff (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    reflect z1 z2 = 0 ↔ z1 = z2 := by
  unfold reflect
  constructor
  · intro h
    have : z2 - z1 = 0 := by grind
    grind
  · intro h; rw [← h]; grind

/-- For positive impedances the reflection is strictly inside
    (-1, 1): a passive interface never amplifies. -/
theorem reflect_mem (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    -1 < reflect z1 z2 ∧ reflect z1 z2 < 1 := by
  have h := bounce_abs_lt_one z2 z1 h2 h1
  rwa [← reflect_eq_bounce] at h

/-- Pressure transmission into a denser region exceeds 1 (up to 2),
    while energy transmission stays below 1. Amplitude is not
    energy; the flux theorems below keep them separate. -/
theorem transmit_gt_one_of_lt (z1 z2 : Rat) (h1 : 0 < z1) (h12 : z1 < z2) :
    1 < transmit z1 z2 := by
  unfold transmit
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < z2 + z1)]
  grind

theorem transmit_lt_two (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    transmit z1 z2 < 2 := by
  unfold transmit
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < z2 + z1)]
  grind

theorem transmit_pos (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    0 < transmit z1 z2 := by
  unfold transmit
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < z2 + z1)]
  grind

/-! ## Energy flux split, exact -/

/-- Reflected energy fraction. -/
@[expose] def reflectedEnergy (z1 z2 : Rat) : Rat := reflect z1 z2 ^ 2

/-- Transmitted energy fraction: flux is pressure squared over
    impedance, so the transmitted fraction relative to incident is
    `(z1 / z2) * t^2`, not `t^2`. -/
@[expose] def transmittedEnergy (z1 z2 : Rat) : Rat :=
  (z1 / z2) * transmit z1 z2 ^ 2

/-- Closed form of the transmitted energy fraction. -/
theorem transmittedEnergy_eq (z1 z2 : Rat)
    (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) :
    transmittedEnergy z1 z2 = 4 * z1 * z2 / (z2 + z1) ^ 2 := by
  unfold transmittedEnergy transmit; grind

/-- Headline energy theorem: reflected plus transmitted energy is
    exactly the incident energy. No loss, no gain, at a passive
    sharp interface. -/
theorem energy_conservation (z1 z2 : Rat)
    (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) :
    reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 := by
  unfold reflectedEnergy transmittedEnergy reflect transmit; grind

/-- Both energy fractions lie in [0, 1] for positive impedances,
    and the transmitted fraction is strictly positive: some energy
    always gets through a finite-impedance interface. -/
theorem reflectedEnergy_nonneg (z1 z2 : Rat) :
    0 ≤ reflectedEnergy z1 z2 := by
  unfold reflectedEnergy
  by_cases h : 0 ≤ reflect z1 z2
  · have : reflect z1 z2 ^ 2 = reflect z1 z2 * reflect z1 z2 := by grind
    rw [this]; exact Rat.mul_nonneg h h
  · have h' : reflect z1 z2 ≤ 0 := by grind
    have : reflect z1 z2 ^ 2 = (-reflect z1 z2) * (-reflect z1 z2) := by grind
    rw [this]; exact Rat.mul_nonneg (by grind) (by grind)

theorem transmittedEnergy_pos (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    0 < transmittedEnergy z1 z2 := by
  rw [transmittedEnergy_eq z1 z2 (by grind) (by grind)]
  rw [Rat.lt_div_iff (by
    have hsq : (z2 + z1) ^ 2 = (z2 + z1) * (z2 + z1) := by grind
    rw [hsq]; exact Rat.mul_pos (by grind) (by grind))]
  have : (0:Rat) < 4 * z1 * z2 := by
    exact Rat.mul_pos (Rat.mul_pos (by grind) h1) h2
  grind

theorem reflectedEnergy_lt_one (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    reflectedEnergy z1 z2 < 1 := by
  have hsum := energy_conservation z1 z2 (by grind) (by grind)
  have hpos := transmittedEnergy_pos z1 z2 h1 h2
  grind

/-- Energy split is direction-symmetric: swapping regions keeps
    both energy fractions, only the reflected phase flips. -/
theorem reflectedEnergy_swap (z1 z2 : Rat) (hsum : z2 + z1 ≠ 0) :
    reflectedEnergy z2 z1 = reflectedEnergy z1 z2 := by
  unfold reflectedEnergy
  rw [reflect_swap z1 z2 hsum]; grind

theorem transmittedEnergy_swap (z1 z2 : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) :
    transmittedEnergy z2 z1 = transmittedEnergy z1 z2 := by
  rw [transmittedEnergy_eq z2 z1 h1 (by grind),
    transmittedEnergy_eq z1 z2 h2 hsum]
  grind

/-- Obstruction: a single interface cannot reflect everything.
    Reflected energy 1 would need an infinite or zero impedance on
    one side; for finite positive impedances it is excluded. -/
theorem no_total_reflection (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    reflectedEnergy z1 z2 ≠ 1 := by
  have h := reflectedEnergy_lt_one z1 z2 h1 h2
  grind

/-- Obstruction dual: zero reflection forces equal impedances.
    There is no impedance step that is invisible to the bounce. -/
theorem no_invisible_step (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2)
    (h : reflectedEnergy z1 z2 = 0) : z1 = z2 := by
  unfold reflectedEnergy at h
  have hr : reflect z1 z2 = 0 := by
    by_cases hc : reflect z1 z2 = 0
    · exact hc
    · have hsq : reflect z1 z2 ^ 2 = reflect z1 z2 * reflect z1 z2 := by grind
      have hpos : (0 : Rat) < reflect z1 z2 * reflect z1 z2 := by
        by_cases hs : 0 < reflect z1 z2
        · exact Rat.mul_pos hs hs
        · have hs' : reflect z1 z2 < 0 := by grind
          have he : reflect z1 z2 * reflect z1 z2
              = (-reflect z1 z2) * (-reflect z1 z2) := by grind
          rw [he]; exact Rat.mul_pos (by grind) (by grind)
      grind
  exact (reflect_eq_zero_iff z1 z2 h1 h2).mp hr

/-! ## Rational order helpers (core Lean has only strict div lemmas) -/

theorem div_nonneg_of_nonneg (a b : Rat) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

theorem div_le_zero_of_nonpos (a b : Rat) (ha : a ≤ 0) (hb : 0 < b) :
    a / b ≤ 0 := by
  by_cases h : a / b ≤ 0
  · exact h
  · exfalso
    have hlt : 0 < a / b := by grind
    rw [Rat.lt_div_iff hb] at hlt
    grind

/-- Dividing a nonnegative numerator by a larger positive
    denominator gives a smaller result. -/
theorem div_le_div_of_den_le (n a b : Rat)
    (hn : 0 ≤ n) (ha : 0 < a) (hab : a ≤ b) :
    n / b ≤ n / a := by
  by_cases h : n / b ≤ n / a
  · exact h
  · exfalso
    have hlt : n / a < n / b := by grind
    rw [Rat.div_lt_iff ha] at hlt
    have he : n / b * a = n * a / b := by grind
    rw [he, Rat.lt_div_iff (by grind : (0 : Rat) < b)] at hlt
    have hmul : n * a ≤ n * b := Rat.mul_le_mul_of_nonneg_left hab hn
    grind

theorem div_lt_div_of_cross (a b c d : Rat)
    (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  rw [Rat.div_lt_iff hb]
  have he : c / d * b = c * b / d := by grind
  rw [he, Rat.lt_div_iff hd]
  grind

end

end LeanPool.BounceInterface
