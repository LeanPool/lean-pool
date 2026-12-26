/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Interface

/-!
# Two interfaces and a slab

Two composition laws, kept separate because they answer different
questions.

1. Coherent, zero-thickness: if a middle region is collapsed to a
   single plane, matching at both faces forces exactly the single
   interface law between the outer regions. A zero-thickness slab
   cannot change the bounce. This is an obstruction theorem: any
   real slab effect must come from finite thickness / phase, which
   is where lattice dynamics has to enter.

2. Incoherent energy: if phases are ignored and only energy
   fractions compose (multiple internal reflections summed as
   energies), the total reflected energy of two interfaces in
   series has a closed rational form, stays below 1, and reduces
   to each single interface when the other is matched.
-/

namespace LeanPool.BounceInterface

public section

/-- Matching at both faces of a collapsed slab. `a` is the forward
    pressure amplitude inside the slab, `b` the backward one.
    Outer regions have impedances `z1`, `z3`; slab impedance `z2`. -/
structure SlabMatching (z1 z2 z3 r a b t : Rat) : Prop where
  leftPressure : 1 + r = a + b
  leftFlow : (1 - r) / z1 = (a - b) / z2
  rightPressure : a + b = t
  rightFlow : (a - b) / z2 = t / z3

/-- Headline obstruction: a zero-thickness slab is invisible.
    The outer reflection and transmission are exactly the single
    interface coefficients between `z1` and `z3`, whatever `z2` is. -/
theorem slab_zero_thickness (z1 z2 z3 r a b t : Rat)
    (h1 : z1 ≠ 0) (_h2 : z2 ≠ 0) (h3 : z3 ≠ 0) (hsum : z3 + z1 ≠ 0)
    (hm : SlabMatching z1 z2 z3 r a b t) :
    r = reflect z1 z3 ∧ t = transmit z1 z3 := by
  obtain ⟨hlp, hlf, hrp, hrf⟩ := hm
  have hm13 : Matching z1 z3 r t := by
    constructor
    · grind
    · rw [hlf, hrf]
  exact eq_reflect_of_matching z1 z3 r t h1 h3 hsum hm13

/-- Corollary: inserting a matched-or-not middle layer of zero
    thickness cannot create a bounce where outer impedances match. -/
theorem slab_no_bounce_of_outer_match (z z2 r a b t : Rat)
    (hz : z ≠ 0) (h2 : z2 ≠ 0)
    (hm : SlabMatching z z2 z r a b t) : r = 0 ∧ t = 1 := by
  have h := slab_zero_thickness z z2 z r a b t hz h2 hz (by grind) hm
  rw [reflect_self z hz, transmit_self z hz] at h
  exact h

/-! ## Incoherent two-interface energy composition -/

/-- Total reflected energy fraction for two interfaces in series,
    phases ignored: direct reflection plus the geometric series of
    internal round trips, summed in closed form.
    `e1`, `e2` are the single-interface reflected energy fractions. -/
@[expose] def seriesReflectedEnergy (e1 e2 : Rat) : Rat :=
  e1 + (1 - e1) ^ 2 * e2 / (1 - e1 * e2)

/-- Total transmitted energy fraction, same incoherent model. -/
@[expose] def seriesTransmittedEnergy (e1 e2 : Rat) : Rat :=
  (1 - e1) * (1 - e2) / (1 - e1 * e2)

/-- Energy is conserved by the incoherent composition too. -/
theorem series_energy_conservation (e1 e2 : Rat)
    (h : 1 - e1 * e2 ≠ 0) :
    seriesReflectedEnergy e1 e2 + seriesTransmittedEnergy e1 e2 = 1 := by
  unfold seriesReflectedEnergy seriesTransmittedEnergy; grind

/-- If the second interface is matched, series reflection is just
    the first interface. -/
theorem seriesReflectedEnergy_right_matched (e1 : Rat) :
    seriesReflectedEnergy e1 0 = e1 := by
  unfold seriesReflectedEnergy; grind

/-- If the first interface is matched, series reflection is just
    the second interface. -/
theorem seriesReflectedEnergy_left_matched (e2 : Rat) :
    seriesReflectedEnergy 0 e2 = e2 := by
  unfold seriesReflectedEnergy; grind

/-- Series reflection is at least each single reflection: adding a
    second mismatched interface never reduces total reflected
    energy in the incoherent model. -/
theorem seriesReflectedEnergy_ge_left (e1 e2 : Rat)
    (_h1 : 0 ≤ e1) (h1' : e1 < 1) (h2 : 0 ≤ e2) (h2' : e2 < 1) :
    e1 ≤ seriesReflectedEnergy e1 e2 := by
  unfold seriesReflectedEnergy
  have hden : (0 : Rat) < 1 - e1 * e2 := by
    have hprod : e1 * e2 < 1 := by
      by_cases hc : e2 = 0
      · rw [hc]; grind
      · have h2pos : 0 < e2 := by grind
        have := Rat.mul_lt_mul_of_pos_right h1' h2pos
        grind
    grind
  have hnum : (0 : Rat) ≤ (1 - e1) ^ 2 * e2 := by
    apply Rat.mul_nonneg _ h2
    by_cases hs : 0 ≤ 1 - e1
    · have he : (1 - e1) ^ 2 = (1 - e1) * (1 - e1) := by grind
      rw [he]; exact Rat.mul_nonneg hs hs
    · have he : (1 - e1) ^ 2 = (-(1 - e1)) * (-(1 - e1)) := by grind
      rw [he]; exact Rat.mul_nonneg (by grind) (by grind)
  have hfrac : (0 : Rat) ≤ (1 - e1) ^ 2 * e2 / (1 - e1 * e2) :=
    div_nonneg_of_nonneg _ _ hnum hden
  grind

/-- Series reflected energy stays strictly below 1 for two finite
    interfaces: no finite stack of passive interfaces in this model
    is a perfect mirror. -/
theorem seriesReflectedEnergy_lt_one (e1 e2 : Rat)
    (_h1 : 0 ≤ e1) (h1' : e1 < 1) (h2 : 0 ≤ e2) (h2' : e2 < 1) :
    seriesReflectedEnergy e1 e2 < 1 := by
  have hden : (1 : Rat) - e1 * e2 ≠ 0 := by
    have hprod : e1 * e2 < 1 := by
      by_cases hc : e2 = 0
      · rw [hc]; grind
      · have h2pos : 0 < e2 := by grind
        have := Rat.mul_lt_mul_of_pos_right h1' h2pos
        grind
    grind
  have hsum := series_energy_conservation e1 e2 hden
  have htrans : 0 < seriesTransmittedEnergy e1 e2 := by
    unfold seriesTransmittedEnergy
    rw [Rat.lt_div_iff (by
      have hprod : e1 * e2 < 1 := by
        by_cases hc : e2 = 0
        · rw [hc]; grind
        · have h2pos : 0 < e2 := by grind
          have := Rat.mul_lt_mul_of_pos_right h1' h2pos
          grind
      grind : (0 : Rat) < 1 - e1 * e2)]
    have : (0 : Rat) < (1 - e1) * (1 - e2) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  grind

/-- Applied form: two positive-impedance interfaces in series,
    incoherent model, conserve energy and never totally reflect. -/
theorem two_interface_energy (z1 z2 z3 : Rat)
    (h1 : 0 < z1) (h2 : 0 < z2) (h3 : 0 < z3) :
    seriesReflectedEnergy (reflectedEnergy z1 z2) (reflectedEnergy z2 z3)
      + seriesTransmittedEnergy (reflectedEnergy z1 z2)
          (reflectedEnergy z2 z3) = 1
    ∧ seriesReflectedEnergy (reflectedEnergy z1 z2)
        (reflectedEnergy z2 z3) < 1 := by
  have he1 := reflectedEnergy_lt_one z1 z2 h1 h2
  have he2 := reflectedEnergy_lt_one z2 z3 h2 h3
  have hn1 := reflectedEnergy_nonneg z1 z2
  have hn2 := reflectedEnergy_nonneg z2 z3
  have hden : (1 : Rat)
      - reflectedEnergy z1 z2 * reflectedEnergy z2 z3 ≠ 0 := by
    have hprod : reflectedEnergy z1 z2 * reflectedEnergy z2 z3 < 1 := by
      by_cases hc : reflectedEnergy z2 z3 = 0
      · rw [hc]; grind
      · have hpos : 0 < reflectedEnergy z2 z3 := by grind
        have := Rat.mul_lt_mul_of_pos_right he1 hpos
        grind
    grind
  exact ⟨series_energy_conservation _ _ hden,
    seriesReflectedEnergy_lt_one _ _ hn1 he1 hn2 he2⟩

end

end LeanPool.BounceInterface
