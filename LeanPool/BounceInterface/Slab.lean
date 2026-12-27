/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Interface
import Mathlib.Algebra.Order.Field.Rat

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
theorem slab_zero_thickness_of_outer_ne_zero (z1 z2 z3 r a b t : Rat)
    (h1 : z1 ≠ 0) (h3 : z3 ≠ 0) (hsum : z3 + z1 ≠ 0)
    (hm : SlabMatching z1 z2 z3 r a b t) :
    r = reflect z1 z3 ∧ t = transmit z1 z3 := by
  obtain ⟨hlp, hlf, hrp, hrf⟩ := hm
  have hm13 : Matching z1 z3 r t := by
    constructor
    · grind
    · rw [hlf, hrf]
  exact eq_reflect_of_matching z1 z3 r t h1 h3 hsum hm13

theorem slab_zero_thickness (z1 z2 z3 r a b t : Rat)
    (h1 : z1 ≠ 0) (_h2 : z2 ≠ 0) (h3 : z3 ≠ 0) (hsum : z3 + z1 ≠ 0)
    (hm : SlabMatching z1 z2 z3 r a b t) : r = reflect z1 z3 ∧ t = transmit z1 z3 :=
  slab_zero_thickness_of_outer_ne_zero z1 z2 z3 r a b t h1 h3 hsum hm

/-- Corollary: inserting a matched-or-not middle layer of zero
    thickness cannot create a bounce where outer impedances match. -/
theorem slab_no_bounce_of_outer_match (z z2 r a b t : Rat)
    (hz : z ≠ 0) (hm : SlabMatching z z2 z r a b t) : r = 0 ∧ t = 1 := by
  have h := slab_zero_thickness_of_outer_ne_zero z z2 z r a b t hz hz (by grind) hm
  rw [reflect_self z, transmit_self z hz] at h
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

private theorem series_denominator_pos {e1 e2 : Rat} (he1 : e1 < 1)
    (he2 : 0 ≤ e2) (he2' : e2 < 1) : 0 < 1 - e1 * e2 := by
  have bound : e1 * e2 ≤ e2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he1.le he2
  exact sub_pos.mpr (bound.trans_lt he2')

/-- In the declared incoherent model the second interface adds a nonnegative
contribution to the first reflection when both fractions are below one. -/
theorem seriesReflectedEnergy_ge_left (e1 e2 : Rat)
    (h1 : e1 < 1) (h2 : 0 ≤ e2) (h2' : e2 < 1) :
    e1 ≤ seriesReflectedEnergy e1 e2 := by
  unfold seriesReflectedEnergy
  have hn : 0 ≤ (1 - e1) ^ 2 * e2 := mul_nonneg (sq_nonneg _) h2
  exact le_add_of_nonneg_right (div_nonneg hn (series_denominator_pos h1 h2 h2').le)

/-- In the declared incoherent model the two-interface reflection stays below one. -/
theorem seriesReflectedEnergy_lt_one (e1 e2 : Rat)
    (h1 : e1 < 1) (h2 : 0 ≤ e2) (h2' : e2 < 1) :
    seriesReflectedEnergy e1 e2 < 1 := by
  have denominator := series_denominator_pos h1 h2 h2'
  have sum_eq := series_energy_conservation e1 e2 denominator.ne'
  have transmitted : 0 < seriesTransmittedEnergy e1 e2 := by
    unfold seriesTransmittedEnergy
    exact div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2')) denominator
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
  have hn2 := reflectedEnergy_nonneg z2 z3
  exact ⟨series_energy_conservation _ _ (series_denominator_pos he1 hn2 he2).ne',
    seriesReflectedEnergy_lt_one _ _ he1 hn2 he2⟩

end

end LeanPool.BounceInterface
