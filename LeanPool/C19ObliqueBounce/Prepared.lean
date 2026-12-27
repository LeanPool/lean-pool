/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Impedance

/-!
# Prepared step: reflection sign at oblique transverse mode

This module joins the three pieces: Joe Bolle's prepared
compensated step from `BounceInterface` (common `S0`, stiffness
stepping by density ratio), the exact oblique impedance from
`Impedance`, and the declared interface matching from
`BounceInterface.Interface` (`reflect z1 z2 = (z2 - z1)/(z2+z1)`
forced by pressure and flow continuity).

Impedances `z1 z2` are carried as positive rationals whose
squares equal the exact `zSq` values. That is the honest
rational form: no square root is asserted to exist in `Rat`,
and every sign conclusion is proved from the squares. Where a
real impedance exists, these are its sign statements.

Headline: on a prepared step with `rho1 < rho2`, reflection
sign at fixed transverse mode and scaled energy is exactly the
sign of `signBracket`. Axially that is always positive inside
the band. At `cy = cz = 0` it flips in an explicit regime, with
an explicit prepared witness. Existence and stability of the
preparation in full C19 remain open, as in `BounceInterface`;
nothing here upgrades that. Candidate only.
-/

namespace LeanPool.C19ObliqueBounce

public section

open LeanPool.BounceInterface

/-- Reflection sign from squared impedances. -/
theorem reflect_sign_of_sq (z1 z2 E rho1 rho2 cy cz : Rat)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hsq1 : z1 ^ 2 = zSq E rho1 cy cz)
    (hsq2 : z2 ^ 2 = zSq E rho2 cy cz) :
    (0 < reflect z1 z2 ↔ zSq E rho1 cy cz < zSq E rho2 cy cz)
    ∧ (reflect z1 z2 = 0 ↔ zSq E rho1 cy cz = zSq E rho2 cy cz)
    ∧ (reflect z1 z2 < 0 ↔ zSq E rho2 cy cz < zSq E rho1 cy cz) := by
  have hpos := reflect_pos_iff z1 z2 hz1 hz2
  have hneg := reflect_neg_iff z1 z2 hz1 hz2
  have hzero := reflect_eq_zero_iff z1 z2 hz1 hz2
  have hlt : z1 < z2 ↔ zSq E rho1 cy cz < zSq E rho2 cy cz := by
    rw [← hsq1, ← hsq2]
    exact (sq_lt_iff_ob (by grind) (by grind)).symm
  have hgt : z2 < z1 ↔ zSq E rho2 cy cz < zSq E rho1 cy cz := by
    rw [← hsq1, ← hsq2]
    exact (sq_lt_iff_ob (by grind) (by grind)).symm
  have heq : z1 = z2 ↔ zSq E rho1 cy cz = zSq E rho2 cy cz := by
    constructor
    · intro h; rw [← hsq1, ← hsq2, h]
    · intro h
      rw [← hsq1, ← hsq2] at h
      by_cases hh : z1 < z2
      · have := (sq_lt_iff_ob (by grind : (0 : Rat) ≤ z1)
          (by grind)).mpr hh
        grind
      · by_cases hh2 : z2 < z1
        · have := (sq_lt_iff_ob (by grind : (0 : Rat) ≤ z2)
            (by grind)).mpr hh2
          grind
        · grind
  refine ⟨?_, ?_, ?_⟩
  · rw [hpos, hlt]
  · rw [hzero, heq]
  · rw [hneg, hgt]

/-- Main sign theorem on a prepared step. -/
theorem prepared_reflect_sign (P : PreparedStep)
    (E cy cz z1 z2 : Rat)
    (hrho : P.rho1 < P.rho2)
    (hB : transverseB cy cz ≠ 0)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hsq1 : z1 ^ 2 = zSq E P.rho1 cy cz)
    (hsq2 : z2 ^ 2 = zSq E P.rho2 cy cz) :
    (0 < reflect z1 z2
        ↔ 0 < signBracket E P.rho1 P.rho2 cy cz)
    ∧ (reflect z1 z2 = 0
        ↔ signBracket E P.rho1 P.rho2 cy cz = 0)
    ∧ (reflect z1 z2 < 0
        ↔ signBracket E P.rho1 P.rho2 cy cz < 0)
    ∧ P.rho1 + P.p1 = P.rho2 + P.p2
    ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 := by
  have hsign := reflect_sign_of_sq z1 z2 E P.rho1 P.rho2 cy cz
    hz1 hz2 hsq1 hsq2
  have horder := zSq_order_iff E P.rho1 P.rho2 cy cz hrho hB
  have hprep := P.common_s_stepped_k
  refine ⟨?_, ?_, ?_, hprep.1, hprep.2⟩
  · rw [hsign.1, horder.1]
  · rw [hsign.2.1, horder.2.1]
  · rw [hsign.2.2, horder.2.2]

/-- Axial prepared step: reflection sign is positive whenever
the scaled energy is positive, matching the board. -/
theorem prepared_axial_reflect_pos (P : PreparedStep)
    (E z1 z2 : Rat)
    (hrho : P.rho1 < P.rho2) (hE : 0 < E)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hsq1 : z1 ^ 2 = zSq E P.rho1 1 1)
    (hsq2 : z2 ^ 2 = zSq E P.rho2 1 1) :
    0 < reflect z1 z2 := by
  have h := prepared_reflect_sign P E 1 1 z1 z2 hrho (by
    unfold transverseB; grind) hz1 hz2 hsq1 hsq2
  apply h.1.mpr
  rw [signBracket_axial]; grind

/-- Oblique prepared step at `cy = cz = 0`: reflection sign
flips exactly in the regime `12 * E < 35 * (rho1 + rho2)`. -/
theorem prepared_zero_transverse_flip_iff (P : PreparedStep)
    (E z1 z2 : Rat)
    (hrho : P.rho1 < P.rho2)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hsq1 : z1 ^ 2 = zSq E P.rho1 0 0)
    (hsq2 : z2 ^ 2 = zSq E P.rho2 0 0) :
    reflect z1 z2 < 0 ↔ 12 * E < 35 * (P.rho1 + P.rho2) := by
  have h := prepared_reflect_sign P E 0 0 z1 z2 hrho (by
    unfold transverseB; grind) hz1 hz2 hsq1 hsq2
  rw [h.2.2.1, signBracket_zero_transverse]
  constructor <;> intro hh <;> grind

/-- Explicit prepared witness. Densities `1` and `11 / 10`,
common `S0 = 2` with compensating populations `1` and `9 / 10`,
transverse mode `cy = cz = 0`, scaled energy `E = 6`. Both
sides propagate, and reflection sign is negative although
`rho2 > rho1`. Impedances are carried by their squares
`1` and `85 / 100`; the sign conclusion needs only the squares
and positivity, stated as hypotheses on `z1 z2`. -/
@[expose] def witnessStep : PreparedStep where
  rho1 := 1
  rho2 := 11 / 10
  p1 := 1
  p2 := 9 / 10
  s0 := 2
  h1 := by grind
  h2 := by grind
  hp1 := by grind
  hp2 := by grind
  hr1 := by grind
  hr2 := by grind

theorem witness_prepared_flip (z1 z2 : Rat)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hsq1 : z1 ^ 2 = 1) (hsq2 : z2 ^ 2 = 85 / 100) :
    reflect z1 z2 < 0
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 := by
  have h := prepared_zero_transverse_flip_iff witnessStep 6 z1 z2
    (by unfold witnessStep; grind) hz1 hz2
    (by rw [hsq1]; unfold witnessStep
        exact sign_flip_witness.2.2.1.symm)
    (by rw [hsq2]; unfold witnessStep
        exact sign_flip_witness.2.2.2.1.symm)
  refine ⟨?_, ?_, ?_⟩
  · apply h.mpr
    unfold witnessStep; grind
  · unfold witnessStep; grind
  · unfold witnessStep; grind

/-- Matching pair exists and is unique at the oblique
impedances, importing the `BounceInterface` matching law. The
reflection coefficient is forced by matching, not chosen. -/
theorem oblique_matching_unique (z1 z2 r t : Rat)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0)
    (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2 :=
  matching_unique z1 z2 hz1 hz2 hsum r t hm

/-- Reflected energy is strictly between zero and one at a
sign-flip point with positive impedances: the flip is a phase
flip, not amplification. -/
theorem flip_energy_mem (z1 z2 : Rat)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hflip : reflect z1 z2 < 0) :
    0 < reflectedEnergy z1 z2 ∧ reflectedEnergy z1 z2 < 1 := by
  constructor
  · unfold reflectedEnergy
    have h := sq_nonneg_ob (reflect z1 z2)
    by_cases hh : reflect z1 z2 ^ 2 = 0
    · exfalso
      have h0 : reflect z1 z2 = 0 := by
        by_cases hsign : 0 ≤ reflect z1 z2
        · grind
        · have hpos : 0 < -reflect z1 z2 := by grind
          have hmul := mul_pos_ob hpos hpos
          grind
      grind
    · grind
  · exact reflectedEnergy_lt_one z1 z2 hz1 hz2

/-- Main 4: prepared-step profile. Sign criterion, axial board
sign, oblique flip regime, compensation and stiffness ratio. -/
theorem prepared_profile_exact (P : PreparedStep)
    (E cy cz z1 z2 : Rat)
    (hrho : P.rho1 < P.rho2)
    (hB : transverseB cy cz ≠ 0)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hsq1 : z1 ^ 2 = zSq E P.rho1 cy cz)
    (hsq2 : z2 ^ 2 = zSq E P.rho2 cy cz) :
    (reflect z1 z2 < 0
        ↔ signBracket E P.rho1 P.rho2 cy cz < 0)
    ∧ signBracket E P.rho1 P.rho2 1 1 = 6 * E
    ∧ P.rho1 + P.p1 = P.rho2 + P.p2
    ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 := by
  have h := prepared_reflect_sign P E cy cz z1 z2 hrho hB
    hz1 hz2 hsq1 hsq2
  exact ⟨h.2.2.1, signBracket_axial E P.rho1 P.rho2,
    h.2.2.2.1, h.2.2.2.2⟩

end

end LeanPool.C19ObliqueBounce
