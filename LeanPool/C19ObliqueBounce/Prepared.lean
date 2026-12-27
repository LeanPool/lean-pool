/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.C19
public import LeanPool.BounceInterface.Interface
public import LeanPool.C19ObliqueBounce.Impedance

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Prepared step: reflection sign at oblique transverse mode

This module joins the three pieces: Joe Bolle's prepared
compensated step from `BounceInterface` (common `S0`, stiffness
stepping by density ratio), the exact oblique impedance from
`Impedance`, and the declared interface matching from
`BounceInterface.Interface` (`reflect z1 z2 = (z2 - z1)/(z2+z1)`
forced by pressure and flow continuity).

The sign criterion assumes positive rational impedances `z1`, `z2` realizing
the model squares `zSq`. Axially the bracket is positive at positive scaled
energy. For the oblique witness it is negative, and the squares `1` and
`64 / 81` are realized by `1` and `8 / 9`, giving reflection `-1 / 17`.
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
  rw [← hsq1, ← hsq2, sq_lt_sq₀ hz1.le hz2.le, sq_lt_sq₀ hz2.le hz1.le,
    sq_eq_sq₀ hz1.le hz2.le]
  exact ⟨reflect_pos_iff z1 z2 hz1 hz2, reflect_eq_zero_iff z1 z2 hz1 hz2,
    reflect_neg_iff z1 z2 hz1 hz2⟩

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

/-- Explicit prepared witness. Densities `1` and `10 / 9`,
common `S0 = 2` with compensating populations `1` and `8 / 9`,
transverse mode `cy = cz = 0`, scaled energy `E = 6`. Both
sides propagate, and reflection is exactly `-1 / 17` although
`rho2 > rho1`. Squared impedances `1` and `64 / 81` are
realized by positive rational impedances `1` and `8 / 9`. -/
@[expose] def witnessStep : PreparedStep where
  rho1 := 1
  rho2 := 10 / 9
  p1 := 1
  p2 := 8 / 9
  s0 := 2
  h1 := by grind
  h2 := by grind
  hp1 := by grind
  hp2 := by grind
  hr1 := by grind
  hr2 := by grind

theorem witness_prepared_flip :
    reflect 1 (8 / 9) = -1 / 17
    ∧ reflect 1 (8 / 9) < 0
    ∧ (1 : Rat) ^ 2 = zSq 6 witnessStep.rho1 0 0
    ∧ (8 / 9 : Rat) ^ 2 = zSq 6 witnessStep.rho2 0 0
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 := by
  unfold witnessStep zSq transverseA transverseB
  refine ⟨oblique_witness_reflection, ?_, ?_, ?_, ?_, ?_⟩ <;>
    grind [oblique_witness_reflection]

/-- Reflected energy is strictly between zero and one at a
sign-flip point with positive impedances: the flip is a phase
flip, not amplification. -/
theorem flip_energy_mem (z1 z2 : Rat)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hflip : reflect z1 z2 < 0) :
    0 < reflectedEnergy z1 z2 ∧ reflectedEnergy z1 z2 < 1 := by
  exact ⟨sq_pos_of_ne_zero (ne_of_lt hflip), reflectedEnergy_lt_one z1 z2 hz1 hz2⟩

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
