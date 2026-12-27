/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.Interface
public import LeanPool.C19ObliqueBounce.Dispersion

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Oblique impedance and the exact reflection-sign criterion

The model prescribes the squared impedance `z^2 = rho^2 * (1 - cx^2)`,
with a common positive normalization for both sides. The algebra below
uses this formula and the prescribed polarized dispersion law.

Substituting the forced cosine `cx = (A - E / rho) / B` gives
the exact rational form

`zSq = ((B - A) * rho + E) * ((A + B) * rho - E) / B^2`.

The headline is the difference factorization. For two densities
at the same transverse mode and scaled energy,

`zSq2 - zSq1 = (rho2 - rho1)
    * ((B^2 - A^2) * (rho1 + rho2) + 2 * A * E) / B^2`.

Axially `A = B = 3`, so the bracket is `6 * E`, positive when `E > 0`.
For an oblique mode the bracket can be negative, reversing squared-impedance
order. The `BounceInterface` matching law gives the same reflection sign when
positive rational impedances realize both squares. An explicit witness is proved
below.
-/

namespace LeanPool.C19ObliqueBounce

public section

open LeanPool.BounceInterface

/-- Squared oblique impedance, up to the common positive factor
shared by both sides. Exact rational form. -/
@[expose] def zSq (E rho cy cz : Rat) : Rat :=
  ((transverseB cy cz - transverseA cy cz) * rho + E)
    * ((transverseA cy cz + transverseB cy cz) * rho - E)
    / (transverseB cy cz ^ 2)

theorem zSq_eq_rho_sq (E rho cy cz : Rat)
    (hrho : rho ≠ 0) (hB : transverseB cy cz ≠ 0) :
    zSq E rho cy cz
      = rho ^ 2 * (1 - cxOf E rho cy cz ^ 2) := by
  unfold zSq cxOf; grind

/-- Expanded form: `zSq = ((B^2 - A^2) * rho^2 + 2 * A * E * rho
- E^2) / B^2`. -/
theorem zSq_expand (E rho cy cz : Rat) :
    zSq E rho cy cz
      = ((transverseB cy cz ^ 2 - transverseA cy cz ^ 2)
            * rho ^ 2
          + 2 * transverseA cy cz * E * rho - E ^ 2)
        / (transverseB cy cz ^ 2) := by
  unfold zSq; grind

/-- Headline factorization of the impedance difference. -/
theorem zSq_diff (E rho1 rho2 cy cz : Rat) :
    zSq E rho2 cy cz - zSq E rho1 cy cz
      = (rho2 - rho1)
          * ((transverseB cy cz ^ 2 - transverseA cy cz ^ 2)
                * (rho1 + rho2)
              + 2 * transverseA cy cz * E)
          / (transverseB cy cz ^ 2) := by
  unfold zSq; grind

/-- Sign bracket: the factor that decides whether impedance
order follows or opposes density order. -/
@[expose] def signBracket (E rho1 rho2 cy cz : Rat) : Rat :=
  (transverseB cy cz ^ 2 - transverseA cy cz ^ 2) * (rho1 + rho2)
    + 2 * transverseA cy cz * E

theorem zSq_diff_bracket (E rho1 rho2 cy cz : Rat) :
    zSq E rho2 cy cz - zSq E rho1 cy cz
      = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
          / (transverseB cy cz ^ 2) := by
  rw [zSq_diff]
  unfold signBracket; grind

/-- Exact sign criterion. With `rho2 > rho1` and `B ≠ 0`, the
denser side has larger squared impedance exactly when the sign
bracket is positive, equal exactly when it vanishes, smaller
exactly when it is negative. -/
theorem zSq_order_iff (E rho1 rho2 cy cz : Rat)
    (hrho : rho1 < rho2) (hB : transverseB cy cz ≠ 0) :
    (zSq E rho1 cy cz < zSq E rho2 cy cz
        ↔ 0 < signBracket E rho1 rho2 cy cz)
    ∧ (zSq E rho1 cy cz = zSq E rho2 cy cz
        ↔ signBracket E rho1 rho2 cy cz = 0)
    ∧ (zSq E rho2 cy cz < zSq E rho1 cy cz
        ↔ signBracket E rho1 rho2 cy cz < 0) := by
  have hdiff := zSq_diff_bracket E rho1 rho2 cy cz
  have hgap := sub_pos.mpr hrho
  have hsquare := sq_pos_of_ne_zero hB
  constructor
  · rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hsquare, mul_pos_iff_of_pos_left hgap]
  constructor
  · calc
      _ ↔ zSq E rho2 cy cz - zSq E rho1 cy cz = 0 := eq_comm.trans sub_eq_zero.symm
      _ ↔ _ := by
        rw [hdiff, div_eq_zero_iff, mul_eq_zero]
        simp [ne_of_gt hgap, ne_of_gt hsquare]
  · rw [← sub_neg, hdiff, div_lt_iff₀ hsquare, zero_mul]
    simpa only [mul_zero] using
      (mul_lt_mul_iff_right₀ (b := signBracket E rho1 rho2 cy cz) (c := 0) hgap)

/-! ## Axial regime: sign cannot flip -/

theorem zSq_axial (E rho : Rat) :
    zSq E rho 1 1 = E * (6 * rho - E) / 9 := by
  unfold zSq transverseA transverseB; grind

theorem signBracket_axial (E rho1 rho2 : Rat) :
    signBracket E rho1 rho2 1 1 = 6 * E := by
  unfold signBracket transverseA transverseB; grind

/-- With positive scaled energy the axial squared-impedance formula orders the
squares by density. Reflection also requires positive realizing impedances. -/
theorem zSq_axial_order (E rho1 rho2 : Rat)
    (hrho : rho1 < rho2) (hE : 0 < E) :
    zSq E rho1 1 1 < zSq E rho2 1 1 := by
  have h := (zSq_order_iff E rho1 rho2 1 1 hrho (by
    unfold transverseB; grind)).1
  apply h.mpr
  rw [signBracket_axial]; grind

/-- Axial impedance ratio correction, exact: at fixed `E`,
`zSq` is affine in `rho`, so the squared impedance ratio is
`(6 * rho2 - E) / (6 * rho1 - E)`, approaching the density
ratio as `E` approaches zero and deviating at finite `E`. This
is the exact finite-lattice correction behind the board value,
with no limit taken. -/
theorem zSq_axial_ratio (E rho1 rho2 : Rat)
    (hE : E ≠ 0) :
    zSq E rho2 1 1 / zSq E rho1 1 1
      = (6 * rho2 - E) / (6 * rho1 - E) := by
  rw [zSq_axial, zSq_axial]
  by_cases h : 6 * rho1 - E = 0
  · simp [h]
  · grind

/-! ## Oblique regime: sign flips, explicit witness -/

theorem zSq_zero_transverse (E rho : Rat) :
    zSq E rho 0 0 = (E - 5 * rho) * (7 * rho - E) := by
  unfold zSq transverseA transverseB; grind

theorem signBracket_zero_transverse (E rho1 rho2 : Rat) :
    signBracket E rho1 rho2 0 0
      = 12 * E - 35 * (rho1 + rho2) := by
  unfold signBracket transverseA transverseB; grind

/-- At `cy = cz = 0`, squared-impedance order reverses density order exactly
when `12 * E < 35 * (rho1 + rho2)`. The witness below realizes both squares
with positive rational impedances. -/
theorem sign_flip_zero_transverse_iff (E rho1 rho2 : Rat)
    (hrho : rho1 < rho2) :
    zSq E rho2 0 0 < zSq E rho1 0 0
      ↔ 12 * E < 35 * (rho1 + rho2) := by
  have hB : transverseB 0 0 ≠ 0 := by rw [transverse_zero.2]; exact one_ne_zero
  rw [(zSq_order_iff E rho1 rho2 0 0 hrho hB).2.2, signBracket_zero_transverse, sub_neg]

/-- Reflection coefficient for the two positive rational witness impedances. -/
theorem oblique_witness_reflection : reflect 1 (8 / 9) = -1 / 17 := by
  unfold reflect BounceInterface.bounce
  grind

/-- Explicit sign-flip witness, exact rationals.
Transverse mode `cy = cz = 0`, scaled energy `E = 6`,
densities `rho1 = 1 < rho2 = 10 / 9`. Both sides propagate:
side 1 band `[5, 7]`, side 2 band `[50 / 9, 70 / 9]`, and `6`
is in both. Forced cosines `cx1 = 0`, `cx2 = 3 / 5`. Squared
impedances `1` and `64 / 81`, realized by the positive rational
impedances `1` and `8 / 9`; reflection is exactly `-1 / 17`.
The denser side has smaller impedance, so reflection sign
opposes the density step. -/
theorem sign_flip_witness :
    cxOf 6 1 0 0 = 0
    ∧ cxOf 6 (10 / 9) 0 0 = 3 / 5
    ∧ zSq 6 1 0 0 = 1
    ∧ zSq 6 (10 / 9) 0 0 = 64 / 81
    ∧ zSq 6 (10 / 9) 0 0 < zSq 6 1 0 0
    ∧ (1 : Rat) < 10 / 9
    ∧ (0 < (1 : Rat) ∧ 0 < (8 / 9 : Rat)
        ∧ (1 : Rat) ^ 2 = 1 ∧ (8 / 9 : Rat) ^ 2 = 64 / 81
        ∧ reflect 1 (8 / 9) = -1 / 17) := by
  unfold cxOf zSq transverseA transverseB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, oblique_witness_reflection⟩⟩ <;> grind

/-- Same densities and energy, axial mode: order follows
density. The flip is a transverse-mode effect, not a density
effect. -/
theorem axial_same_point_no_flip :
    zSq 6 1 1 1 < zSq 6 (10 / 9) 1 1 := by
  apply zSq_axial_order
  · grind
  · grind

/-! ## Impedance positivity is band membership -/

/-- With positive density and transverse factor, the squared impedance is
nonnegative exactly on the closed band. -/
theorem zSq_nonneg_iff_band (E rho cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz) :
    0 ≤ zSq E rho cy cz
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) := by
  rw [← band_iff E rho cy cz hrho hB, zSq_eq_rho_sq E rho cy cz hrho.ne' hB.ne',
    mul_nonneg_iff_of_pos_left (pow_pos hrho 2), sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]

theorem zSq_pos_of_interior (E rho cy cz : Rat)
    (hB : 0 < transverseB cy cz)
    (hlo : rho * (transverseA cy cz - transverseB cy cz) < E)
    (hhi : E < rho * (transverseA cy cz + transverseB cy cz)) :
    0 < zSq E rho cy cz := by
  unfold zSq
  exact div_pos (mul_pos (by grind) (by grind)) (pow_pos hB 2)

/-- Main 3: impedance profile. Exact squared impedance,
difference factorization, sign criterion, axial no-flip. -/
theorem impedance_profile_exact (E rho1 rho2 cy cz : Rat)
    (hrho : rho1 < rho2) (hB : transverseB cy cz ≠ 0) :
    zSq E rho2 cy cz - zSq E rho1 cy cz
        = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
            / (transverseB cy cz ^ 2)
    ∧ (zSq E rho2 cy cz < zSq E rho1 cy cz
        ↔ signBracket E rho1 rho2 cy cz < 0)
    ∧ signBracket E rho1 rho2 1 1 = 6 * E :=
  ⟨zSq_diff_bracket E rho1 rho2 cy cz,
    (zSq_order_iff E rho1 rho2 cy cz hrho hB).2.2,
    signBracket_axial E rho1 rho2⟩

end

end LeanPool.C19ObliqueBounce
