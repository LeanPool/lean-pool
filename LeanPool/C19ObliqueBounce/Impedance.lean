/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Dispersion

/-!
# Oblique impedance and the exact reflection-sign criterion

For a plane mode, normal energy flux is proportional to
`rho * B * sin (kx)`, where `B = 1 + cy + cz` is the transverse
factor in the affine symbol and `sin (kx)^2 = 1 - cx^2`. The
matching impedance in `BounceInterface` is therefore, up to a
common positive factor shared by both sides at fixed transverse
mode and frequency,

`z^2 = rho^2 * (1 - cx^2)`.

Substituting the forced cosine `cx = (A - E / rho) / B` gives
the exact rational form

`zSq = ((B - A) * rho + E) * ((A + B) * rho - E) / B^2`.

The headline is the difference factorization. For two densities
at the same transverse mode and scaled energy,

`zSq2 - zSq1 = (rho2 - rho1)
    * ((B^2 - A^2) * (rho1 + rho2) + 2 * A * E) / B^2`.

Axially `A = B = 3`, the bracket is `6 * E > 0` inside the band,
so impedance order always follows density order: the board sign
cannot flip. Obliquely `A` can exceed `B` enough that the
bracket goes negative, and then the denser side has the smaller
impedance: reflection sign flips against the density step. A
fully explicit rational witness is proved below. This is the
distinguishing prediction of the package. Candidate only; the
matching model is the declared `BounceInterface` matching, and
full C19 interface-bond dynamics remain open.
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
  have hB2 : 0 < transverseB cy cz ^ 2 := by
    have h := sq_nonneg_ob (transverseB cy cz)
    by_cases hh : transverseB cy cz ^ 2 = 0
    · exfalso
      have : transverseB cy cz = 0 := by
        by_cases hsign : 0 ≤ transverseB cy cz
        · by_cases hpos : 0 < transverseB cy cz
          · have := mul_pos_ob hpos hpos
            grind
          · grind
        · have hpos : 0 < -transverseB cy cz := by grind
          have := mul_pos_ob hpos hpos
          grind
      exact hB this
    · grind
  have hsign : (0 < (rho2 - rho1)
        * signBracket E rho1 rho2 cy cz
        / (transverseB cy cz ^ 2)
      ↔ 0 < signBracket E rho1 rho2 cy cz)
    ∧ ((rho2 - rho1) * signBracket E rho1 rho2 cy cz
        / (transverseB cy cz ^ 2) = 0
      ↔ signBracket E rho1 rho2 cy cz = 0)
    ∧ ((rho2 - rho1) * signBracket E rho1 rho2 cy cz
        / (transverseB cy cz ^ 2) < 0
      ↔ signBracket E rho1 rho2 cy cz < 0) := by
    constructor
    · constructor
      · intro h
        rw [Rat.lt_div_iff hB2] at h
        by_cases hb : 0 < signBracket E rho1 rho2 cy cz
        · exact hb
        · exfalso
          have hle : (rho2 - rho1)
              * signBracket E rho1 rho2 cy cz ≤ 0 := by
            have h1 := Rat.mul_le_mul_of_nonneg_left
              (by grind : signBracket E rho1 rho2 cy cz ≤ 0)
              (by grind : (0 : Rat) ≤ rho2 - rho1)
            grind
          grind
      · intro h
        rw [Rat.lt_div_iff hB2]
        have := mul_pos_ob (by grind : (0 : Rat) < rho2 - rho1) h
        grind
    · constructor
      · constructor
        · intro h
          by_cases hb : signBracket E rho1 rho2 cy cz = 0
          · exact hb
          · exfalso
            have hne : (rho2 - rho1)
                * signBracket E rho1 rho2 cy cz ≠ 0 := by
              intro hh
              have h1 : rho2 - rho1 = 0
                  ∨ signBracket E rho1 rho2 cy cz = 0 := by
                by_cases ha : rho2 - rho1 = 0
                · exact Or.inl ha
                · right
                  have e : signBracket E rho1 rho2 cy cz
                      = ((rho2 - rho1)
                          * signBracket E rho1 rho2 cy cz)
                        / (rho2 - rho1) := by grind
                  rw [hh] at e; grind
              rcases h1 with h1 | h1
              · grind
              · exact hb h1
            have h2 : (rho2 - rho1)
                * signBracket E rho1 rho2 cy cz
                / (transverseB cy cz ^ 2) ≠ 0 := by
              intro hh
              apply hne
              have e : (rho2 - rho1)
                  * signBracket E rho1 rho2 cy cz
                  = ((rho2 - rho1)
                      * signBracket E rho1 rho2 cy cz
                      / (transverseB cy cz ^ 2))
                    * (transverseB cy cz ^ 2) := by grind
              rw [hh] at e; grind
            exact h2 h
        · intro h
          rw [h]; grind
      · constructor
        · intro h
          rw [Rat.div_lt_iff hB2] at h
          by_cases hb : signBracket E rho1 rho2 cy cz < 0
          · exact hb
          · exfalso
            have hge : 0 ≤ (rho2 - rho1)
                * signBracket E rho1 rho2 cy cz :=
              mul_nonneg_ob (by grind) (by grind)
            grind
        · intro h
          rw [Rat.div_lt_iff hB2]
          have h1 : (rho2 - rho1)
              * signBracket E rho1 rho2 cy cz < 0 := by
            have h2 := Rat.mul_lt_mul_of_pos_left h
              (by grind : (0 : Rat) < rho2 - rho1)
            grind
          grind
  obtain ⟨hs1, hs2, hs3⟩ := hsign
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      apply hs1.mp
      rw [← hdiff]; grind
    · intro h
      have := hs1.mpr h
      rw [← hdiff] at this; grind
  · constructor
    · intro h
      apply hs2.mp
      rw [← hdiff]; grind
    · intro h
      have := hs2.mpr h
      rw [← hdiff] at this; grind
  · constructor
    · intro h
      apply hs3.mp
      rw [← hdiff]; grind
    · intro h
      have := hs3.mpr h
      rw [← hdiff] at this; grind

/-! ## Axial regime: sign cannot flip -/

theorem zSq_axial (E rho : Rat) :
    zSq E rho 1 1 = E * (6 * rho - E) / 9 := by
  unfold zSq transverseA transverseB; grind

theorem signBracket_axial (E rho1 rho2 : Rat) :
    signBracket E rho1 rho2 1 1 = 6 * E := by
  unfold signBracket transverseA transverseB; grind

/-- Axial no-flip: inside the axial band (`0 < E`, both sides
propagating), denser side has strictly larger squared
impedance. The board sign is forced axially. -/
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
    (hE : E ≠ 0) (h1 : 6 * rho1 - E ≠ 0) :
    zSq E rho2 1 1 / zSq E rho1 1 1
      = (6 * rho2 - E) / (6 * rho1 - E) := by
  rw [zSq_axial, zSq_axial]; grind

/-! ## Oblique regime: sign flips, explicit witness -/

theorem zSq_zero_transverse (E rho : Rat) :
    zSq E rho 0 0 = (E - 5 * rho) * (7 * rho - E) := by
  unfold zSq transverseA transverseB; grind

theorem signBracket_zero_transverse (E rho1 rho2 : Rat) :
    signBracket E rho1 rho2 0 0
      = 12 * E - 35 * (rho1 + rho2) := by
  unfold signBracket transverseA transverseB; grind

/-- At `cy = cz = 0`, sign flips exactly when
`12 * E < 35 * (rho1 + rho2)`, inside the two-sided band
`5 * rho2 ≤ E ≤ 7 * rho1` (for `rho1 < rho2`). Both conditions
can hold together; the witness below is one exact point. -/
theorem sign_flip_zero_transverse_iff (E rho1 rho2 : Rat)
    (hrho : rho1 < rho2) :
    zSq E rho2 0 0 < zSq E rho1 0 0
      ↔ 12 * E < 35 * (rho1 + rho2) := by
  have h := (zSq_order_iff E rho1 rho2 0 0 hrho (by
    unfold transverseB; grind)).2.2
  rw [signBracket_zero_transverse] at h
  constructor
  · intro hh
    have := h.mp hh; grind
  · intro hh
    apply h.mpr; grind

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

/-- With `B > 0` and `rho > 0`, squared impedance is
nonnegative exactly inside the propagating band, positive
exactly in its interior, and zero exactly at band edges. -/
theorem zSq_nonneg_iff_band (E rho cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz) :
    0 ≤ zSq E rho cy cz
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) := by
  have hband := band_iff E rho cy cz hrho hB
  have hz := zSq_eq_rho_sq E rho cy cz (by grind) (by grind)
  constructor
  · intro h
    apply hband.mp
    rw [hz] at h
    have hsq : cxOf E rho cy cz ^ 2 ≤ 1 := by
      by_cases hh : cxOf E rho cy cz ^ 2 ≤ 1
      · exact hh
      · exfalso
        have h1 : rho ^ 2 * (1 - cxOf E rho cy cz ^ 2) < 0 := by
          have h2 : (0 : Rat) < rho ^ 2 := by
            have e2 : rho ^ 2 = rho * rho := by grind
            rw [e2]; exact mul_pos_ob hrho hrho
          have h3 := Rat.mul_lt_mul_of_pos_left
            (by grind : (1 : Rat) - cxOf E rho cy cz ^ 2 < 0) h2
          grind
        grind
    exact abs_le_one_of_sq_le_ob hsq
  · intro h
    have hcx := hband.mpr h
    rw [hz]
    apply mul_nonneg_ob (sq_nonneg_ob rho)
    have h1 : cxOf E rho cy cz ^ 2 ≤ 1 := by
      have hprod : 0 ≤ (1 - cxOf E rho cy cz)
          * (1 + cxOf E rho cy cz) :=
        mul_nonneg_ob (by grind) (by grind)
      have e : (1 - cxOf E rho cy cz) * (1 + cxOf E rho cy cz)
          = 1 - cxOf E rho cy cz ^ 2 := by grind
      grind
    grind

theorem zSq_pos_of_interior (E rho cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz)
    (hlo : rho * (transverseA cy cz - transverseB cy cz) < E)
    (hhi : E < rho * (transverseA cy cz + transverseB cy cz)) :
    0 < zSq E rho cy cz := by
  have hband := band_iff E rho cy cz hrho hB
  have hcx := hband.mpr ⟨by grind, by grind⟩
  have hz := zSq_eq_rho_sq E rho cy cz (by grind) (by grind)
  rw [hz]
  apply mul_pos_ob
  · have e2 : rho ^ 2 = rho * rho := by grind
    rw [e2]; exact mul_pos_ob hrho hrho
  have hne1 : cxOf E rho cy cz ≠ 1 := by
    intro hh
    have hspec := cxOf_spec E rho cy cz (by grind) (by grind)
    rw [hh] at hspec
    grind
  have hne2 : cxOf E rho cy cz ≠ -1 := by
    intro hh
    have hspec := cxOf_spec E rho cy cz (by grind) (by grind)
    rw [hh] at hspec
    grind
  have hsq : cxOf E rho cy cz ^ 2 < 1 := by
    have hprod : 0 < (1 - cxOf E rho cy cz)
        * (1 + cxOf E rho cy cz) :=
      mul_pos_ob (by grind) (by grind)
    have e : (1 - cxOf E rho cy cz) * (1 + cxOf E rho cy cz)
        = 1 - cxOf E rho cy cz ^ 2 := by grind
    grind
  grind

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
