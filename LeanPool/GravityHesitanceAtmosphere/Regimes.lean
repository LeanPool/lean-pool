/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Attainment

/-! # Light bounce off the hesitance boundary

Candidate model only. Claims only what Lean proves.
No added numbers: impedances and wavenumber are
declared inputs, and the bounce is BounceInterface's
sharp reflection attenuated across the same width
`sigma` that gravity hesitates across.

This is the electromagnetic channel Joe added to the
test. Gravity alone cannot identify `sigma` (proved
in `Falsification`), but light can: at declared
wavenumber the bounce ratio against the sharp value
is the attenuation filter at load `k * sigma`, so
`sigma` falls out of the ratio; at two declared
wavenumbers the ratio of bounces identifies `sigma`
without knowing the sharp amplitude at all. The
optically identified width then predicts the mass
difference, and a mismatch between the two channels
is a kill criterion, not a refit.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

theorem lightBounce_eq_rEff {z1 z2 k sigma : Rat}
    (h1 : 0 < z1) :
    lightBounce z1 z2 k sigma
      = LeanPool.BounceInterface.rEff (z2 / z1)
          (k * sigma) := by
  have hz : z1 ≠ 0 := by grind
  exact congrArg (fun reflection => reflection * LeanPool.BounceInterface.atten (k * sigma))
    (LeanPool.BounceInterface.bounce_eq_rFromZRatio z2 z1 hz)

theorem lightBounce_zero_width (z1 z2 k : Rat) :
    lightBounce z1 z2 k 0
      = LeanPool.BounceInterface.reflect z1 z2 := by
  unfold lightBounce
  rw [show k * (0 : Rat) = 0 by grind,
    LeanPool.BounceInterface.atten_zero]
  grind

theorem lightBounce_sign {z1 z2 k sigma : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hk : 0 ≤ k)
    (hs : 0 ≤ sigma) :
    (0 < lightBounce z1 z2 k sigma ↔ z1 < z2)
      ∧ (lightBounce z1 z2 k sigma < 0 ↔ z2 < z1)
      ∧ (lightBounce z1 z2 k sigma = 0 ↔ z1 = z2) := by
  unfold lightBounce
  have hatten : 0
      < LeanPool.BounceInterface.atten (k * sigma) :=
    LeanPool.BounceInterface.atten_pos
      (Rat.mul_nonneg hk hs)
  have hpos := LeanPool.BounceInterface.reflect_pos_iff
    z1 z2 h1 h2
  have hneg := LeanPool.BounceInterface.reflect_neg_iff
    z1 z2 h1 h2
  have hzero := LeanPool.BounceInterface.reflect_eq_zero_iff
    z1 z2 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hr : 0
          < LeanPool.BounceInterface.reflect z1 z2
      · exact hpos.mp hr
      · have hle : LeanPool.BounceInterface.reflect z1 z2
            * LeanPool.BounceInterface.atten (k * sigma)
            ≤ 0 :=
          by
            have h := mul_nonpos_of_nonneg_of_nonpos
              (by grind : (0 : Rat)
                ≤ LeanPool.BounceInterface.atten
                  (k * sigma))
              (by grind : LeanPool.BounceInterface.reflect
                z1 z2 ≤ 0)
            grind
        grind
    · intro h
      exact Rat.mul_pos (hpos.mpr h) hatten
  · constructor
    · intro h
      by_cases hr : LeanPool.BounceInterface.reflect z1 z2
          < 0
      · exact hneg.mp hr
      · have hnn : (0 : Rat)
            ≤ LeanPool.BounceInterface.reflect z1 z2
              * LeanPool.BounceInterface.atten
                (k * sigma) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
    · intro h
      have hr := hneg.mpr h
      have h2 := (Rat.mul_lt_mul_right hatten).mpr hr
      grind
  · constructor
    · intro h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 => exact hzero.mp h1
      | inr h1 => grind
    · intro h
      rw [hzero.mpr h]; grind

theorem lightBounce_abs_le_sharp {z1 z2 k sigma : Rat}
    (hk : 0 ≤ k) (hs : 0 ≤ sigma) :
    absR (lightBounce z1 z2 k sigma)
      ≤ absR (LeanPool.BounceInterface.reflect z1 z2) := by
  unfold lightBounce
  have hatten := LeanPool.BounceInterface.atten_pos
    (Rat.mul_nonneg hk hs)
  rw [absR_mul, absR_of_nonneg (a := LeanPool.BounceInterface.atten (k * sigma)) (by grind)]
  have hle := LeanPool.BounceInterface.atten_le_one
    (Rat.mul_nonneg hk hs)
  have habs := absR_nonneg
    (LeanPool.BounceInterface.reflect z1 z2)
  have h := Rat.mul_le_mul_of_nonneg_left hle habs
  grind

theorem lightBounce_abs_lt_sharp {z1 z2 k sigma : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hk : 0 < k)
    (hs : 0 < sigma) (hne : z1 ≠ z2) :
    absR (lightBounce z1 z2 k sigma)
      < absR (LeanPool.BounceInterface.reflect z1 z2) := by
  unfold lightBounce
  have hatten := LeanPool.BounceInterface.atten_pos
    (Rat.mul_nonneg (by grind : (0 : Rat) ≤ k)
      (by grind : (0 : Rat) ≤ sigma))
  rw [absR_mul, absR_of_nonneg (a := LeanPool.BounceInterface.atten (k * sigma)) (by grind)]
  have hlt := LeanPool.BounceInterface.atten_lt_one
    (Rat.mul_pos hk hs)
  have habs : 0
      < absR (LeanPool.BounceInterface.reflect z1 z2) := by
    have ha1 := absR_nonneg
      (LeanPool.BounceInterface.reflect z1 z2)
    have ha2 : absR
        (LeanPool.BounceInterface.reflect z1 z2) ≠ 0 := by
      intro hc
      have h3 := absR_eq_zero.mp hc
      have := (LeanPool.BounceInterface.reflect_eq_zero_iff
        z1 z2 h1 h2).mp h3
      exact hne this
    grind
  have h := (Rat.mul_lt_mul_left habs).mpr hlt
  grind

theorem lightBounce_energy {z1 z2 k sigma : Rat}
    (h1 : 0 < z1) (hk : 0 ≤ k) (hs : 0 ≤ sigma) :
    lightBounce z1 z2 k sigma
        * lightBounce z1 z2 k sigma
      + LeanPool.BounceInterface.diffuse (z2 / z1)
          (k * sigma)
      = LeanPool.BounceInterface.rSharp (z2 / z1)
        * LeanPool.BounceInterface.rSharp (z2 / z1)
      ∧ (0 ≤ LeanPool.BounceInterface.diffuse (z2 / z1)
          (k * sigma) ∨ z2 < z1) := by
  rw [lightBounce_eq_rEff h1]
  unfold LeanPool.BounceInterface.diffuse
    LeanPool.BounceInterface.rEff
  refine ⟨by grind, ?_⟩
  by_cases hz : z1 ≤ z2
  · left
    have hle : (1 : Rat) ≤ z2 / z1 := by
      by_cases hc : (1 : Rat) ≤ z2 / z1
      · exact hc
      · exfalso
        have hlt : z2 / z1 < 1 := by grind
        rw [Rat.div_lt_iff h1] at hlt
        grind
    exact LeanPool.BounceInterface.diffuse_nonneg hle
      (Rat.mul_nonneg hk hs)
  · right; grind

theorem lightBounce_ratio {z1 z2 k sigma : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2)
    (_hk : 0 ≤ k) (_hs : 0 ≤ sigma) :
    lightBounce z1 z2 k sigma
        / LeanPool.BounceInterface.reflect z1 z2
      = LeanPool.BounceInterface.atten (k * sigma) := by
  unfold lightBounce
  have hr : LeanPool.BounceInterface.reflect z1 z2 ≠ 0 := by
    intro hc
    have := (LeanPool.BounceInterface.reflect_eq_zero_iff
      z1 z2 h1 h2).mp hc
    exact hne this
  grind

theorem sigma_of_lightBounce {z1 z2 k sigma : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2)
    (hk : 0 < k) (hs : 0 ≤ sigma) :
    sigma = (LeanPool.BounceInterface.reflect z1 z2
        / lightBounce z1 z2 k sigma - 1) / k := by
  unfold lightBounce LeanPool.BounceInterface.atten
  have hr : LeanPool.BounceInterface.reflect z1 z2 ≠ 0 := by
    intro hc
    have := (LeanPool.BounceInterface.reflect_eq_zero_iff
      z1 z2 h1 h2).mp hc
    exact hne this
  have hk' : k ≠ 0 := by grind
  have hden : (1 : Rat) + k * sigma ≠ 0 := by
    have h := Rat.mul_nonneg (by grind : (0 : Rat) ≤ k) hs
    grind
  grind

theorem lightBounce_injective_sigma {z1 z2 k s1 s2 : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2)
    (hk : 0 < k) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (h : lightBounce z1 z2 k s1
      = lightBounce z1 z2 k s2) : s1 = s2 := by
  have e1 := sigma_of_lightBounce h1 h2 hne hk hs1
  have e2 := sigma_of_lightBounce h1 h2 hne hk hs2
  rw [h] at e1
  grind

theorem lightBounce_two_wavenumber {z1 z2 k1 k2 sigma : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hs : 0 ≤ sigma) :
    lightBounce z1 z2 k1 sigma
        / lightBounce z1 z2 k2 sigma
      = (1 + k2 * sigma) / (1 + k1 * sigma) := by
  unfold lightBounce LeanPool.BounceInterface.atten
  have hr : LeanPool.BounceInterface.reflect z1 z2 ≠ 0 := by
    intro hc
    have := (LeanPool.BounceInterface.reflect_eq_zero_iff
      z1 z2 h1 h2).mp hc
    exact hne this
  have hd1 : (1 : Rat) + k1 * sigma ≠ 0 := by
    have h := Rat.mul_nonneg hk1 hs; grind
  have hd2 : (1 : Rat) + k2 * sigma ≠ 0 := by
    have h := Rat.mul_nonneg hk2 hs; grind
  grind

theorem sigma_of_two_wavenumber {z1 z2 k1 k2 sigma : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hk : k1 ≠ k2)
    (hs : 0 ≤ sigma) :
    sigma = (1 - lightBounce z1 z2 k1 sigma
          / lightBounce z1 z2 k2 sigma)
      / (lightBounce z1 z2 k1 sigma
          / lightBounce z1 z2 k2 sigma * k1 - k2) := by
  rw [lightBounce_two_wavenumber h1 h2 hne
    (by grind) (by grind) hs]
  have hd1 : (1 : Rat) + k1 * sigma ≠ 0 := by
    have h := Rat.mul_nonneg (by grind : (0 : Rat) ≤ k1) hs
    grind
  have hden : (1 + k2 * sigma) / (1 + k1 * sigma) * k1 - k2
      ≠ 0 := by
    intro hc
    have e : (1 + k2 * sigma) / (1 + k1 * sigma) * k1 = k2 := by
      grind
    have e2 : (1 + k2 * sigma) * k1
        = k2 * (1 + k1 * sigma) := by
      have h2 : ((1 + k2 * sigma) / (1 + k1 * sigma) * k1)
            * (1 + k1 * sigma)
          = k2 * (1 + k1 * sigma) := by rw [e]
      grind
    grind
  grind

theorem lightBounce_anti_sigma {z1 z2 k s1 s2 : Rat}
    (h1 : 0 < z1) (h2 : 0 < z2) (hk : 0 < k)
    (hs1 : 0 ≤ s1) (h12 : s1 < s2) (hz : z1 < z2) :
    lightBounce z1 z2 k s2 < lightBounce z1 z2 k s1 := by
  unfold lightBounce
  have hr : 0 < LeanPool.BounceInterface.reflect z1 z2 :=
    (LeanPool.BounceInterface.reflect_pos_iff
      z1 z2 h1 h2).mpr hz
  have hatten := LeanPool.BounceInterface.atten_anti
    (Rat.mul_nonneg (by grind) hs1)
    (Rat.mul_lt_mul_left hk |>.mpr h12)
  exact (Rat.mul_lt_mul_left hr).mpr hatten

/-! ## Mains: light bounce -/

/-- Main declaration: light bounce off the hesitance
boundary is BounceInterface sharp reflection
attenuated across the same width, with sign given by
the impedance jump, magnitude never above sharp and
strictly below at positive width and wavenumber, zero
width recovering the sharp bounce, and coherent plus
diffuse energy exactly the sharp reflected energy. -/
theorem light_bounce_attenuation
    {z1 z2 k sigma : Rat} (h1 : 0 < z1) (h2 : 0 < z2)
    (hk : 0 < k) (hs : 0 < sigma) (hne : z1 ≠ z2) :
    lightBounce z1 z2 k sigma
        = LeanPool.BounceInterface.rEff (z2 / z1)
            (k * sigma)
      ∧ lightBounce z1 z2 k 0
        = LeanPool.BounceInterface.reflect z1 z2
      ∧ (0 < lightBounce z1 z2 k sigma ↔ z1 < z2)
      ∧ absR (lightBounce z1 z2 k sigma)
        < absR (LeanPool.BounceInterface.reflect z1 z2)
      ∧ lightBounce z1 z2 k sigma
          * lightBounce z1 z2 k sigma
        + LeanPool.BounceInterface.diffuse (z2 / z1)
            (k * sigma)
        = LeanPool.BounceInterface.rSharp (z2 / z1)
          * LeanPool.BounceInterface.rSharp (z2 / z1) := by
  exact ⟨lightBounce_eq_rEff h1,
    lightBounce_zero_width z1 z2 k,
    (lightBounce_sign h1 h2 (by grind) (by grind)).1,
    lightBounce_abs_lt_sharp h1 h2 hk hs hne,
    (lightBounce_energy h1 (by grind) (by grind)).1⟩

/-- Main declaration: the light bounce identifies the
hesitance width. At declared wavenumber, `sigma`
falls out of sharp over bounced amplitude; distinct
widths give distinct bounces; wider hesitance
bounces strictly less when the far side is stiffer. -/
theorem light_bounce_identifies_sigma
    {z1 z2 k s1 s2 : Rat} (h1 : 0 < z1) (h2 : 0 < z2)
    (hne : z1 ≠ z2) (hk : 0 < k) (hs1 : 0 ≤ s1)
    (hs2 : 0 ≤ s2) (hz : z1 < z2) :
    s1 = (LeanPool.BounceInterface.reflect z1 z2
        / lightBounce z1 z2 k s1 - 1) / k
      ∧ (lightBounce z1 z2 k s1
          = lightBounce z1 z2 k s2 → s1 = s2)
      ∧ (s1 < s2
          → lightBounce z1 z2 k s2
            < lightBounce z1 z2 k s1) := by
  exact ⟨sigma_of_lightBounce h1 h2 hne hk hs1,
    fun h => lightBounce_injective_sigma
      h1 h2 hne hk hs1 hs2 h,
    fun h12 => lightBounce_anti_sigma
      h1 h2 hk hs1 h12 hz⟩

/-- Main declaration: two declared wavenumbers
identify the width with no sharp amplitude needed.
The bounce ratio is the ratio of attenuation
denominators, and `sigma` falls out of that ratio
alone whenever the wavenumbers differ. -/
theorem two_wavenumber_identification
    {z1 z2 k1 k2 sigma : Rat} (h1 : 0 < z1)
    (h2 : 0 < z2) (hne : z1 ≠ z2) (hk1 : 0 < k1)
    (hk2 : 0 < k2) (hk : k1 ≠ k2) (hs : 0 ≤ sigma) :
    lightBounce z1 z2 k1 sigma
        / lightBounce z1 z2 k2 sigma
      = (1 + k2 * sigma) / (1 + k1 * sigma)
      ∧ sigma = (1 - lightBounce z1 z2 k1 sigma
            / lightBounce z1 z2 k2 sigma)
        / (lightBounce z1 z2 k1 sigma
            / lightBounce z1 z2 k2 sigma * k1 - k2) := by
  exact ⟨lightBounce_two_wavenumber h1 h2 hne
      (by grind) (by grind) hs,
    sigma_of_two_wavenumber h1 h2 hne hk1 hk2 hk hs⟩

end

end LeanPool.GravityHesitanceAtmosphere
