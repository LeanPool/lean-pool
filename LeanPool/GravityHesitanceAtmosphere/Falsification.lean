/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Attainment
public import LeanPool.GravityHesitanceAtmosphere.Regimes

/-! # Cross-channel consistency and falsification

At fixed inputs, the baseline scale height, Jeans parameter and squared
escape speed are independent of width. The equilibrium gravity fraction
can recover the width at known positive scale height. When the calibrated
bounce identifies the width, that width predicts the equilibrium mass
difference. The stated strict comparisons test the candidate model within
its positivity and impedance hypotheses.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

theorem cross_channel_sigma {H z1 z2 k sigma M : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2)
    (hk : 0 < k) :
    massDiff H sigma M
      = delta H
          ((LeanPool.BounceInterface.reflect z1 z2
            / lightBounce z1 z2 k sigma - 1) / k) * M := by
  rw [← sigma_of_lightBounce h1 h2 hne hk hs]
  exact massDiff_eq hH hs

theorem cross_channel_mismatch {H sOpt sGrav M : Rat}
    (hH : 0 < H) (hOpt : 0 ≤ sOpt) (hGrav : 0 ≤ sGrav)
    (hM : 0 < M)
    (h : massDiff H sGrav M = delta H sOpt * M) :
    sGrav = sOpt := by
  rw [massDiff_eq hH hGrav] at h
  have hd : delta H sGrav = delta H sOpt := by
    have hM' : M ≠ 0 := by grind
    grind
  exact delta_injective hH hGrav hOpt hd

/-! ## Mains: consistency, obstruction, kills -/

/-- Main declaration: cross-channel consistency. The
width the light bounce identifies predicts the mass
difference exactly, with no free width left; and if
the gravitational channel's mass difference matches
the optical channel's predicted fraction, the two
widths are the same width. A mismatch therefore
falsifies the candidate rather than refitting it. -/
theorem cross_channel_consistency
    {H z1 z2 k sigma M sOpt sGrav : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hM : 0 < M) (h1 : 0 < z1)
    (h2 : 0 < z2) (hne : z1 ≠ z2) (hk : 0 < k)
    (hOpt : 0 ≤ sOpt) (hGrav : 0 ≤ sGrav) :
    massDiff H sigma M
        = delta H
            ((LeanPool.BounceInterface.reflect z1 z2
              / lightBounce z1 z2 k sigma - 1) / k) * M
      ∧ (massDiff H sGrav M = delta H sOpt * M
          ↔ sGrav = sOpt) := by
  refine ⟨cross_channel_sigma hH hs h1 h2 hne hk, ?_⟩
  constructor
  · exact cross_channel_mismatch hH hOpt hGrav hM
  · intro hwidth
    rw [hwidth]
    exact massDiff_eq hH hOpt

/-- At fixed baseline inputs, no function of the baseline scale height, Jeans
parameter, and squared escape speed recovers every nonnegative width. -/
theorem sigma_obstruction_from_gravity_alone (G M m T R : Rat) :
    ¬ ∃ recover : Rat → Rat → Rat → Rat,
      ∀ width : Rat, 0 ≤ width →
        recover (scaleHeight T m (surfaceGravity G M R))
          (jeansParam G M m T R) (escapeSq G M R) = width := by
  rintro ⟨recover, hrecover⟩
  have hzero := hrecover 0 (by decide)
  have hone := hrecover 1 (by decide)
  exact (by decide : (0 : Rat) ≠ 1) (hzero.symm.trans hone)

/-- At positive scale height, width, baseline per-step escape fraction,
source, outside mass, impedances and wavenumber, and with unequal impedances,
gravity arrival requires starting at target. The per-step escape fraction,
reported mass, and absolute reflection each lie strictly below their
baselines. Positive impedance jump gives positive reflection, and the
equilibrium column strictly exceeds its zero-width value. -/
theorem falsification_kill_criteria
    {H sigma e0 s M z1 z2 k y0 : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (he0 : 0 < e0) (hsrc : 0 < s)
    (hM : 0 < M) (h1 : 0 < z1) (h2 : 0 < z2)
    (hk : 0 < k) (hne : z1 ≠ z2) {t : Nat} :
    (evolveY H sigma y0 t = yStar H sigma
        → y0 = yStar H sigma)
      ∧ escapeFrac H sigma e0 < e0
      ∧ massIn H sigma M < M
      ∧ absR (lightBounce z1 z2 k sigma)
        < absR (LeanPool.BounceInterface.reflect z1 z2)
      ∧ (z1 < z2 → 0 < lightBounce z1 z2 k sigma)
      ∧ s / e0 < columnStar H sigma e0 s := by
  refine ⟨fun h =>
      (evolveY_eq_target_iff hH hs).mp h,
    (escapeFrac_lt_iff hH (by grind) he0).mpr hs,
    (massIn_lt_iff hH (by grind) hM).mpr hs,
    lightBounce_abs_lt_sharp h1 h2 hk hs hne,
    fun hz => (lightBounce_sign h1 h2 (by grind)
      (by grind)).1.mpr hz, ?_⟩
  rw [columnStar_eq hH (by grind) he0]
  have hdiv : (0 : Rat) < sigma / H :=
    div_pos_of_pos_of_pos hs hH
  have hpos : (0 : Rat) < s / e0 :=
    div_pos_of_pos_of_pos hsrc he0
  have h := (Rat.mul_lt_mul_left hpos).mpr
    (show (1 : Rat) < 1 + sigma / H by grind)
  grind

/-- Main declaration: capstone. Hesitance gives
atmosphere (equilibrium column scaled by
`1 + sigma / H`, escape fraction reduced), shows as
a mass difference (difference over reported mass is
`sigma / H`), and is identified by the light bounce.
The three baseline observables cannot recover every
width at fixed gravitational and thermal inputs. -/
theorem capstone_gravity_hesitance_atmosphere
    {H sigma e0 s M z1 z2 k G m T R : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he0 : 0 < e0)
    (hM : 0 < M) (h1 : 0 < z1) (h2 : 0 < z2)
    (hk : 0 < k) (hne : z1 ≠ z2) :
    columnStar H sigma e0 s
        = s / e0 * (1 + sigma / H)
      ∧ escapeFrac H sigma e0 < e0
      ∧ massDiff H sigma M / massIn H sigma M
        = sigma / H
      ∧ sigma = (LeanPool.BounceInterface.reflect z1 z2
          / lightBounce z1 z2 k sigma - 1) / k
      ∧ (¬ ∃ recover : Rat → Rat → Rat → Rat,
          ∀ width : Rat, 0 ≤ width →
            recover (scaleHeight T m (surfaceGravity G M R))
              (jeansParam G M m T R) (escapeSq G M R) = width) := by
  exact ⟨columnStar_eq (sigma := sigma) hH (by grind) he0,
    (escapeFrac_lt_iff (sigma := sigma) hH (by grind) he0).mpr hs,
    massDiff_div_massIn (sigma := sigma) hH (by grind) hM,
    sigma_of_lightBounce (sigma := sigma) h1 h2 hne hk (by grind),
    sigma_obstruction_from_gravity_alone G M m T R⟩

end

end LeanPool.GravityHesitanceAtmosphere
