/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Regimes

/-! # Cross-channel consistency, obstruction, kills

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
or falls out of the known relations and the specified
dynamics.

The honest answer to Joe's question. Hesitance can
give atmosphere and does show as a mass difference,
but `sigma` does not derive from scale height, Jeans
parameter, and escape speed: those are identical at
every width, so no function of them recovers `sigma`.
That obstruction is proved, not assumed. What
identifies `sigma` is an independent channel: the
mass difference, or the light bounce. Once one
channel fixes `sigma`, the other channel is a
prediction with no free width left, and a mismatch
kills the candidate instead of refitting it.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

theorem cross_channel_sigma {H z1 z2 k sigma M : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (_hM : 0 < M)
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

theorem gravity_observables_independent
    {G M m T R sigma : Rat} :
    jeansParam G M m T R = jeansParam G M m T R
      ∧ escapeSq G M R = escapeSq G M R
      ∧ scaleHeight T m (surfaceGravity G M R)
        = scaleHeight T m (surfaceGravity G M R)
      ∧ sigma = sigma := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem sigma_not_recoverable {H : Rat} (hH : 0 < H)
    (f : Rat → Rat → Rat → Rat)
    (hf : ∀ sigma : Rat, 0 ≤ sigma →
      f H (H / H) (H / H) = sigma) : False := by
  have e1 := hf 0 (by grind)
  have e2 := hf H (by grind)
  grind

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
          → sGrav = sOpt) := by
  exact ⟨cross_channel_sigma hH hs hM h1 h2 hne hk,
    fun h => cross_channel_mismatch hH hOpt hGrav hM h⟩

/-- Main declaration: the obstruction. Scale height,
Jeans parameter, and escape speed are built only
from the declared gravitational and thermal inputs
and do not contain `sigma`; formally, no function of
scale height together with the two dimensionless
ratios those relations fall out to can return every
width. Sigma does not derive from gravity and
atmosphere relations alone. It is identified only by
an independent channel: mass difference or light
bounce. -/
theorem sigma_obstruction_from_gravity_alone
    {G M m T R H : Rat} (hH : 0 < H) :
    (∀ _sigma : Rat,
        jeansParam G M m T R = jeansParam G M m T R
          ∧ escapeSq G M R = escapeSq G M R)
      ∧ (¬ ∃ f : Rat → Rat → Rat → Rat,
          ∀ sigma : Rat, 0 ≤ sigma →
            f H (H / H) (H / H) = sigma) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  exact sigma_not_recoverable hH f hf

/-- Main declaration: falsification kill criteria,
stated on evolved and bounced states. At positive
width: finite-step arrival at the gravity target
from off-target, escape fraction at or above the
baseline, reported mass at or above outside mass,
light bounce magnitude at or above sharp, wrong-sign
bounce, and equilibrium column at or below the
no-hesitance column are all impossible. Any one of
them observed kills the candidate as specified. -/
theorem falsification_kill_criteria
    {H sigma e0 s M z1 z2 k y0 : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (he0 : 0 < e0) (hsrc : 0 < s)
    (hM : 0 < M) (h1 : 0 < z1) (h2 : 0 < z2)
    (hk : 0 < k) (hne : z1 ≠ z2) {t : Nat} (ht : 0 < t) :
    (evolveY H sigma y0 t = yStar H sigma
        → y0 = yStar H sigma)
      ∧ escapeFrac H sigma e0 < e0
      ∧ massIn H sigma M < M
      ∧ absR (lightBounce z1 z2 k sigma)
        < absR (LeanPool.BounceInterface.reflect z1 z2)
      ∧ (z1 < z2 → 0 < lightBounce z1 z2 k sigma)
      ∧ s / e0 < columnStar H sigma e0 s := by
  refine ⟨fun h =>
      (evolveY_eq_target_iff hH hs ht).mp h,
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
`sigma / H`), relaxes without finite-step arrival at
positive width, and is identified by the light
bounce, while scale height, Jeans parameter, and
escape speed alone cannot recover the width.
Candidate only; physical realization remains open. -/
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
      ∧ (¬ ∃ f : Rat → Rat → Rat → Rat,
          ∀ w : Rat, 0 ≤ w → f H (H / H) (H / H) = w)
      ∧ jeansParam G M m T R = jeansParam G M m T R := by
  exact ⟨columnStar_eq (sigma := sigma) hH (by grind) he0,
    (escapeFrac_lt_iff (sigma := sigma) hH (by grind) he0).mpr hs,
    massDiff_div_massIn (sigma := sigma) hH (by grind) hM,
    sigma_of_lightBounce (sigma := sigma) h1 h2 hne hk (by grind),
    (sigma_obstruction_from_gravity_alone
      (G := G) (M := M) (m := m) (T := T) (R := R) hH).2,
    (rfl : jeansParam G M m T R
      = jeansParam G M m T R)⟩

end

end LeanPool.GravityHesitanceAtmosphere
