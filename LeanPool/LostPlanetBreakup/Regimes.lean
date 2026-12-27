/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Attainment

/-! # Solar quantities and readout identifiability

For positive distances the prescribed solar quantities increase inward,
and the modeled tidal margin decreases inward. With the other inputs
held fixed, the width margin and retained-mass readout are independent
of distance. Under positive gravity and scale, the margin determines
width by inversion.
-/

namespace LeanPool.LostPlanetBreakup

public section

/-- Breakup readout: hesitance margin together with
intact mass. Distance is deliberately absent, which is
the identifiability point. -/
@[expose] def readout (g H sigma s x q : Rat) (t : Nat) :
    Rat × Rat :=
  (margin g H sigma s, intact x q t)

theorem flux_ratio_gt_one {L a b : Rat} (hL : 0 < L)
    (ha : 0 < a) (hab : a < b) :
    1 < solarFlux L a / solarFlux L b := by
  have hlt := solarFlux_anti hL ha hab
  have hpos := solarFlux_pos hL (by grind : 0 < b)
  rw [Rat.lt_div_iff hpos]
  grind

theorem tide_ratio_gt_one {G M R a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (hR : 0 < R) (ha : 0 < a) (hab : a < b) :
    1 < solarTide G M R a / solarTide G M R b := by
  have hlt := solarTide_anti hG hM hR ha hab
  have hpos := solarTide_pos hG hM hR (by grind : 0 < b)
  rw [Rat.lt_div_iff hpos]
  grind

theorem gravity_ratio_gt_one {G M a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (ha : 0 < a) (hab : a < b) :
    1 < solarGravity G M a / solarGravity G M b := by
  have hlt := solarGravity_anti hG hM ha hab
  have hpos := solarGravity_pos hG hM (by grind : 0 < b)
  rw [Rat.lt_div_iff hpos]
  grind

theorem margin_injective {g H s1 s2 s : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (h : margin g H s1 s = margin g H s2 s) :
    s1 = s2 := by
  by_cases hc : s1 = s2
  · exact hc
  · by_cases hlt : s1 < s2
    · have h2 : margin g H s2 s < margin g H s1 s :=
        margin_strict_anti hg hH hs1 hlt
      grind
    · have h2 : margin g H s1 s < margin g H s2 s :=
        margin_strict_anti hg hH hs2 (show s2 < s1 by grind)
      grind

theorem effGravity_injective {g H s1 s2 : Rat}
    (hg : 0 < g) (hH : 0 < H) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (h : effGravity g H s1 = effGravity g H s2) :
    s1 = s2 := by
  have hm : margin g H s1 0 = margin g H s2 0 := by
    unfold margin; grind
  exact margin_injective hg hH hs1 hs2 hm

theorem sigma_eq_of_effGravity {g H sigma : Rat}
    (hg : 0 < g) (hH : 0 < H) (hs : 0 ≤ sigma) :
    sigma = H * (g / effGravity g H sigma - 1) := by
  unfold effGravity yStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : g ≠ 0 := by grind
  have h3 : H ≠ 0 := by grind
  grind

theorem sigma_eq_of_margin {g H sigma s : Rat}
    (hg : 0 < g) (hH : 0 < H) (hs : 0 ≤ sigma) :
    sigma = H * (g / (margin g H sigma s + s) - 1) := by
  have h : margin g H sigma s + s = effGravity g H sigma := by
    unfold margin; grind
  rw [h]
  exact sigma_eq_of_effGravity hg hH hs

/-! ## Mains: regimes -/

/-- Compare the specified gravity, flux, and tide at two positive distances. -/
theorem comet_channel_sign_distinction
    {g G M L R H sigma s x q a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (ha : 0 < a)
    (hab : a < b) (t : Nat) :
    solarFlux L b < solarFlux L a
      ∧ solarTide G M R b < solarTide G M R a
      ∧ solarGravity G M b < solarGravity G M a
      ∧ 1 < solarFlux L a / solarFlux L b
      ∧ 1 < solarTide G M R a / solarTide G M R b
      ∧ 1 < solarGravity G M a / solarGravity G M b
      ∧ tidalMargin g G M R a < tidalMargin g G M R b
      ∧ readout g H sigma s x q t
          = readout g H sigma s x q t := by
  exact ⟨solarFlux_anti hL ha hab,
    solarTide_anti hG hM hR ha hab,
    solarGravity_anti hG hM ha hab,
    flux_ratio_gt_one hL ha hab,
    tide_ratio_gt_one hG hM hR ha hab,
    gravity_ratio_gt_one hG hM ha hab,
    tidalMargin_mono hG hM hR ha hab,
    rfl⟩

/-- The observation map at a specified distance, with all other inputs fixed.
The width margin and retained mass have no distance dependence. -/
@[expose] def distanceReadout (g H sigma s x q : Rat) (t : Nat) (_distance : Rat) : Rat × Rat :=
  readout g H sigma s x q t

/-- Distinct positive distances yield the same observation when the other inputs
are fixed, so the observation has no inverse on positive distances. -/
theorem positive_distance_identifiability_obstruction
    (g H sigma s x q : Rat) (t : Nat) {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    distanceReadout g H sigma s x q t a = distanceReadout g H sigma s x q t b
      ∧ ¬ ∃ f : Rat × Rat → Rat,
        ∀ distance : Rat, 0 < distance →
          f (distanceReadout g H sigma s x q t distance) = distance := by
  refine ⟨rfl, ?_⟩
  rintro ⟨f, hf⟩
  apply hne
  exact (hf a ha).symm.trans (hf b hb)

theorem distance_identifiability_obstruction
    (g H sigma s x q : Rat) (t : Nat) :
    ¬ ∃ f : Rat × Rat → Rat,
        ∀ a : Rat, f (readout g H sigma s x q t) = a := by
  rintro ⟨f, hf⟩
  exact (positive_distance_identifiability_obstruction g H sigma s x q t
    (a := 1) (b := 2) (by grind) (by grind) (by grind)).2 ⟨f, fun a _ => hf a⟩

/-- Main declaration: sigma identification from margin.
The width is recovered exactly from effective gravity
and from the margin by inversion, and equal margins or
equal effective gravities at nonnegative widths imply
equal widths. The breakup channel identifies width,
not distance. -/
theorem sigma_identification_from_margin
    {g H sigma s1 s2 s : Rat} (hg : 0 < g) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    sigma = H * (g / effGravity g H sigma - 1)
      ∧ sigma = H * (g / (margin g H sigma s + s) - 1)
      ∧ (margin g H s1 s = margin g H s2 s → s1 = s2)
      ∧ (effGravity g H s1 = effGravity g H s2
          → s1 = s2)
      ∧ (s1 < s2 → margin g H s2 s < margin g H s1 s) := by
  exact ⟨sigma_eq_of_effGravity hg hH hs,
    sigma_eq_of_margin hg hH hs,
    fun h => margin_injective hg hH hs1 hs2 h,
    fun h => effGravity_injective hg hH hs1 hs2 h,
    fun h => margin_strict_anti hg hH hs1 h⟩

end

end LeanPool.LostPlanetBreakup
