/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution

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

/-- With known positive gravity and scale, effective gravity recovers the nonnegative width.
The margin inversion also uses fixed stress. Equal readouts of each kind identify equal
nonnegative widths under their respective calibrations. -/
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
