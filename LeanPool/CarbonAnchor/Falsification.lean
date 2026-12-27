/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.CarbonAnchor.Impedance

/-!
# Carbon anchor: falsification thresholds and capstone fence

Candidate model only. Claims only what is proved here.

The anchor earns its keep only if its conditional claims can
fail cleanly. This module states the failure thresholds:
measured reflection outside the two-to-four-percent band puts
the impedance ratio outside `[51 / 49, 13 / 12]` with no refit;
a band containing both the three-percent condition and the
declared carbon-against-air proxy is wider than ninety-two
points, so the two cannot be blurred together; load at most
ten cannot attenuate the declared cold-front box to three
percent, and load at least nineteen overshoots below it; a
mass-per-girth-cubed readout outside the declared density
range excludes every declared carbon density. The capstone
collects the fences in one statement so the numbers cannot be
quoted without them: declared density, unknown outside medium,
missing wavelength, three percent conditional and not derived,
candidate only.

The C19 lattice context for the wider programme is Greg D.
Partin's work, with full credit to Greg D. Partin. No C19
result is used or restated here.
-/

namespace LeanPool.CarbonAnchor

public section

/-! ## Reflection bands and their widths -/

/-- Width of a closed band. -/
@[expose] def bandWidth (lo hi : Rat) : Rat := hi - lo

theorem band_width_of_mem {lo hi x y : Rat}
    (hx : InInterval lo hi x) (hy : InInterval lo hi y)
    (_h : x ≤ y) :
    y - x ≤ bandWidth lo hi := by
  unfold InInterval at hx hy
  unfold bandWidth
  grind

/-- Any reflection band containing both the three-percent
condition and a declared-proxy reflection above ninety-five
percent is wider than ninety-two points. The conditional
three-percent claim and the carbon-against-air proxy cannot
be reconciled by widening the band a little. -/
theorem band_containing_proxy_and_three_percent_wide
    {lo hi z : Rat}
    (hzlo : 43 < z) (hzhi : z < 44)
    (h1 : InInterval lo hi (3 / 100))
    (h2 : InInterval lo hi (rSharp z)) :
    92 / 100 < bandWidth lo hi := by
  have hproxy := proxy_carbon_air_reflection hzlo hzhi
  have hwidth := band_width_of_mem h1 h2 (by grind)
  grind

theorem measured_outside_band_ratio_outside {z : Rat}
    (hz : 0 < z)
    (h : rSharp z < 2 / 100 ∨ 4 / 100 < rSharp z) :
    z < 51 / 49 ∨ 13 / 12 < z := by
  have hband := three_percent_band hz
  by_cases hle : z ≤ 13 / 12
  · left
    by_cases hge : 51 / 49 ≤ z
    · exfalso
      have hmem := hband.mpr ⟨hge, hle⟩
      cases h with
      | inl hlt => grind
      | inr hgt => grind
    · grind
  · right; grind

theorem ratio_outside_band_measured_outside {z : Rat}
    (hz : 0 < z)
    (h : z < 51 / 49 ∨ 13 / 12 < z) :
    rSharp z < 2 / 100 ∨ 4 / 100 < rSharp z := by
  cases h with
  | inl hlt =>
    left
    have hmono : rSharp z < rSharp (51 / 49) :=
      rSharp_strictMono hz hlt
    have hval : rSharp (51 / 49) = 2 / 100 := by
      unfold rSharp; grind
    grind
  | inr hgt =>
    right
    have hmono : rSharp (13 / 12) < rSharp z :=
      rSharp_strictMono (by grind) hgt
    have hval : rSharp (13 / 12) = 4 / 100 := by
      unfold rSharp; grind
    grind

/-! ## Load thresholds: too little and too much -/

theorem load_at_most_ten_cannot_reach_three_percent
    {r t : Rat}
    (hr : 36 / 100 ≤ r) (ht : 0 ≤ t) (ht10 : t ≤ 10) :
    3 / 100 < attenuated r t := by
  have h1 : attenuated (36 / 100) 10 ≤ attenuated r t :=
    (attenuated_interval (rlo := 36 / 100) (rhi := r) (r := r)
      (tlo := t) (thi := 10) (t := t)
      (by grind) ht ⟨hr, by grind⟩ ⟨by grind, ht10⟩).1
  have hval : attenuated (36 / 100) 10 = 9 / 275 := by
    unfold attenuated; grind
  grind

theorem load_at_least_nineteen_overshoots
    {r t : Rat}
    (hr0 : 0 ≤ r) (hr : r ≤ 57 / 100) (ht : 19 ≤ t) :
    attenuated r t < 3 / 100 := by
  have h1 : attenuated r t ≤ attenuated (57 / 100) 19 :=
    (attenuated_interval (rlo := 0) (rhi := 57 / 100) (r := r)
      (tlo := 19) (thi := t) (t := t)
      (by grind) (by grind) ⟨hr0, hr⟩ ⟨ht, by grind⟩).2
  have hval : attenuated (57 / 100) 19 = 57 / 2000 := by
    unfold attenuated; grind
  grind

/-- Headline main: falsification thresholds. Reflection
outside the two-to-four band forces ratio outside
`[51 / 49, 13 / 12]` and conversely; load at most ten cannot
reach three percent from the declared box and load at least
nineteen overshoots; a band holding both three percent and
the declared proxy is wider than ninety-two points. Each is
a no-refit failure condition for the conditional claim. -/
theorem falsification_thresholds {z r t lo hi : Rat}
    (hz : 0 < z) (hzlo : 43 < z) (hzhi : z < 44)
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100)
    (ht : 0 ≤ t)
    (hband1 : InInterval lo hi (3 / 100))
    (hband2 : InInterval lo hi (rSharp z)) :
    ((rSharp z < 2 / 100 ∨ 4 / 100 < rSharp z)
        ↔ (z < 51 / 49 ∨ 13 / 12 < z))
      ∧ (t ≤ 10 → 3 / 100 < attenuated r t)
      ∧ (19 ≤ t → attenuated r t < 3 / 100)
      ∧ 92 / 100 < bandWidth lo hi := by
  refine ⟨⟨measured_outside_band_ratio_outside hz,
    ratio_outside_band_measured_outside hz⟩, ?_, ?_, ?_⟩
  · intro ht10
    exact load_at_most_ten_cannot_reach_three_percent hr1 ht ht10
  · intro ht19
    exact load_at_least_nineteen_overshoots (by grind) hr2 ht19
  · exact band_containing_proxy_and_three_percent_wide
      hzlo hzhi hband1 hband2

/-! ## Readout exclusion and combined intervals -/

/-- A mass-per-girth-cubed readout outside the declared carbon
density range, at declared positive shape constants, excludes
every density in the declared interval. Composition claims
fail through the readout, not through girth alone. -/
theorem readout_outside_excludes_declared_density
    {d k c r : Rat}
    (hk : 0 < k) (hc : 0 < c) (hr : r ≠ 0)
    (h : massOf d k r / (girthOf c r) ^ 3
        < densityAmorphous * k / c ^ 3
      ∨ densityDiamond * k / c ^ 3
        < massOf d k r / (girthOf c r) ^ 3) :
    d < densityAmorphous ∨ densityDiamond < d := by
  rw [mass_per_girth_cube (by grind) hr] at h
  have hfactor : 0 < k / c ^ 3 :=
    div_pos_of hk (cube_pos hc)
  cases h with
  | inl hlt =>
    left
    by_cases hd : d < densityAmorphous
    · exact hd
    · exfalso
      have hle : densityAmorphous * k / c ^ 3
          ≤ d * k / c ^ 3 := by
        apply div_le_div_of_cross (cube_pos hc) (cube_pos hc)
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (by grind : densityAmorphous ≤ d)
          (by grind : (0 : Rat) ≤ k)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1
          (cube_nonneg (by grind : (0 : Rat) ≤ c))
        grind
      grind
  | inr hgt =>
    right
    by_cases hd : densityDiamond < d
    · exact hd
    · exfalso
      have hle : d * k / c ^ 3
          ≤ densityDiamond * k / c ^ 3 := by
        apply div_le_div_of_cross (cube_pos hc) (cube_pos hc)
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (by grind : d ≤ densityDiamond)
          (by grind : (0 : Rat) ≤ k)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1
          (cube_nonneg (by grind : (0 : Rat) ≤ c))
        grind
      grind

/-- Combined interval propagation: density interval and radius
interval together bound mass by the corner readings. No
independence or distribution inside the box is claimed. -/
theorem mass_interval_density_radius_box
    {k dlo dhi d rlo rhi r : Rat}
    (hk : 0 ≤ k) (hdlo : 0 ≤ dlo) (hrlo : 0 ≤ rlo)
    (hd : InInterval dlo dhi d)
    (hr : InInterval rlo rhi r) :
    InInterval (massOf dlo k rlo) (massOf dhi k rhi)
      (massOf d k r) := by
  unfold InInterval at hd hr ⊢
  constructor
  · have h1 : massOf dlo k rlo ≤ massOf d k rlo :=
      massOf_mono_density hk hrlo hd.1
    have h2 : massOf d k rlo ≤ massOf d k r :=
      massOf_mono_radius (by grind) hk hrlo hr.1
    grind
  · have h1 : massOf d k r ≤ massOf d k rhi :=
      massOf_mono_radius (by grind) hk (by grind) hr.2
    have h2 : massOf d k rhi ≤ massOf dhi k rhi :=
      massOf_mono_density hk (by grind) hd.2
    grind

/-! ## Capstone fence -/

/-- Headline main: the capstone fence. Declared densities
spread by `351 / 200`; girth alone and mass alone do not
identify each other; three percent is exactly ratio
`103 / 97`, a condition on the unknown outside medium; the
declared proxy reflects above ninety-five percent; load to
three percent from the declared box lies in `[11, 18]`;
self-similar rescaling leaves reflection unchanged while
wavelength stays free. Candidate only, composition declared
not derived, scale missing, three percent conditional. -/
theorem carbon_capstone_fence {k c r z t refl w lam lam' : Rat}
    (hk : 0 < k) (hc : 0 < c) (hr : 0 < r)
    (hzlo : 43 < z) (hzhi : z < 44)
    (ht : 0 ≤ t) (hrefl : 0 < refl)
    (hw : 0 < w) (hlam : 0 < lam) (hlam' : 0 < lam')
    (hll : lam < lam') :
    densityDiamond / densityAmorphous = 351 / 200
      ∧ (¬ ∃ f : Rat → Rat, ∀ d r' : Rat,
          f (girthOf c r') = massOf d k r')
      ∧ (¬ ∃ f : Rat → Rat, ∀ d r' : Rat,
          f (massOf d k r') = girthOf c r')
      ∧ (∀ z' : Rat, 0 < z' →
          (rSharp z' = 3 / 100 ↔ z' = 103 / 97))
      ∧ 95 / 100 < rSharp z
      ∧ (∀ r' : Rat, 36 / 100 ≤ r' → r' ≤ 57 / 100 →
          attenuated r' t = 3 / 100 → 11 ≤ t ∧ t ≤ 18)
      ∧ attenuatedKw refl (kwOf c w lam)
          < attenuatedKw refl (kwOf c w lam')
      ∧ girthOf c (2 * r) = 2 * girthOf c r
      ∧ massOf densityGraphite k (2 * r)
          = 8 * massOf densityGraphite k r := by
  have hgirth := girth_alone_cannot_fix_mass (k := k) (c := c) hk hr
  have hmass := mass_alone_cannot_fix_girth (k := k) (c := c)
    (by grind) (by grind)
  have hproxy := proxy_far_above_three_percent hzlo hzhi
  have hlambda := wavelength_not_fixed_by_anchor
    (d := densityGraphite) (k := k) (c := c) (r := r)
    (w := w) (lam := lam) (lam' := lam') (refl := refl)
    hc hw hlam hlam' hll hrefl
  have hdouble := replication_doubling
    (d := densityGraphite) (k := k) (c := c) (r := r)
    (a := 1) (by grind)
  refine ⟨density_spread_diamond_amorphous.1, hgirth.2.2,
    hmass.2.2, fun z' hz' => three_percent_iff hz',
    hproxy.1, ?_, hlambda.2.2, hdouble.1, hdouble.2.2.2.1⟩
  intro r' hr1 hr2 hEq
  have hload := load_to_three_percent_box hr1 hr2 ht hEq
  exact ⟨hload.1, hload.2.1⟩

end

end LeanPool.CarbonAnchor
