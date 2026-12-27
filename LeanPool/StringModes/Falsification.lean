/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StringModes.Spectrum
public import LeanPool.StringModes.Tension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Falsification bands for the declared mode model

Declared model only. Each result is a conditional: IF a measured
ratio fell in a stated band, THEN a stated declared law would be
excluded. No measurement is asserted and no band is claimed to be
realized. The bands are exact rationals:

* second-to-first frequency ratio: phononic predicts exactly
  `2`, free-particle predicts exactly `4`; the bands
  `|r - 2| < 1` and `|r - 4| < 1` are disjoint, and a ratio in
  the first band excludes the free-particle law and conversely;
* mass-squared tower: three consecutive levels matching the
  string comparison law exclude the phononic law
  (`three_point_discrimination`, restated as a band corollary);
* tension constancy below 1% across a density contrast above 1%
  excludes the declared tension identification;
* equal gaps at different declared lengths exclude the declared
  gap law, since gap determines length uniquely.

These are the paper's falsification criteria with the arithmetic
made exact and every input declared.
-/

namespace LeanPool.StringModes

public section

/-- Ratio bands around the phononic prediction `2` and the
free-particle prediction `4` are disjoint. -/
theorem ratio_bands_disjoint {r : Rat}
    (h2 : |r - 2| < 1) (h4 : |r - 4| < 1) : False := by
  rw [abs_lt] at h2 h4
  linarith [h2.1, h2.2, h4.1, h4.2]

theorem phononic_ratio_in_band {w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) :
    |modeFreq w c L 2 / modeFreq w c L 1 - 2| < 1 := by
  rw [modeFreq_two_ratio hw hc hL]
  norm_num

theorem free_ratio_in_band {a L : Rat} (ha : 0 < a)
    (hL : 0 < L) :
    |freeFreq a L 2 / freeFreq a L 1 - 4| < 1 := by
  rw [freeFreq_two_ratio ha hL]
  norm_num

/-- A measured second-to-first ratio within `1` of `2` excludes
the declared free-particle law for that system, whose ratio is
exactly `4`. Conditional only; no measurement asserted. -/
theorem ratio_band_excludes_free {a L r : Rat} (ha : 0 < a)
    (hL : 0 < L) (hr : r = freeFreq a L 2 / freeFreq a L 1)
    (hband : |r - 2| < 1) : False := by
  rw [hr, freeFreq_two_ratio ha hL] at hband
  norm_num at hband

theorem ratio_band_excludes_phononic {w c L r : Rat}
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L)
    (hr : r = modeFreq w c L 2 / modeFreq w c L 1)
    (hband : |r - 4| < 1) : False := by
  rw [hr, modeFreq_two_ratio hw hc hL] at hband
  norm_num at hband

/-- Tighter band: ratio within `1 / 2` of `2` also excludes the
string-comparison mass ratio prediction in squared form: the
declared string law gives mass-squared ratio
`(2 - 1) / (3 - 1) = 1 / 2` between levels 2 and 3, while the
phononic law gives `(2 / 3)^2 = 4 / 9`; the exact gap between
the predictions is `1 / 18`. -/
theorem squared_ratio_prediction_gap :
    (1 : Rat) / 2 - 4 / 9 = 1 / 18 := by norm_num

theorem phononic_massSq_ratio_2_3 {h w c L : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) :
    (modeMass h w c L 2 * modeMass h w c L 2)
      / (modeMass h w c L 3 * modeMass h w c L 3)
      = 4 / 9 := by
  rw [modeMass_linear hc, modeMass_linear hc]
  have hne : h * w / (c * L) ≠ 0 :=
    div_ne_zero (mul_ne_zero (ne_of_gt hh) (ne_of_gt hw))
      (mul_ne_zero (ne_of_gt hc) (ne_of_gt hL))
  field_simp
  ring

theorem string_massSq_ratio_2_3 {s : Rat} (hs : 0 < s) :
    stringMassSq s 2 / stringMassSq s 3 = 1 / 2 := by
  unfold stringMassSq
  field_simp
  ring

/-- Squared-ratio discrimination band: a measured squared ratio
within `1 / 36` of `4 / 9` cannot equal the string prediction
`1 / 2`, since the predictions differ by `1 / 18`. -/
theorem squared_ratio_band_excludes_string {r : Rat}
    (hband : |r - 4 / 9| < 1 / 36) : r ≠ 1 / 2 := by
  intro hr
  rw [hr] at hband
  norm_num at hband

theorem squared_ratio_band_excludes_phononic {r : Rat}
    (hband : |r - 1 / 2| < 1 / 36) : r ≠ 4 / 9 := by
  intro hr
  rw [hr] at hband
  norm_num at hband

/-- Tension falsification band, packaged: density contrast at
least `101 / 100` together with tension ratio below `101 / 100`
is impossible under the declared identification. -/
theorem tension_falsification_band {rho₁ rho₂ c : Rat}
    (hr : 0 < rho₁) (hc : 0 < c)
    (hcontrast : 101 / 100 ≤ rho₂ / rho₁)
    (hconst : tension rho₂ c / tension rho₁ c < 101 / 100) :
    False :=
  tension_constancy_obstruction hr hc hcontrast hconst

/-- Length falsification: equal declared gaps at two lengths
force the lengths equal. A universal gap across systems of
different declared length would falsify the declared gap law. -/
theorem universal_gap_forces_equal_length {w c L₁ L₂ : Rat}
    (hw : 0 < w) (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (h : gap w c L₁ = gap w c L₂) : L₁ = L₂ :=
  (gap_eq_iff_length_eq hw hc h₁ h₂).mp h

theorem gap_ratio_eq_length_ratio_inv {w c L₁ L₂ : Rat}
    (hw : 0 < w) (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    gap w c L₂ / gap w c L₁ = L₁ / L₂ := by
  unfold gap; field_simp

/-- Combined discriminator: the three declared laws give three
pairwise-separated exact predictions for the second-to-first
squared-frequency ratio: phononic `4`, free-particle `16`, and
the string comparison mass-squared levels `2` to `3` ratio `2`
(inverted). Any one exact measurement value can match at most
one of them. -/
theorem combined_discriminator {r : Rat}
    (h : (r = 4 ∧ r = 16) ∨ (r = 4 ∧ r = 2)
      ∨ (r = 16 ∧ r = 2)) : False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1] at h2 <;> norm_num at h2

theorem phononic_squared_freq_ratio {w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) :
    (modeFreq w c L 2 / modeFreq w c L 1)
      * (modeFreq w c L 2 / modeFreq w c L 1) = 4 := by
  rw [modeFreq_two_ratio hw hc hL]; norm_num

theorem free_squared_freq_ratio {a L : Rat} (ha : 0 < a)
    (hL : 0 < L) :
    (freeFreq a L 2 / freeFreq a L 1)
      * (freeFreq a L 2 / freeFreq a L 1) = 16 := by
  rw [freeFreq_two_ratio ha hL]; norm_num

/-- Tower falsification corollary: matching the string
comparison law at levels `n, n+1, n+2` excludes every declared
phononic coefficient choice at those levels. -/
theorem tower_match_excludes_phononic {h w c L s n : Rat}
    (hh : 0 < h) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L)
    (e₀ : modeMass h w c L n * modeMass h w c L n
      = stringMassSq s n)
    (e₁ : modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      = stringMassSq s (n + 1))
    (e₂ : modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
      = stringMassSq s (n + 2)) : False :=
  three_point_discrimination hh hw hc hL e₀ e₁ e₂

end

end LeanPool.StringModes
