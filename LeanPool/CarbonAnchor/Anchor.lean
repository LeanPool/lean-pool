/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.CarbonAnchor.Replication

/-!
# Carbon anchor: conditional ruler and non-identifiability

Candidate model only. Claims only what is proved here.

This module is the honest centre of the project. With density
and shape declared, mass determines radius and girth uniquely,
and equal mass is characterised exactly by density ratio
against inverse cube of radius ratio. Without the density
declaration, neither direction is identifiable: the same girth
carries masses differing by the diamond-to-amorphous factor
`351 / 200`, and the same mass carries different girths. Those
failures are stated as decoder-impossibility theorems, so no
function of girth alone recovers mass and no function of mass
alone recovers girth. The carbon anchor is therefore a ruler
exactly to the extent composition is declared; it does not
derive composition, it does not fix the outside medium, it
does not fix the carrier wavelength, and it does not yield a
three-percent reflection. Declared Earth-scale radii are
checked for mutual consistency as rounded inputs, nothing more.

The C19 lattice context for the wider programme is Greg D.
Partin's work, with full credit to Greg D. Partin. No C19
result is used or restated here.
-/

namespace LeanPool.CarbonAnchor

public section

/-! ## Equal-mass characterisation -/

theorem massOf_eq_iff {d d' k r r' : Rat} (hk : k ≠ 0) :
    massOf d k r = massOf d' k r' ↔ d * r ^ 3 = d' * r' ^ 3 := by
  unfold massOf volumeOf
  constructor <;> intro h <;> grind

/-- Equal mass at equal shape, in ratio form: density ratio is
the inverse cube of radius ratio. Every term must be declared
or measured; the identity alone supplies none of them. -/
theorem massOf_eq_iff_density_ratio
    {d d' k r r' : Rat}
    (hk : k ≠ 0) (hd' : d' ≠ 0) (hr : r ≠ 0) :
    massOf d k r = massOf d' k r' ↔ d / d' = (r' / r) ^ 3 := by
  rw [massOf_eq_iff hk]
  constructor <;> intro h <;> grind

theorem massOf_eq_iff_radius_cube_ratio
    {d d' k r r' : Rat}
    (hk : k ≠ 0) (hd : d ≠ 0) (hr' : r' ≠ 0) :
    massOf d k r = massOf d' k r' ↔ (r / r') ^ 3 = d' / d := by
  rw [massOf_eq_iff hk]
  constructor <;> intro h <;> grind

/-- Headline main: the anchor characterisation. Equal mass iff
density times radius cubed matches, iff density ratio is the
inverse cube of radius ratio. Conditional on declared shape
throughout. -/
theorem anchor_equal_mass_characterization
    {d d' k r r' : Rat}
    (hk : k ≠ 0) (hd' : d' ≠ 0) (hr : r ≠ 0) :
    (massOf d k r = massOf d' k r' ↔ d * r ^ 3 = d' * r' ^ 3)
      ∧ (massOf d k r = massOf d' k r' ↔ d / d' = (r' / r) ^ 3) := by
  exact ⟨massOf_eq_iff hk,
    massOf_eq_iff_density_ratio hk hd' hr⟩

/-! ## Uniqueness once density is declared -/

theorem radius_unique_of_mass_density_shape
    {d k r r' : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0)
    (h : massOf d k r = massOf d k r') :
    r = r' := by
  rw [massOf_eq_iff hk] at h
  have hcube : r ^ 3 = r' ^ 3 := by grind
  exact cube_injective hcube

theorem girth_unique_of_mass_density_shape
    {d k c r r' : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0)
    (h : massOf d k r = massOf d k r') :
    girthOf c r = girthOf c r' := by
  have hr : r = r' := radius_unique_of_mass_density_shape hd hk h
  rw [hr]

theorem density_unique_of_mass_shape_radius
    {d d' k r : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0)
    (h : massOf d k r = massOf d' k r) :
    d = d' := by
  rw [massOf_eq_iff hk] at h
  grind

/-- Headline main: with density and shape declared, mass fixes
radius and girth; with shape and radius declared, mass fixes
density. Uniqueness is bought by the declarations, each one
named. -/
theorem anchor_conditional_uniqueness
    {d d' k c r r' : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0)
    (h : massOf d k r = massOf d k r')
    (h' : massOf d k r = massOf d' k r) :
    r = r' ∧ girthOf c r = girthOf c r' ∧ d = d' := by
  exact ⟨radius_unique_of_mass_density_shape hd hk h,
    girth_unique_of_mass_density_shape hd hk h,
    density_unique_of_mass_shape_radius hk hr h'⟩

/-! ## Non-identifiability without the declaration -/

/-- Same girth, declared carbon densities: masses differ by
exactly `351 / 200`. Girth alone cannot fix mass; the missing
input is composition. -/
theorem same_girth_carbon_mass_ratio {k c r : Rat}
    (hk : 0 < k) (hr : 0 < r) :
    girthOf c r = girthOf c r
      ∧ massOf densityDiamond k r
          / massOf densityAmorphous k r = 351 / 200
      ∧ massOf densityGraphite k r
          / massOf densityAmorphous k r = 113 / 100
      ∧ massOf densityAmorphous k r
          < massOf densityDiamond k r := by
  have hpos : 0 < k * r ^ 3 := Rat.mul_pos hk (cube_pos hr)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold massOf volumeOf densityDiamond densityAmorphous
    grind
  · unfold massOf volumeOf densityGraphite densityAmorphous
    grind
  · exact massOf_strictMono_density hk hr
      (by
        have h := density_order
        grind)

/-- No decoder recovers mass from girth alone across declared
carbon densities: one girth value would have to return two
different masses. This is the formal content of "girth alone
cannot fix mass". -/
theorem no_mass_decoder_of_girth {k c : Rat} (_hk : k ≠ 0) :
    ¬ ∃ f : Rat → Rat, ∀ d r : Rat,
      f (girthOf c r) = massOf d k r := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf densityAmorphous 1
  have h2 := hf densityDiamond 1
  rw [h1] at h2
  unfold massOf volumeOf densityAmorphous densityDiamond at h2
  grind

/-- No decoder recovers girth from mass alone across densities:
equal masses at densities `1` and `8` carry girths `2 * c` and
`c`. Mass alone cannot fix girth; composition is the missing
input, exactly as in the carbon readings. -/
theorem no_girth_decoder_of_mass {k c : Rat}
    (_hk : k ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ f : Rat → Rat, ∀ d r : Rat,
      f (massOf d k r) = girthOf c r := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 2
  have h2 := hf 8 1
  have hmass : massOf 1 k 2 = massOf 8 k 1 := by
    unfold massOf volumeOf; grind
  rw [hmass] at h1
  rw [h1] at h2
  unfold girthOf at h2
  grind

/-- Headline main: girth alone cannot fix mass, with the exact
declared-carbon spread and the decoder impossibility. The
anchor works only once density is declared. -/
theorem girth_alone_cannot_fix_mass {k c r : Rat}
    (hk : 0 < k) (hr : 0 < r) :
    massOf densityDiamond k r
        / massOf densityAmorphous k r = 351 / 200
      ∧ 7 / 4 < massOf densityDiamond k r
          / massOf densityAmorphous k r
      ∧ ¬ ∃ f : Rat → Rat, ∀ d r' : Rat,
          f (girthOf c r') = massOf d k r' := by
  have h := same_girth_carbon_mass_ratio (k := k) (c := c) hk hr
  refine ⟨h.2.1, ?_, no_mass_decoder_of_girth (by grind)⟩
  rw [h.2.1]; grind

/-- Headline main: mass alone cannot fix girth. Equal-mass
witnesses at different densities carry different girths, and
no decoder from mass to girth exists across densities. -/
theorem mass_alone_cannot_fix_girth {k c : Rat}
    (hk : k ≠ 0) (hc : c ≠ 0) :
    massOf 1 k 2 = massOf 8 k 1
      ∧ girthOf c 2 ≠ girthOf c 1
      ∧ ¬ ∃ f : Rat → Rat, ∀ d r : Rat,
          f (massOf d k r) = girthOf c r := by
  refine ⟨?_, ?_, no_girth_decoder_of_mass hk hc⟩
  · unfold massOf volumeOf; grind
  · unfold girthOf; grind

/-! ## Density interval propagation to radius and girth -/

/-- Fixed mass and shape, density in a positive interval: the
radius cube lies in the inverted interval. This is the exact
price of composition uncertainty, with no linearisation. -/
theorem radius_cube_interval_of_density_interval
    {m k r lo hi d : Rat}
    (hm : 0 < m) (hk : 0 < k) (hlo : 0 < lo)
    (hd : InInterval lo hi d)
    (h : massOf d k r = m) :
    InInterval (m / (k * hi)) (m / (k * lo)) (r ^ 3) := by
  unfold InInterval at hd ⊢
  have hdpos : 0 < d := by grind
  have hhi : 0 < hi := by grind
  have hr3 : r ^ 3 = m / (k * d) := by
    unfold massOf volumeOf at h
    grind
  rw [hr3]
  constructor
  · exact div_le_div_of_cross (Rat.mul_pos hk hhi)
      (Rat.mul_pos hk hdpos) (by
        have h1 := Rat.mul_le_mul_of_nonneg_left hd.2
          (by grind : (0 : Rat) ≤ k)
        have h2 := Rat.mul_le_mul_of_nonneg_left h1
          (by grind : (0 : Rat) ≤ m)
        grind)
  · exact div_le_div_of_cross (Rat.mul_pos hk hdpos)
      (Rat.mul_pos hk hlo) (by
        have h1 := Rat.mul_le_mul_of_nonneg_left hd.1
          (by grind : (0 : Rat) ≤ k)
        have h2 := Rat.mul_le_mul_of_nonneg_left h1
          (by grind : (0 : Rat) ≤ m)
        grind)

/-- The declared carbon density interval `[2000, 3510]` at fixed
mass and shape: radius-cube endpoints differ by exactly
`351 / 200`, so girth-cube uncertainty is the full composition
spread. Declaring a single density is what removes it. -/
theorem carbon_density_interval_radius_cube
    {m k r d : Rat}
    (hm : 0 < m) (hk : 0 < k)
    (hd : InInterval densityAmorphous densityDiamond d)
    (h : massOf d k r = m) :
    InInterval (m / (k * densityDiamond))
        (m / (k * densityAmorphous)) (r ^ 3)
      ∧ (m / (k * densityAmorphous))
          / (m / (k * densityDiamond)) = 351 / 200 := by
  constructor
  · exact radius_cube_interval_of_density_interval hm hk
      density_positive.1 hd h
  · unfold densityAmorphous densityDiamond
    grind

/-- Headline main: density-interval propagation, general and
declared-carbon forms, with the exact endpoint ratio. -/
theorem density_interval_radius_bounds
    {m k r d : Rat}
    (hm : 0 < m) (hk : 0 < k)
    (hd : InInterval densityAmorphous densityDiamond d)
    (h : massOf d k r = m) :
    InInterval (m / (k * densityDiamond))
        (m / (k * densityAmorphous)) (r ^ 3)
      ∧ (m / (k * densityAmorphous))
          / (m / (k * densityDiamond)) = 351 / 200
      ∧ 7 / 4 < (m / (k * densityAmorphous))
          / (m / (k * densityDiamond)) := by
  have hmain := carbon_density_interval_radius_cube hm hk hd h
  refine ⟨hmain.1, hmain.2, ?_⟩
  rw [hmain.2]; grind

/-- Girth-cube interval from the same density interval: girth
uncertainty cubed is composition uncertainty, at declared
shape constants. -/
theorem girth_cube_interval_of_density_interval
    {m k c r d : Rat}
    (hm : 0 < m) (hk : 0 < k) (hc : 0 < c)
    (hd : InInterval densityAmorphous densityDiamond d)
    (h : massOf d k r = m) :
    InInterval (c ^ 3 * (m / (k * densityDiamond)))
        (c ^ 3 * (m / (k * densityAmorphous)))
        ((girthOf c r) ^ 3) := by
  have hmain := carbon_density_interval_radius_cube hm hk hd h
  unfold InInterval at hmain ⊢
  have hc3 : 0 ≤ c ^ 3 := cube_nonneg (by grind)
  constructor
  · have h1 := Rat.mul_le_mul_of_nonneg_left hmain.1.1 hc3
    unfold girthOf
    grind
  · have h2 := Rat.mul_le_mul_of_nonneg_left hmain.1.2 hc3
    unfold girthOf
    grind

/-! ## Declared Earth radii: order, ratios, consistency -/

theorem declared_radius_order :
    radiusDiamondKm < radiusGraphiteKm
      ∧ radiusGraphiteKm < radiusAmorphousKm := by
  unfold radiusDiamondKm radiusGraphiteKm radiusAmorphousKm
  constructor <;> grind

theorem declared_radius_ratios :
    82 / 100 < radiusDiamondKm / radiusAmorphousKm
      ∧ radiusDiamondKm / radiusAmorphousKm < 84 / 100
      ∧ 95 / 100 < radiusGraphiteKm / radiusAmorphousKm
      ∧ radiusGraphiteKm / radiusAmorphousKm < 97 / 100 := by
  unfold radiusDiamondKm radiusGraphiteKm radiusAmorphousKm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The declared radii are mutually consistent as Earth-mass
readings: density times radius cubed agrees across the three
declared densities to within one part in a thousand. This
checks the rounded gate inputs against each other; it does
not derive them, and the shape constant cancels. -/
theorem declared_radius_cube_consistency :
    densityAmorphous * radiusAmorphousKm ^ 3
        < densityDiamond * radiusDiamondKm ^ 3
      ∧ densityDiamond * radiusDiamondKm ^ 3
          < densityGraphite * radiusGraphiteKm ^ 3
      ∧ densityGraphite * radiusGraphiteKm ^ 3
          < densityAmorphous * radiusAmorphousKm ^ 3
            * (1001 / 1000)
      ∧ densityAmorphous * radiusAmorphousKm ^ 3
          < densityGraphite * radiusGraphiteKm ^ 3 := by
  unfold densityAmorphous densityGraphite densityDiamond
    radiusAmorphousKm radiusGraphiteKm radiusDiamondKm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Cube of the declared diamond-to-amorphous radius ratio
sits at the inverse density ratio, inside explicit brackets:
the radius readings encode the declared densities, as they
must if they came from one mass. -/
theorem declared_radius_cube_ratio_bracket :
    56 / 100 < (radiusDiamondKm / radiusAmorphousKm) ^ 3
      ∧ (radiusDiamondKm / radiusAmorphousKm) ^ 3 < 58 / 100
      ∧ 56 / 100 < densityAmorphous / densityDiamond
      ∧ densityAmorphous / densityDiamond < 58 / 100
      ∧ absRat ((radiusDiamondKm / radiusAmorphousKm) ^ 3
          - densityAmorphous / densityDiamond) < 1 / 1000 := by
  unfold radiusDiamondKm radiusAmorphousKm
    densityAmorphous densityDiamond
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · grind
  · rw [absRat_lt_iff]
    constructor <;> grind

/-- Headline main: declared Earth readings are ordered by
density, mutually consistent to one part in a thousand in
density-times-radius-cubed, and their cube ratio brackets the
inverse density ratio. Rounded declared inputs only. -/
theorem declared_earth_readings_consistent :
    radiusDiamondKm < radiusGraphiteKm
      ∧ radiusGraphiteKm < radiusAmorphousKm
      ∧ densityGraphite * radiusGraphiteKm ^ 3
          < densityAmorphous * radiusAmorphousKm ^ 3
            * (1001 / 1000)
      ∧ absRat ((radiusDiamondKm / radiusAmorphousKm) ^ 3
          - densityAmorphous / densityDiamond) < 1 / 1000
      ∧ 82 / 100 < radiusDiamondKm / radiusAmorphousKm
      ∧ radiusDiamondKm / radiusAmorphousKm < 84 / 100 := by
  exact ⟨declared_radius_order.1, declared_radius_order.2,
    declared_radius_cube_consistency.2.2.1,
    declared_radius_cube_ratio_bracket.2.2.2.2,
    declared_radius_ratios.1, declared_radius_ratios.2.1⟩

/-! ## Anchor readings at fixed count -/

/-- At fixed atom count and atom mass, switching the declared
density from amorphous to diamond at fixed radius multiplies
mass by `351 / 200`; holding mass fixed instead moves the
radius cube by the inverse factor. The two readings are the
same declaration change seen from two sides. -/
theorem density_switch_readings {k r : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) :
    massOf densityDiamond k r
        = (351 / 200) * massOf densityAmorphous k r
      ∧ ∀ r' : Rat, massOf densityDiamond k r'
            = massOf densityAmorphous k r →
          (r' / r) ^ 3 = 200 / 351 := by
  constructor
  · unfold massOf volumeOf densityDiamond densityAmorphous
    grind
  · intro r' h
    have hiff := massOf_eq_iff_radius_cube_ratio
      (d := densityDiamond) (d' := densityAmorphous) (r := r') (r' := r)
      hk (by unfold densityDiamond; grind) hr
    have h2 := hiff.mp h
    unfold densityDiamond densityAmorphous at h2
    grind


end

end LeanPool.CarbonAnchor
