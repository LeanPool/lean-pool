/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.CarbonAnchor.Basic

/-!
# Carbon anchor: replication scaling laws

Candidate model only. Claims only what is proved here.

Replication is the exact part of the carbon anchor: rescale the
radius by a factor `s` at declared density and declared shape,
and girth scales by `s`, area proxy by `s ^ 2`, volume proxy,
mass, and atom count by `s ^ 3`, while density is unchanged.
Doubling the radius doubles the girth and multiplies mass and
atom count by eight; halving divides mass by eight. These are
identities about the declared model, not measurements of any
body, and they say nothing about composition: the same scaling
holds at amorphous, graphite, and diamond density, which is
exactly why density must be declared before mass can be read
off a girth (see `Anchor`). Replication also does not fix the
carrier wavelength or any reflection coefficient; a replicated
body at a different wavelength is a different boundary problem
(see `Impedance`). The three-percent figure is not touched
here and does not follow from replication.

The C19 lattice context for the wider programme is Greg D.
Partin's work, with full credit to Greg D. Partin. No C19
result is used or restated here.
-/

namespace LeanPool.CarbonAnchor

public section

/-! ## Scaling each observable -/

theorem girthOf_scale (c r s : Rat) :
    girthOf c (s * r) = s * girthOf c r := by
  unfold girthOf; grind

theorem areaOf_scale (k r s : Rat) :
    areaOf k (s * r) = s ^ 2 * areaOf k r := by
  unfold areaOf; grind

theorem volumeOf_scale (k r s : Rat) :
    volumeOf k (s * r) = s ^ 3 * volumeOf k r := by
  unfold volumeOf; grind

theorem massOf_scale (d k r s : Rat) :
    massOf d k (s * r) = s ^ 3 * massOf d k r := by
  unfold massOf volumeOf; grind

theorem atoms_scale {d k r s a : Rat} (_ha : a ≠ 0) :
    atomsForMass (massOf d k (s * r)) a
      = s ^ 3 * atomsForMass (massOf d k r) a := by
  unfold atomsForMass
  rw [massOf_scale]
  grind

theorem densityOf_scale {d k r s : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    densityOf (massOf d k (s * r)) k (s * r) = d := by
  unfold densityOf massOf volumeOf
  grind

theorem densityOf_massOf {d k r : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) :
    densityOf (massOf d k r) k r = d := by
  unfold densityOf massOf volumeOf
  grind

theorem massOf_densityOf {m k r : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) :
    massOf (densityOf m k r) k r = m := by
  unfold densityOf massOf volumeOf
  grind

/-! ## Headline replication package -/

/-- Headline main: replication by any factor `s` at declared
density and shape scales girth by `s`, area by `s ^ 2`, and
volume, mass, and atom count by `s ^ 3`, with density
invariant. Declared density and shape are hypotheses of the
reading, not conclusions. -/
theorem replication_scaling {d k c r s a : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) :
    girthOf c (s * r) = s * girthOf c r
      ∧ areaOf k (s * r) = s ^ 2 * areaOf k r
      ∧ volumeOf k (s * r) = s ^ 3 * volumeOf k r
      ∧ massOf d k (s * r) = s ^ 3 * massOf d k r
      ∧ atomsForMass (massOf d k (s * r)) a
          = s ^ 3 * atomsForMass (massOf d k r) a
      ∧ densityOf (massOf d k (s * r)) k (s * r) = d := by
  exact ⟨girthOf_scale c r s, areaOf_scale k r s,
    volumeOf_scale k r s, massOf_scale d k r s,
    atoms_scale ha, densityOf_scale hk hr hs⟩

/-- Doubling, stated at the declared Earth count scale: twice
the radius, twice the girth, eight times the mass and atoms.
Exact in the declared model at any declared density. -/
theorem replication_doubling {d k c r a : Rat} (ha : a ≠ 0) :
    girthOf c (2 * r) = 2 * girthOf c r
      ∧ areaOf k (2 * r) = 4 * areaOf k r
      ∧ volumeOf k (2 * r) = 8 * volumeOf k r
      ∧ massOf d k (2 * r) = 8 * massOf d k r
      ∧ atomsForMass (massOf d k (2 * r)) a
          = 8 * atomsForMass (massOf d k r) a := by
  refine ⟨girthOf_scale c r 2, ?_, ?_, ?_, ?_⟩
  · have h := areaOf_scale k r 2; grind
  · have h := volumeOf_scale k r 2; grind
  · have h := massOf_scale d k r 2; grind
  · have h := atoms_scale (d := d) (k := k) (r := r) (s := 2) ha
    grind

theorem replication_halving {d k c r : Rat} :
    girthOf c (r / 2) = girthOf c r / 2
      ∧ massOf d k (r / 2) = massOf d k r / 8 := by
  unfold girthOf massOf volumeOf
  constructor <;> grind

/-- Composition of replications multiplies factors: the anchor
ruler is consistent under iterated rescaling. -/
theorem replication_compose {d k c r s t : Rat} :
    girthOf c (t * (s * r)) = (t * s) * girthOf c r
      ∧ massOf d k (t * (s * r)) = (t * s) ^ 3 * massOf d k r := by
  constructor
  · rw [girthOf_scale, girthOf_scale]; grind
  · rw [massOf_scale, massOf_scale]; grind

/-! ## Density invariance characterises the cube law -/

/-- If mass is scaled by `t` while radius is scaled by `s`,
density is invariant exactly when `t = s ^ 3`. Any other mass
law is a density change, not a replication. This is the fence
against reading a non-cube mass-radius relation as pure
replication at fixed composition. -/
theorem density_invariant_iff {d k r s t : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    densityOf (t * massOf d k r) k (s * r) = d ↔ t = s ^ 3 := by
  unfold densityOf massOf volumeOf
  constructor
  · intro h
    grind
  · intro h
    rw [h]
    grind

/-- Girth-cubed readout: mass per girth cubed depends only on
declared density and shape constants, never on radius. Two
bodies with the same readout may still differ in both mass and
girth; the readout is a density statement, not a size. -/
theorem mass_per_girth_cube {d k c r : Rat}
    (hc : c ≠ 0) (hr : r ≠ 0) :
    massOf d k r / (girthOf c r) ^ 3 = d * k / c ^ 3 := by
  unfold massOf volumeOf girthOf
  grind

theorem mass_per_girth_cube_scale_invariant
    {d k c r s : Rat} (hc : c ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    massOf d k (s * r) / (girthOf c (s * r)) ^ 3
      = massOf d k r / (girthOf c r) ^ 3 := by
  rw [mass_per_girth_cube hc (by grind : s * r ≠ 0),
    mass_per_girth_cube hc hr]

/-- Equal mass-per-girth-cubed at equal shape forces equal
declared density; without equal shape it does not. -/
theorem density_eq_of_readout_eq {d d' k c r r' : Rat}
    (hk : k ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (h : massOf d k r / (girthOf c r) ^ 3
      = massOf d' k r' / (girthOf c r') ^ 3) :
    d = d' := by
  rw [mass_per_girth_cube hc hr, mass_per_girth_cube hc hr'] at h
  grind

/-! ## Ratios between replicated bodies -/

theorem mass_ratio_replication {d k r s : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0) :
    massOf d k (s * r) / massOf d k r = s ^ 3 := by
  rw [massOf_scale]
  unfold massOf volumeOf
  grind

theorem girth_ratio_replication {c r s : Rat}
    (hc : c ≠ 0) (hr : r ≠ 0) :
    girthOf c (s * r) / girthOf c r = s := by
  rw [girthOf_scale]
  unfold girthOf
  grind

/-- Mass ratio is the cube of girth ratio at fixed declared
density and shape. The converse needs the density declaration:
see `Anchor` for the failure without it. -/
theorem mass_ratio_eq_girth_ratio_cube {d k c r s : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0) :
    massOf d k (s * r) / massOf d k r
      = (girthOf c (s * r) / girthOf c r) ^ 3 := by
  rw [mass_ratio_replication hd hk hr,
    girth_ratio_replication hc hr]

/-! ## Monotonicity and order under replication -/

theorem massOf_mono_radius {d k r r' : Rat}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hr : 0 ≤ r) (h : r ≤ r') :
    massOf d k r ≤ massOf d k r' := by
  unfold massOf volumeOf
  have hcube : r ^ 3 ≤ r' ^ 3 := cube_mono hr h
  have h1 : k * r ^ 3 ≤ k * r' ^ 3 :=
    Rat.mul_le_mul_of_nonneg_left hcube hk
  exact Rat.mul_le_mul_of_nonneg_left h1 hd

theorem massOf_strictMono_radius {d k r r' : Rat}
    (hd : 0 < d) (hk : 0 < k) (hr : 0 ≤ r) (h : r < r') :
    massOf d k r < massOf d k r' := by
  unfold massOf volumeOf
  have hcube : r ^ 3 < r' ^ 3 := cube_strictMono hr h
  have h1 : k * r ^ 3 < k * r' ^ 3 :=
    Rat.mul_lt_mul_of_pos_left hcube hk
  exact Rat.mul_lt_mul_of_pos_left h1 hd

theorem girthOf_mono {c r r' : Rat}
    (hc : 0 ≤ c) (h : r ≤ r') :
    girthOf c r ≤ girthOf c r' := by
  unfold girthOf
  exact Rat.mul_le_mul_of_nonneg_left h hc

theorem girthOf_strictMono {c r r' : Rat}
    (hc : 0 < c) (h : r < r') :
    girthOf c r < girthOf c r' := by
  unfold girthOf
  exact Rat.mul_lt_mul_of_pos_left h hc

theorem massOf_mono_density {d d' k r : Rat}
    (hk : 0 ≤ k) (hr : 0 ≤ r) (h : d ≤ d') :
    massOf d k r ≤ massOf d' k r := by
  unfold massOf volumeOf
  have hvol : 0 ≤ k * r ^ 3 :=
    Rat.mul_nonneg hk (cube_nonneg hr)
  exact Rat.mul_le_mul_of_nonneg_right h hvol

theorem massOf_strictMono_density {d d' k r : Rat}
    (hk : 0 < k) (hr : 0 < r) (h : d < d') :
    massOf d k r < massOf d' k r := by
  unfold massOf volumeOf
  have hvol : 0 < k * r ^ 3 := Rat.mul_pos hk (cube_pos hr)
  exact Rat.mul_lt_mul_of_pos_right h hvol

theorem massOf_pos {d k r : Rat}
    (hd : 0 < d) (hk : 0 < k) (hr : 0 < r) :
    0 < massOf d k r := by
  unfold massOf volumeOf
  exact Rat.mul_pos hd (Rat.mul_pos hk (cube_pos hr))

theorem girthOf_pos {c r : Rat} (hc : 0 < c) (hr : 0 < r) :
    0 < girthOf c r := by
  unfold girthOf
  exact Rat.mul_pos hc hr

/-! ## Interval propagation under replication -/

/-- Radius interval replicates to a mass interval through the
cube, at declared density and shape. Interval width in radius
becomes roughly triple relative width in mass; the exact
endpoints are the cubes, no linearisation is claimed. -/
theorem mass_interval_of_radius_interval
    {d k lo hi r : Rat}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hlo : 0 ≤ lo)
    (h : InInterval lo hi r) :
    InInterval (massOf d k lo) (massOf d k hi) (massOf d k r) := by
  unfold InInterval at h ⊢
  constructor
  · exact massOf_mono_radius hd hk hlo h.1
  · exact massOf_mono_radius hd hk (by grind) h.2

theorem mass_interval_of_density_interval
    {k r lo hi d : Rat}
    (hk : 0 ≤ k) (hr : 0 ≤ r)
    (h : InInterval lo hi d) :
    InInterval (massOf lo k r) (massOf hi k r) (massOf d k r) := by
  unfold InInterval at h ⊢
  exact ⟨massOf_mono_density hk hr h.1,
    massOf_mono_density hk hr h.2⟩

/-! ## Earth-scale replication readings (declared inputs) -/

/-- Eight Earth counts at twice the declared graphite radius:
the doubling law applied to the declared inputs. This is a
reading of the ruler, not a claim about any real body. -/
theorem earth_doubling_reading {k c a : Rat} (ha : a ≠ 0) :
    girthOf c (2 * radiusGraphiteKm)
        = 2 * girthOf c radiusGraphiteKm
      ∧ massOf densityGraphite k (2 * radiusGraphiteKm)
          = 8 * massOf densityGraphite k radiusGraphiteKm
      ∧ atomsForMass
            (massOf densityGraphite k (2 * radiusGraphiteKm)) a
          = 8 * atomsForMass
            (massOf densityGraphite k radiusGraphiteKm) a := by
  have h := replication_doubling (d := densityGraphite)
    (k := k) (c := c) (r := radiusGraphiteKm) ha
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Headline main: density invariance characterises the cube
law, and mass per girth cubed is a density-and-shape readout
independent of radius. Together they say replication is exact
exactly at declared composition. -/
theorem density_invariance_characterization
    {d k c r s t : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    (densityOf (t * massOf d k r) k (s * r) = d ↔ t = s ^ 3)
      ∧ massOf d k r / (girthOf c r) ^ 3 = d * k / c ^ 3
      ∧ massOf d k (s * r) / (girthOf c (s * r)) ^ 3
          = massOf d k r / (girthOf c r) ^ 3 := by
  exact ⟨density_invariant_iff hd hk hr hs,
    mass_per_girth_cube hc hr,
    mass_per_girth_cube_scale_invariant hc hr hs⟩

end

end LeanPool.CarbonAnchor
