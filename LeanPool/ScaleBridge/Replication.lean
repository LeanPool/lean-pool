/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Dimensionless

/-!
# Scale bridge — replication: mass, radius, girth

Candidate only. Claims only what is proved below.
Lean core only (`Rat`), no Mathlib.

A replicated body is described by shape constants kept
abstract — girth `c * r`, area `a * r ^ 2`, volume `v * r ^ 3`
for radius `r` — so no irrational constant such as `2 * pi`
ever enters. Mass is density times volume; atom count is mass
divided by the mass of one atom. The carbon densities
(amorphous `2000`, graphite `2260`, diamond `3510` kg/m^3) are
declared inputs from the carbon-anchor gate, not derived
values, and the Earth carbon count `3 * 10 ^ 50` is a declared
rounded input, not an exact census.

Proved: girth, area, volume, mass, and atom count scale by
the first, second, and third powers of the replication factor;
density is invariant under replication; mass per girth cubed
and mass squared per area cubed are scale invariants; at
declared density and shape, mass determines radius and girth
uniquely (cube injectivity); at fixed girth, mass ratio is
exactly density ratio, so girth alone cannot fix mass —
diamond and amorphous carbon at the same girth differ in mass
by `351 / 200`. The carbon anchor is therefore a ruler only
once composition (density) is declared. It fixes no absolute
length by itself: the same atom count at different densities
sits at different radii, proved by explicit witnesses.

Not proved: that any real planet has carbon composition, any
measured radius or mass, or a physical length scale.
-/

namespace LeanPool.ScaleBridge

public section

/-! ## Shape proxies with abstract constants -/

/-- Girth (circumference proxy) `c * r`. For a sphere
`c = 2 * pi`, kept abstract so the algebra stays rational. -/
@[expose] def girthOf (c r : Rat) : Rat := c * r

/-- Surface-area proxy `a * r ^ 2`. -/
@[expose] def areaOf (a r : Rat) : Rat := a * r ^ 2

/-- Volume proxy `v * r ^ 3`. -/
@[expose] def volumeOf (v r : Rat) : Rat := v * r ^ 3

/-- Mass at declared density `rho`: density times volume. -/
@[expose] def massOf (rho v r : Rat) : Rat := rho * volumeOf v r

/-- Atom count: mass divided by the mass of one atom. -/
@[expose] def atomCount (m mAtom : Rat) : Rat := m / mAtom

/-- Declared amorphous-carbon density, kg/m^3. Input. -/
@[expose] def amorphousDensity : Rat := 2000

/-- Declared graphite density, kg/m^3. Input. -/
@[expose] def graphiteDensity : Rat := 2260

/-- Declared diamond density, kg/m^3. Input. -/
@[expose] def diamondDensity : Rat := 3510

/-- Declared rounded Earth-mass carbon-12 atom count from the
carbon-anchor gate. Approximate input, used only
conditionally; no theorem here treats it as exact. -/
@[expose] def declaredEarthCarbonCount : Rat := 3 * 10 ^ 50

/-! ## Scaling laws for arbitrary replication factor -/

theorem girth_scaling (c s r : Rat) :
    girthOf c (s * r) = s * girthOf c r := by
  unfold girthOf
  grind

theorem area_scaling (a s r : Rat) :
    areaOf a (s * r) = s ^ 2 * areaOf a r := by
  unfold areaOf
  rw [mul_pow_rat]
  grind

theorem volume_scaling (v s r : Rat) :
    volumeOf v (s * r) = s ^ 3 * volumeOf v r := by
  unfold volumeOf
  rw [mul_pow_rat]
  grind

/-- Mass scales with the cube of the replication factor at
fixed declared density and shape. -/
theorem mass_scaling (rho v s r : Rat) :
    massOf rho v (s * r) = s ^ 3 * massOf rho v r := by
  unfold massOf
  rw [volume_scaling]
  grind

/-- Atom count scales with the cube as well: the carbon ruler
counts volume, in units of one atom. -/
theorem atomCount_scaling {mAtom : Rat} (_hm : mAtom ≠ 0)
    (rho v s r : Rat) :
    atomCount (massOf rho v (s * r)) mAtom
      = s ^ 3 * atomCount (massOf rho v r) mAtom := by
  unfold atomCount
  rw [mass_scaling]
  grind

/-- Doubling, stated once as the conjunction the gate checks:
girth doubles, area quadruples, mass and atom count go up
eightfold. -/
theorem replication_doubling {mAtom : Rat} (hm : mAtom ≠ 0)
    (c a rho v r : Rat) :
    girthOf c (2 * r) = 2 * girthOf c r
      ∧ areaOf a (2 * r) = 4 * areaOf a r
      ∧ massOf rho v (2 * r) = 8 * massOf rho v r
      ∧ atomCount (massOf rho v (2 * r)) mAtom
          = 8 * atomCount (massOf rho v r) mAtom := by
  refine ⟨girth_scaling c 2 r, ?_, ?_, ?_⟩
  · have h := area_scaling a 2 r
    grind
  · have h := mass_scaling rho v 2 r
    grind
  · have h := atomCount_scaling hm rho v 2 r
    grind

/-- Replication composes multiplicatively and inverts: scale
by `s` then by `t` is scale by `s * t`, for mass. -/
theorem mass_scaling_compose (rho v s t r : Rat) :
    massOf rho v (s * (t * r)) = (s * t) ^ 3 * massOf rho v r := by
  rw [scale_compose, mass_scaling]

theorem mass_scaling_inverse {s : Rat} (hs : s ≠ 0) (rho v r : Rat) :
    massOf rho v ((1 / s) * (s * r)) = massOf rho v r := by
  rw [scale_inverse hs]

/-! ## Invariants of replication -/

/-- Density read back from mass and volume is the declared
density, at every radius: replication does not move density. -/
theorem density_readback {rho v r : Rat} (hv : v ≠ 0) (hr : r ≠ 0) :
    massOf rho v r / volumeOf v r = rho := by
  unfold massOf volumeOf
  grind

/-- Mass per girth cubed depends only on density and shape
constants, not on radius. It is a dimensionless-style
invariant of the replication family: measuring it cannot
recover the radius. -/
theorem mass_per_girth_cube {rho v c r : Rat}
    (hc : c ≠ 0) (hr : r ≠ 0) :
    massOf rho v r / (girthOf c r) ^ 3 = rho * v / c ^ 3 := by
  unfold massOf volumeOf girthOf
  rw [mul_pow_rat]
  grind

/-- Mass squared per area cubed is likewise radius-free. -/
theorem mass_sq_per_area_cube {rho v a r : Rat}
    (ha : a ≠ 0) (hr : r ≠ 0) :
    (massOf rho v r) ^ 2 / (areaOf a r) ^ 3
      = (rho * v) ^ 2 / a ^ 3 := by
  unfold massOf volumeOf areaOf
  rw [mul_pow_rat, mul_pow_rat, mul_pow_rat]
  grind

/-- Area per volume falls like one over radius: the one
common ratio that does see the scale, inversely. Scaling the
radius by `s` divides it by `s`. -/
theorem area_per_volume {a v r : Rat} (hv : v ≠ 0) (hr : r ≠ 0) :
    areaOf a r / volumeOf v r = (a / v) * (1 / r) := by
  unfold areaOf volumeOf
  grind

theorem area_per_volume_scaling {a v s r : Rat}
    (hv : v ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0) :
    areaOf a (s * r) / volumeOf v (s * r)
      = (1 / s) * (areaOf a r / volumeOf v r) := by
  rw [area_per_volume hv (by grind), area_per_volume hv hr]
  grind

/-! ## Uniqueness at declared density; degeneracy without it -/

/-- At declared density and shape, mass determines radius
uniquely. This is the conditional half of the carbon anchor:
declare the composition and the ruler is exact. -/
theorem radius_unique_of_mass {rho v r₁ r₂ : Rat}
    (hrho : rho ≠ 0) (hv : v ≠ 0)
    (h : massOf rho v r₁ = massOf rho v r₂) :
    r₁ = r₂ := by
  unfold massOf volumeOf at h
  have hcube : r₁ ^ 3 = r₂ ^ 3 := by grind
  exact cube_injective hcube

/-- Hence mass also determines girth uniquely, at declared
density and shape. -/
theorem girth_unique_of_mass {rho v c r₁ r₂ : Rat}
    (hrho : rho ≠ 0) (hv : v ≠ 0)
    (h : massOf rho v r₁ = massOf rho v r₂) :
    girthOf c r₁ = girthOf c r₂ := by
  rw [radius_unique_of_mass hrho hv h]

/-- Girth determines radius when the shape constant is
nonzero, and mass is then density times shape times the cube
of girth over the shape constant. -/
theorem radius_of_girth {c r : Rat} (hc : c ≠ 0) :
    girthOf c r / c = r := by
  unfold girthOf
  grind

theorem mass_of_girth {c : Rat} (hc : c ≠ 0) (rho v r : Rat) :
    massOf rho v r = rho * v * (girthOf c r / c) ^ 3 := by
  rw [radius_of_girth hc]
  unfold massOf volumeOf
  grind

/-- At fixed girth and shape, mass ratio is exactly density
ratio. Girth alone therefore cannot fix mass: composition
must be declared. This is the degeneracy half of the carbon
anchor. -/
theorem mass_ratio_eq_density_ratio {rho₁ rho₂ v r : Rat}
    (hrho : rho₂ ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) :
    massOf rho₁ v r / massOf rho₂ v r = rho₁ / rho₂ := by
  unfold massOf volumeOf
  grind

/-- Same girth, different declared density, different mass —
with the exact carbon spread: diamond against amorphous at
the same radius and shape is `351 / 200` times the mass. -/
theorem carbon_same_girth_mass_ratio {v r : Rat}
    (hv : v ≠ 0) (hr : r ≠ 0) :
    massOf diamondDensity v r / massOf amorphousDensity v r
      = 351 / 200 := by
  rw [mass_ratio_eq_density_ratio (by unfold amorphousDensity; grind) hv hr]
  unfold diamondDensity amorphousDensity
  grind

theorem carbon_density_order :
    amorphousDensity < graphiteDensity
      ∧ graphiteDensity < diamondDensity := by
  unfold amorphousDensity graphiteDensity diamondDensity
  constructor <;> grind

/-- Exact declared carbon density ratios. Graphite against
amorphous is `113 / 100`; diamond against graphite is
`351 / 226`; the full spread exceeds `7 / 4`. -/
theorem carbon_density_ratios :
    graphiteDensity / amorphousDensity = 113 / 100
      ∧ diamondDensity / graphiteDensity = 351 / 226
      ∧ (7 : Rat) / 4 < diamondDensity / amorphousDensity := by
  unfold amorphousDensity graphiteDensity diamondDensity
  refine ⟨by grind, by grind, by grind⟩

/-- The same mass — hence the same carbon atom count — sits
at different radii at different densities. Explicit
witnesses: density `8` at radius `1` and density `1` at
radius `2` have equal mass at any shape `v`, and different
girths. Atom count alone fixes no length. -/
theorem same_mass_different_radius (v c : Rat) (hc : c ≠ 0) :
    massOf 8 v 1 = massOf 1 v 2
      ∧ girthOf c 1 ≠ girthOf c 2 := by
  constructor
  · unfold massOf volumeOf
    grind
  · unfold girthOf
    grind

/-- Conditional carbon-anchor statement, both halves in one
place: with density and shape declared, equal mass forces
equal girth; without the density declaration, equal mass is
compatible with different girth. The anchor is a ruler
exactly to the extent composition is declared. -/
theorem carbon_anchor_conditional {rho v c r₁ r₂ : Rat}
    (hrho : rho ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (h : massOf rho v r₁ = massOf rho v r₂) :
    girthOf c r₁ = girthOf c r₂
      ∧ massOf 8 v 1 = massOf 1 v 2
      ∧ girthOf c 1 ≠ girthOf c 2 :=
  ⟨girth_unique_of_mass hrho hv h,
   (same_mass_different_radius v c hc).1,
   (same_mass_different_radius v c hc).2⟩

/-! ## Atom count as a ruler -/

/-- Atom count determines mass when the atom mass is known:
count is mass in atomic units, nothing more. -/
theorem mass_of_atomCount {m mAtom : Rat} (hm : mAtom ≠ 0) :
    atomCount m mAtom * mAtom = m := by
  unfold atomCount
  grind

/-- Equal atom counts at equal atom mass are equal masses,
so the degeneracy above is also a statement about counts:
equal counts, different radii, when densities differ. -/
theorem equal_count_equal_mass {m₁ m₂ mAtom : Rat} (hm : mAtom ≠ 0)
    (h : atomCount m₁ mAtom = atomCount m₂ mAtom) :
    m₁ = m₂ := by
  unfold atomCount at h
  grind

/-- Conditional use of the declared Earth count: if a body
has the declared count, doubling its radius at fixed density
gives eight times the count. The declared count itself is a
rounded input and is not asserted exact anywhere. -/
theorem declared_count_doubling {mAtom : Rat} (hm : mAtom ≠ 0)
    (rho v r : Rat)
    (h : atomCount (massOf rho v r) mAtom
      = declaredEarthCarbonCount) :
    atomCount (massOf rho v (2 * r)) mAtom
      = 8 * declaredEarthCarbonCount := by
  have hscale := atomCount_scaling hm rho v 2 r
  rw [h] at hscale
  grind

/-! ## Monotonicity and sensitivity -/

/-- At positive density and shape, larger radius is larger
mass, strictly. -/
theorem mass_strict_mono {rho v r₁ r₂ : Rat}
    (hrho : 0 < rho) (hv : 0 < v) (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    massOf rho v r₁ < massOf rho v r₂ := by
  unfold massOf volumeOf
  have hfact :
      r₂ ^ 3 - r₁ ^ 3
        = (r₂ - r₁) * (r₂ * r₂ + r₂ * r₁ + r₁ * r₁) := by grind
  have hsum : 0 < r₂ * r₂ + r₂ * r₁ + r₁ * r₁ := by
    have h1 := sq_nonneg r₁
    have h2 : 0 < r₂ * r₂ := sq_pos (by grind)
    have h3 : 0 ≤ r₂ * r₁ :=
      Rat.mul_nonneg (by grind) hr₁
    grind
  have hdiff : 0 < r₂ ^ 3 - r₁ ^ 3 := by
    rw [hfact]
    exact Rat.mul_pos (by grind) hsum
  have hpos : 0 < rho * v := Rat.mul_pos hrho hv
  have := Rat.mul_lt_mul_of_pos_left hdiff hpos
  grind

/-- At fixed mass, higher declared density means smaller
volume: the trade the carbon anchor makes explicit. -/
theorem fixed_mass_density_volume {rho₁ rho₂ vol₁ vol₂ : Rat}
    (h1 : 0 < rho₁) (h2 : 0 < vol₂) (hlt : rho₁ < rho₂)
    (h : rho₁ * vol₁ = rho₂ * vol₂) :
    vol₂ < vol₁ := by
  by_cases hcon : vol₁ ≤ vol₂
  · exfalso
    have hle1 : rho₁ * vol₁ ≤ rho₁ * vol₂ :=
      Rat.mul_le_mul_of_nonneg_left hcon (by grind)
    have hlt2 : rho₁ * vol₂ < rho₂ * vol₂ :=
      Rat.mul_lt_mul_of_pos_right hlt h2
    grind
  · grind

/-- Radius relative error `e` becomes mass factor
`(1 + e) ^ 3`, exactly. For `0 ≤ e ≤ 1 / 10` the factor
lies between `1 + 3 * e` and `1331 / 1000`: mass is about
three times as sensitive to radius error as the radius is,
with exact rational bounds. -/
theorem mass_radius_error {rho v r e : Rat} :
    massOf rho v ((1 + e) * r) = (1 + e) ^ 3 * massOf rho v r :=
  mass_scaling rho v (1 + e) r

theorem mass_error_bounds {e : Rat} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 10) :
    1 + 3 * e ≤ (1 + e) ^ 3 ∧ (1 + e) ^ 3 ≤ 1331 / 1000 := by
  have hsq := sq_nonneg e
  have hcube : 0 ≤ e * e * e :=
    Rat.mul_nonneg (Rat.mul_nonneg h0 h0) h0
  have hfact :
      (11 / 10 : Rat) ^ 3 - (1 + e) ^ 3
        = (1 / 10 - e)
          * ((11 / 10) * (11 / 10) + (11 / 10) * (1 + e)
            + (1 + e) * (1 + e)) := by grind
  have hsum :
      0 ≤ (11 / 10 : Rat) * (11 / 10) + (11 / 10) * (1 + e)
        + (1 + e) * (1 + e) := by
    have h1 := sq_nonneg (1 + e)
    have h2 : 0 ≤ (11 / 10 : Rat) * (1 + e) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hdiff : 0 ≤ (11 / 10 : Rat) ^ 3 - (1 + e) ^ 3 := by
    rw [hfact]
    exact Rat.mul_nonneg (by grind) hsum
  constructor <;> grind

/-- Density uncertainty transfers to mass uncertainty
unchanged at fixed girth: if the density ratio against a
reference lies in a stated band, so does the mass ratio.
Composition error is not damped by replication. -/
theorem mass_ratio_band {rho rhoRef v r lo hi : Rat}
    (href : rhoRef ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0)
    (hlo : lo ≤ rho / rhoRef) (hhi : rho / rhoRef ≤ hi) :
    lo ≤ massOf rho v r / massOf rhoRef v r
      ∧ massOf rho v r / massOf rhoRef v r ≤ hi := by
  rw [mass_ratio_eq_density_ratio href hv hr]
  exact ⟨hlo, hhi⟩

end

end LeanPool.ScaleBridge
