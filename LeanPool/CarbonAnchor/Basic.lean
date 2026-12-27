/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-!
# Carbon anchor: declared inputs and rational toolkit

Candidate model only. Claims only what is proved here.

The carbon anchor is a declared-composition ruler: a body is
counted in carbon-12 atoms, and a declared carbon density
(amorphous, graphite, or diamond) plus a declared shape constant
turn that count into a mass, a volume proxy, a radius, and a
girth. Nothing in this project derives that any real body is
carbon, that its density is one of the declared values, or that
the outside medium has any particular impedance. The carrier
wavelength (the missing scale) is not fixed by the anchor, and
the roughly three-percent reflection figure is a conditional
statement about impedance ratio, never a consequence of carbon
alone. Those fences are proved as theorems in later modules and
collected in the capstone; they are part of the claim.

Shape constants are kept abstract so the algebra stays rational:
`girthOf c r = c * r` (for a sphere `c = 2 * pi`),
`areaOf k r = k * r ^ 2`, `volumeOf k r = k * r ^ 3` (for a
sphere `k = 4 * pi / 3`). No irrational constant is evaluated.
Declared Earth-scale numbers (atom count near `3 * 10 ^ 50`,
radii 8933, 8577, 7406 km at the three declared densities) are
rounded inputs from the 2026-12-26 carbon gate, recorded here
so their mutual consistency can be checked exactly; they are
not derived in Lean and must not be quoted as derivations.

The C19 lattice context for the wider programme is Greg D.
Partin's work, with full credit to Greg D. Partin. No C19
result is used or restated here, and no carbon density, atom
count, or impedance in this project is derived from a C19
action.
-/

namespace LeanPool.CarbonAnchor

public section

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`). -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- Declared amorphous-carbon density, 2000 kg/m^3. Declared
input, not a claim about any real body's composition. -/
@[expose] def densityAmorphous : Rat := 2000

/-- Declared graphite density, 2260 kg/m^3. Declared input. -/
@[expose] def densityGraphite : Rat := 2260

/-- Declared diamond density, 3510 kg/m^3. Declared input. -/
@[expose] def densityDiamond : Rat := 3510

/-- Declared rounded Earth-mass carbon atom count, `3 * 10 ^ 50`.
Rounded gate input; the gate value is about `2.997 * 10 ^ 50`.
Used only inside explicit intervals, never as an exact count. -/
@[expose] def earthCarbonAtomsRounded : Rat := 3 * 10 ^ 50

/-- Declared gate atom count `2997 / 1000 * 10 ^ 50`, the rounded
record of the gate computation. Declared input, not derived. -/
@[expose] def earthCarbonAtomsGate : Rat := 2997 / 1000 * 10 ^ 50

/-- Declared Earth-mass carbon radius at amorphous density,
8933 km, rounded gate input. -/
@[expose] def radiusAmorphousKm : Rat := 8933

/-- Declared Earth-mass carbon radius at graphite density,
8577 km, rounded gate input. -/
@[expose] def radiusGraphiteKm : Rat := 8577

/-- Declared Earth-mass carbon radius at diamond density,
7406 km, rounded gate input. -/
@[expose] def radiusDiamondKm : Rat := 7406

/-- Girth proxy `c * r` with abstract shape constant `c`. -/
@[expose] def girthOf (c r : Rat) : Rat := c * r

/-- Area proxy `k * r ^ 2` with abstract shape constant `k`. -/
@[expose] def areaOf (k r : Rat) : Rat := k * r ^ 2

/-- Volume proxy `k * r ^ 3` with abstract shape constant `k`. -/
@[expose] def volumeOf (k r : Rat) : Rat := k * r ^ 3

/-- Mass at declared density `d`, shape `k`, radius `r`. -/
@[expose] def massOf (d k r : Rat) : Rat := d * volumeOf k r

/-- Mass of `n` atoms of declared atom mass `a`. -/
@[expose] def massFromAtoms (n a : Rat) : Rat := n * a

/-- Atom count for mass `m` at declared atom mass `a`. -/
@[expose] def atomsForMass (m a : Rat) : Rat := m / a

/-- Density implied by mass `m`, shape `k`, radius `r`. -/
@[expose] def densityOf (m k r : Rat) : Rat := m / volumeOf k r

/-! ## Absolute value toolkit -/

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_zero : absRat 0 = 0 := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> constructor <;> grind

theorem neg_absRat_le (x : Rat) : -absRat x ≤ x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_le_iff {x b : Rat} :
    absRat x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold absRat; split <;> constructor <;> grind

theorem absRat_lt_iff {x b : Rat} :
    absRat x < b ↔ -b < x ∧ x < b := by
  unfold absRat; split <;> constructor <;> grind

theorem absRat_of_nonpos {x : Rat} (h : x ≤ 0) :
    absRat x = -x := by
  unfold absRat; split <;> grind

theorem absRat_mul (x y : Rat) :
    absRat (x * y) = absRat x * absRat y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absRat_of_nonneg (Rat.mul_nonneg hx hy),
      absRat_of_nonneg hx, absRat_of_nonneg hy]
  · have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg hx (show (0 : Rat) ≤ -y by grind)
      grind
    rw [absRat_of_nonpos hxy, absRat_of_nonneg hx,
      absRat_of_neg hy]
    grind
  · have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind) hy
      grind
    rw [absRat_of_nonpos hxy, absRat_of_neg hx,
      absRat_of_nonneg hy]
    grind
  · have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
        (show (0 : Rat) ≤ -y by grind)
      grind
    rw [absRat_of_nonneg hxy, absRat_of_neg hx,
      absRat_of_neg hy]
    grind

theorem absRat_div {x y : Rat} (hy : y ≠ 0) :
    absRat (x / y) = absRat x / absRat y := by
  have h : x / y * y = x := by grind
  have h2 := absRat_mul (x / y) y
  rw [h] at h2
  have hy' : absRat y ≠ 0 := by
    intro hz
    exact hy (absRat_eq_zero_iff.mp hz)
  have heq : absRat x / absRat y = absRat (x / y) := by
    rw [h2]; grind
  grind

theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  rw [absRat_le_iff]
  constructor
  · have h1 := neg_absRat_le x
    have h2 := neg_absRat_le y
    grind
  · have h1 := le_absRat x
    have h2 := le_absRat y
    grind

theorem absRat_sq (x : Rat) : absRat x * absRat x = x * x := by
  unfold absRat; split <;> grind


/-! ## Division order toolkit (core has only strict forms) -/

theorem div_nonneg_of {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

theorem div_pos_of {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

/-- Cross-multiplication criterion for division order at
positive denominators: the workhorse for every interval and
threshold transport in this project. -/
theorem div_le_div_of_cross {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v ≤ u * y) :
    x / y ≤ u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hnn : 0 ≤ (u * y - x * v) / (v * y) :=
    div_nonneg_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem div_lt_div_of_cross_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v < u * y) :
    x / y < u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hpos : 0 < (u * y - x * v) / (v * y) :=
    div_pos_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem cross_le_of_div_le {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x / y ≤ u / v) :
    x * v ≤ u * y := by
  by_cases hc : x * v ≤ u * y
  · exact hc
  · exfalso
    have hlt : u / v < x / y :=
      div_lt_div_of_cross_lt hv hy (by grind)
    grind

theorem div_le_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y ≤ u / v ↔ x * v ≤ u * y :=
  ⟨cross_le_of_div_le hy hv, div_le_div_of_cross hy hv⟩

theorem div_lt_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y < u / v ↔ x * v < u * y := by
  constructor
  · intro h
    by_cases hc : x * v < u * y
    · exact hc
    · exfalso
      have hle : u / v ≤ x / y :=
        div_le_div_of_cross hv hy (by grind)
      grind
  · exact div_lt_div_of_cross_lt hy hv

/-! ## Square and cube toolkit -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := by grind
  grind

theorem sq_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b)
  grind

theorem sq_strictMono {a b : Rat} (ha : 0 ≤ a) (h : a < b) :
    a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b := by
    by_cases hb : a = 0
    · subst hb; simp [sq_pos_of_ne (by grind : b ≠ 0)]
    · exact Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem cube_nonneg {x : Rat} (h : 0 ≤ x) : 0 ≤ x ^ 3 := by
  have h1 := Rat.mul_nonneg h h
  have h2 := Rat.mul_nonneg h1 h
  grind

theorem cube_pos {x : Rat} (h : 0 < x) : 0 < x ^ 3 := by
  have h1 : 0 < x * x := sq_pos_of_ne (by grind)
  have h2 : 0 < x * x * x := by
    exact Rat.mul_pos h1 h
  grind

theorem cube_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 3 ≤ b ^ 3 := by
  have hsq : a * a ≤ b * b := sq_mono ha h
  have h1 : a * a * a ≤ b * b * a :=
    Rat.mul_le_mul_of_nonneg_right hsq ha
  have h2 : b * b * a ≤ b * b * b :=
    Rat.mul_le_mul_of_nonneg_left h (sq_nonneg b)
  grind

theorem cube_strictMono {a b : Rat} (ha : 0 ≤ a) (h : a < b) :
    a ^ 3 < b ^ 3 := by
  have hsq : a * a < b * b := sq_strictMono ha h
  by_cases ha0 : a = 0
  · subst ha0
    have hb : 0 < b ^ 3 := cube_pos h
    grind
  · have h1 : a * a * a < b * b * a :=
      Rat.mul_lt_mul_of_pos_right hsq (by grind)
    have h2 : b * b * a ≤ b * b * b :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (sq_nonneg b)
    grind

/-- Cube factorisation: the algebraic core of radius uniqueness. -/
theorem cube_sub_factor (a b : Rat) :
    a ^ 3 - b ^ 3 = (a - b) * (a * a + a * b + b * b) := by
  grind

theorem cube_cofactor_nonneg (a b : Rat) :
    0 ≤ a * a + a * b + b * b := by
  have h1 := sq_nonneg (a + b)
  have h2 := sq_nonneg a
  have h3 := sq_nonneg b
  grind

theorem cube_cofactor_pos {a b : Rat} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a * a + a * b + b * b := by
  have h1 := cube_cofactor_nonneg a b
  have h2 : a * a + a * b + b * b ≠ 0 := by
    intro hz
    have hs1 := sq_nonneg (a + b)
    have hs2 := sq_nonneg a
    have hs3 := sq_nonneg b
    have ha : a = 0 := by
      by_cases hne : a = 0
      · exact hne
      · exfalso
        have hp := sq_pos_of_ne hne
        grind
    have hb : b = 0 := by
      by_cases hne : b = 0
      · exact hne
      · exfalso
        have hp := sq_pos_of_ne hne
        grind
    cases h with
    | inl hne => exact hne ha
    | inr hne => exact hne hb
  grind

/-- Cubing is injective on `Rat`: equal volume proxies at equal
shape force equal radius, with no positivity side condition. -/
theorem cube_injective {a b : Rat} (h : a ^ 3 = b ^ 3) : a = b := by
  by_cases hne : a = b
  · exact hne
  exfalso
  have hfact := cube_sub_factor a b
  have hzero : (a - b) * (a * a + a * b + b * b) = 0 := by grind
  have hcof : a * a + a * b + b * b ≠ 0 := by
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := by grind
      have hp := cube_cofactor_pos (a := 0) (b := b) (Or.inr hb)
      grind
    · have hp := cube_cofactor_pos (a := a) (b := b) (Or.inl ha)
      grind
  have : a - b = 0 := by grind
  exact hne (by grind)

theorem cube_eq_iff {a b : Rat} : a ^ 3 = b ^ 3 ↔ a = b := by
  constructor
  · exact cube_injective
  · intro h; rw [h]

theorem cube_le_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 3 ≤ b ^ 3 ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · exfalso
      have hlt : b ^ 3 < a ^ 3 := cube_strictMono hb (by grind)
      grind
  · exact cube_mono ha

theorem cube_lt_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 3 < b ^ 3 ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hle : b ^ 3 ≤ a ^ 3 := cube_mono hb (by grind)
      grind
  · exact cube_strictMono ha

/-! ## Interval toolkit -/

/-- Membership in a closed rational interval, as a predicate so
interval propagation statements stay explicit. -/
@[expose] def InInterval (lo hi x : Rat) : Prop := lo ≤ x ∧ x ≤ hi

theorem interval_width_nonneg {lo hi x : Rat}
    (h : InInterval lo hi x) : 0 ≤ hi - lo := by
  unfold InInterval at h; grind

theorem interval_mono {lo hi lo' hi' x : Rat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (h : InInterval lo hi x) : InInterval lo' hi' x := by
  unfold InInterval at h ⊢; constructor <;> grind

theorem interval_mul_nonneg {lo hi x c : Rat}
    (hc : 0 ≤ c) (h : InInterval lo hi x) :
    InInterval (c * lo) (c * hi) (c * x) := by
  unfold InInterval at h ⊢
  constructor
  · exact Rat.mul_le_mul_of_nonneg_left h.1 hc
  · exact Rat.mul_le_mul_of_nonneg_left h.2 hc

theorem interval_div_pos {lo hi x c : Rat}
    (hc : 0 < c) (h : InInterval lo hi x) :
    InInterval (lo / c) (hi / c) (x / c) := by
  unfold InInterval at h ⊢
  constructor
  · exact div_le_div_of_cross hc hc (by
      have := Rat.mul_le_mul_of_nonneg_right h.1 (by grind : (0:Rat) ≤ c)
      grind)
  · exact div_le_div_of_cross hc hc (by
      have := Rat.mul_le_mul_of_nonneg_right h.2 (by grind : (0:Rat) ≤ c)
      grind)

/-! ## Declared carbon densities: order and spread

These are exact statements about the declared inputs. They do
not say any body has one of these densities. -/

theorem density_order :
    densityAmorphous < densityGraphite
      ∧ densityGraphite < densityDiamond := by
  unfold densityAmorphous densityGraphite densityDiamond
  constructor <;> grind

theorem density_positive :
    0 < densityAmorphous ∧ 0 < densityGraphite
      ∧ 0 < densityDiamond := by
  unfold densityAmorphous densityGraphite densityDiamond
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Diamond against amorphous at fixed volume: mass ratio
`351 / 200`, a 75.5 percent spread. This is the size of the
composition ambiguity the anchor must declare away. -/
theorem density_spread_diamond_amorphous :
    densityDiamond / densityAmorphous = 351 / 200
      ∧ 7 / 4 < densityDiamond / densityAmorphous := by
  unfold densityDiamond densityAmorphous
  constructor <;> grind

theorem density_spread_graphite_amorphous :
    densityGraphite / densityAmorphous = 113 / 100 := by
  unfold densityGraphite densityAmorphous; grind

theorem density_spread_diamond_graphite :
    densityDiamond / densityGraphite = 351 / 226
      ∧ 3 / 2 < densityDiamond / densityGraphite
      ∧ densityDiamond / densityGraphite < 8 / 5 := by
  unfold densityDiamond densityGraphite
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Headline main: declared densities are ordered, positive, and
spread by more than three quarters from amorphous to diamond.
Declared inputs only; composition of any real body is not
proved. -/
theorem carbon_density_order_spread :
    0 < densityAmorphous
      ∧ densityAmorphous < densityGraphite
      ∧ densityGraphite < densityDiamond
      ∧ densityDiamond / densityAmorphous = 351 / 200
      ∧ densityGraphite / densityAmorphous = 113 / 100
      ∧ 7 / 4 < densityDiamond / densityAmorphous := by
  refine ⟨density_positive.1, density_order.1, density_order.2,
    density_spread_diamond_amorphous.1,
    density_spread_graphite_amorphous,
    density_spread_diamond_amorphous.2⟩

/-! ## Atom count and mass: inverse pair with interval fences -/

theorem atomsForMass_massFromAtoms {n a : Rat} (ha : a ≠ 0) :
    atomsForMass (massFromAtoms n a) a = n := by
  unfold atomsForMass massFromAtoms; grind

theorem massFromAtoms_atomsForMass {m a : Rat} (ha : a ≠ 0) :
    massFromAtoms (atomsForMass m a) a = m := by
  unfold atomsForMass massFromAtoms; grind

theorem massFromAtoms_mono {n n' a : Rat}
    (ha : 0 ≤ a) (h : n ≤ n') :
    massFromAtoms n a ≤ massFromAtoms n' a := by
  unfold massFromAtoms
  exact Rat.mul_le_mul_of_nonneg_right h ha

theorem atomsForMass_mono {m m' a : Rat}
    (ha : 0 < a) (h : m ≤ m') :
    atomsForMass m a ≤ atomsForMass m' a := by
  unfold atomsForMass
  exact div_le_div_of_cross ha ha (by
    have := Rat.mul_le_mul_of_nonneg_right h (by grind : (0:Rat) ≤ a)
    grind)

theorem atomsForMass_antitone_atomMass {m a a' : Rat}
    (hm : 0 ≤ m) (ha : 0 < a) (h : a ≤ a') :
    atomsForMass m a' ≤ atomsForMass m a := by
  unfold atomsForMass
  have ha' : 0 < a' := by grind
  exact div_le_div_of_cross ha' ha (by
    have := Rat.mul_le_mul_of_nonneg_left h hm
    grind)

/-- Interval propagation through the count: atom-mass uncertainty
becomes count uncertainty, inverted. No exact count is claimed
from an interval input. -/
theorem atoms_interval_of_atomMass_interval {m a lo hi : Rat}
    (hm : 0 ≤ m) (hlo : 0 < lo)
    (h : InInterval lo hi a) :
    InInterval (m / hi) (m / lo) (atomsForMass m a) := by
  unfold InInterval at h ⊢
  unfold atomsForMass
  have ha : 0 < a := by grind
  have hhi : 0 < hi := by grind
  constructor
  · exact div_le_div_of_cross hhi ha (by
      have := Rat.mul_le_mul_of_nonneg_left h.2 hm
      grind)
  · exact div_le_div_of_cross ha hlo (by
      have := Rat.mul_le_mul_of_nonneg_left h.1 hm
      grind)

theorem mass_interval_of_count_interval {n a lo hi : Rat}
    (ha : 0 ≤ a) (h : InInterval lo hi n) :
    InInterval (lo * a) (hi * a) (massFromAtoms n a) := by
  unfold InInterval at h ⊢
  unfold massFromAtoms
  constructor
  · exact Rat.mul_le_mul_of_nonneg_right h.1 ha
  · exact Rat.mul_le_mul_of_nonneg_right h.2 ha

/-- The declared rounded and gate Earth counts both lie in
`[29 / 10, 31 / 10] * 10 ^ 50`, and the rounding moves the count
by under one part in a hundred. Declared inputs only. -/
theorem earth_carbon_count_interval :
    InInterval (29 / 10 * 10 ^ 50) (31 / 10 * 10 ^ 50)
        earthCarbonAtomsRounded
      ∧ InInterval (29 / 10 * 10 ^ 50) (31 / 10 * 10 ^ 50)
        earthCarbonAtomsGate
      ∧ earthCarbonAtomsGate < earthCarbonAtomsRounded
      ∧ earthCarbonAtomsRounded - earthCarbonAtomsGate
        = 3 / 1000 * 10 ^ 50
      ∧ (earthCarbonAtomsRounded - earthCarbonAtomsGate)
          / earthCarbonAtomsRounded = 1 / 1000 := by
  unfold earthCarbonAtomsRounded earthCarbonAtomsGate InInterval
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> grind

/-- Headline main: count and mass are exact inverses at declared
atom mass, monotone in the right directions, and the declared
Earth count is an interval statement, not an exact integer. -/
theorem carbon_count_mass_inverse_bounds :
    (∀ n a : Rat, a ≠ 0 →
      atomsForMass (massFromAtoms n a) a = n)
      ∧ (∀ m a : Rat, a ≠ 0 →
        massFromAtoms (atomsForMass m a) a = m)
      ∧ InInterval (29 / 10 * 10 ^ 50) (31 / 10 * 10 ^ 50)
          earthCarbonAtomsGate
      ∧ (earthCarbonAtomsRounded - earthCarbonAtomsGate)
          / earthCarbonAtomsRounded = 1 / 1000 := by
  refine ⟨fun n a ha => atomsForMass_massFromAtoms ha,
    fun m a ha => massFromAtoms_atomsForMass ha,
    earth_carbon_count_interval.2.1,
    earth_carbon_count_interval.2.2.2.2⟩

end

end LeanPool.CarbonAnchor
