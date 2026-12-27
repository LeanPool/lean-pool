/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Rational spin and perihelion model

The motivating candidate window and warp-confidence values come from Siraj, Chyba and
Tremaine (2025), §4 and Figure 2, and the separately cited stress-test record.
The model witness uses the published Figure 3 simulation inputs: mass 0.1 Earth masses,
semimajor axis 130 AU, perihelion 120 AU, and inclination 10 degrees.

The basic readout gives exact rational mass, semimajor axis, and inclination. The
prescribed spin-axis update is linear, and is a rotation for unit coefficients.
For the rational distance chart `r = a (1 - e u)`, the fixed observation uses
factors `1/2` and `-1/2`. The evolving observation uses the phase itself as the
chart factor at sampled ticks. The physical chart applies to factors in `[-1, 1]`.
Kepler and vis-viva expressions use normalized units.

The model allows perihelia throughout `(0, a]`. It has no exterior-perihelion or
dynamical-stability constraint. The candidate window remains a separate predicate.
The C19 lattice work by Greg D. Partin provides background for the wider programme.

-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-! ## Rational absolute value and squares -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : (0 : Rat) ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < a * a := by
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have hneg : (0 : Rat) < -a := by grind
    have := Rat.mul_pos hneg hneg
    grind

theorem eq_zero_of_sq_eq_zero {a : Rat}
    (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact h1

theorem one_div_lt_one_div_of_lt {r s : Rat}
    (hr : 0 < r) (hs : 0 < s) (h : r < s) :
    1 / s < 1 / r := by
  have e : 1 / r - 1 / s = (s - r) / (r * s) := by
    grind
  have hp : 0 < (s - r) / (r * s) :=
    div_pos (by grind) (Rat.mul_pos hr hs)
  grind

theorem div_lt_div_of_lt {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : a / b < c / d := by
  have e : c / d - a / b = (c * b - a * d) / (b * d) := by
    grind
  have hp : 0 < (c * b - a * d) / (b * d) :=
    div_pos (by grind) (Rat.mul_pos hb hd)
  grind

/-! ## Rational two-vectors: the spin-axis chart

The spin axis is a unit vector in a rational
two-chart: a declared chart direction and
obliquity component. Squared length is the norm
notion; no square root is evaluated. The antipode
is the exact opposite axis, retrograde pole for
prograde pole. -/

/-- A rational two-vector. -/
structure Vec where
  /-- The first chart coordinate. -/
  x : Rat
  /-- The second chart coordinate. -/
  y : Rat

/-- The zero vector. -/
@[expose] def vecZero : Vec := ⟨0, 0⟩

/-- Componentwise subtraction. -/
@[expose] def vecSub (u v : Vec) : Vec :=
  ⟨u.x - v.x, u.y - v.y⟩

/-- Negation: the antipodal spin axis. -/
@[expose] def vecNeg (u : Vec) : Vec := ⟨-u.x, -u.y⟩

/-- Squared length. -/
@[expose] def normSq (u : Vec) : Rat :=
  u.x * u.x + u.y * u.y

/-- Squared distance. -/
@[expose] def distSq (u v : Vec) : Rat :=
  normSq (vecSub u v)

theorem vec_ext {u v : Vec} (hx : u.x = v.x)
    (hy : u.y = v.y) : u = v := by
  cases u; cases v; simp_all

theorem vecSub_self (u : Vec) :
    vecSub u u = vecZero := by
  apply vec_ext <;> simp [vecSub, vecZero]

theorem vecNeg_neg (u : Vec) :
    vecNeg (vecNeg u) = u := by
  apply vec_ext <;> simp [vecNeg]

theorem normSq_nonneg (u : Vec) : 0 ≤ normSq u := by
  unfold normSq
  have h1 := sq_nonneg u.x
  have h2 := sq_nonneg u.y
  grind

theorem normSq_zero : normSq vecZero = 0 := by
  simp [normSq, vecZero]

theorem normSq_eq_zero_iff {u : Vec} :
    normSq u = 0 ↔ u = vecZero := by
  constructor
  · intro h
    unfold normSq at h
    have h1 := sq_nonneg u.x
    have h2 := sq_nonneg u.y
    have hx : u.x * u.x = 0 := by grind
    have hy : u.y * u.y = 0 := by grind
    apply vec_ext
    · simp [vecZero, eq_zero_of_sq_eq_zero hx]
    · simp [vecZero, eq_zero_of_sq_eq_zero hy]
  · intro h; rw [h]; exact normSq_zero

theorem normSq_neg (u : Vec) :
    normSq (vecNeg u) = normSq u := by
  simp [normSq, vecNeg]

theorem distSq_self (u : Vec) : distSq u u = 0 := by
  unfold distSq; rw [vecSub_self]; exact normSq_zero

theorem distSq_nonneg (u v : Vec) :
    0 ≤ distSq u v :=
  normSq_nonneg _

theorem distSq_comm (u v : Vec) :
    distSq u v = distSq v u := by
  simp [distSq, normSq, vecSub]; grind

/-- Antipodal axes are at squared distance four
times the squared length: for unit axes, exactly
four, the widest separation the chart allows. -/
theorem distSq_neg_self (u : Vec) :
    distSq u (vecNeg u) = 4 * normSq u := by
  simp [distSq, normSq, vecSub, vecNeg]; grind

theorem vecNeg_ne_self_of_unit {u : Vec}
    (h : normSq u = 1) : vecNeg u ≠ u := by
  intro heq
  have hx : -u.x = u.x := by
    have := congrArg Vec.x heq
    simpa [vecNeg] using this
  have hy : -u.y = u.y := by
    have := congrArg Vec.y heq
    simpa [vecNeg] using this
  have h0 : u = vecZero := by
    apply vec_ext <;> simp [vecZero] <;> grind
  rw [h0, normSq_zero] at h
  grind

/-! ## Declared axis precession

The spin-axis update uses the rational linear map `[[a, -b], [b, a]]`.
It is a rotation and chart isometry when `a * a + b * b = 1`. The identity
is the no-precession case, and zero coefficients collapse all vectors. -/

/-- Apply the matrix `[[a, -b], [b, a]]`, a rotation for unit coefficients. -/
@[expose] def rot (a b : Rat) (u : Vec) : Vec :=
  ⟨a * u.x - b * u.y, b * u.x + a * u.y⟩

/-- The transpose map, inverse for unit coefficients. -/
@[expose] def rotInv (a b : Rat) (u : Vec) : Vec :=
  rot a (-b) u

theorem rot_zero (a b : Rat) :
    rot a b vecZero = vecZero := by
  apply vec_ext <;> simp [rot, vecZero]

theorem rot_neg (a b : Rat) (u : Vec) :
    rot a b (vecNeg u) = vecNeg (rot a b u) := by
  apply vec_ext <;> simp [rot, vecNeg] <;> grind

theorem normSq_rot (a b : Rat) (u : Vec) :
    normSq (rot a b u) =
      (a * a + b * b) * normSq u := by
  simp [normSq, rot]; grind

theorem rot_comm (a b c d : Rat) (u : Vec) :
    rot a b (rot c d u) = rot c d (rot a b u) := by
  apply vec_ext <;> simp [rot] <;> grind

theorem rotInv_eq_rot_neg (a b : Rat) (u : Vec) :
    rotInv a b u = rot a (-b) u := rfl

theorem rotInv_rot {a b : Rat}
    (hunit : a * a + b * b = 1) (u : Vec) :
    rotInv a b (rot a b u) = u := by
  apply vec_ext <;> simp [rotInv, rot] <;> grind

theorem rot_rotInv {a b : Rat}
    (hunit : a * a + b * b = 1) (u : Vec) :
    rot a b (rotInv a b u) = u := by
  apply vec_ext <;> simp [rotInv, rot] <;> grind

/-- Iterate the declared spin-axis map. -/
@[expose] def rotPow (a b : Rat) : Nat → Vec → Vec
  | 0, u => u
  | t + 1, u => rot a b (rotPow a b t u)

theorem rotPow_zero (a b : Rat) (u : Vec) :
    rotPow a b 0 u = u := rfl

theorem rotPow_succ (a b : Rat) (t : Nat)
    (u : Vec) :
    rotPow a b (t + 1) u =
      rot a b (rotPow a b t u) := rfl

theorem rotPow_neg (a b : Rat) (t : Nat)
    (u : Vec) :
    rotPow a b t (vecNeg u) =
      vecNeg (rotPow a b t u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, ih, rot_neg]

theorem normSq_rotPow {a b : Rat}
    (hunit : a * a + b * b = 1) (t : Nat)
    (u : Vec) :
    normSq (rotPow a b t u) = normSq u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, normSq_rot, hunit, ih]; grind

theorem rotPow_rot_comm (a b c d : Rat) (t : Nat)
    (u : Vec) :
    rotPow a b t (rot c d u) =
      rot c d (rotPow a b t u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, ih, rot_comm]

/-- The inverse rotation iterated undoes the
rotation iterated, for unit declared rotation. -/
theorem rotPow_inv_cancel {a b : Rat}
    (hunit : a * a + b * b = 1) (t : Nat)
    (u : Vec) :
    rotPow a (-b) t (rotPow a b t u) = u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, rotPow_rot_comm,
      ← rotInv_eq_rot_neg, rotInv_rot hunit, ih]

theorem rotPow_cancel_inv {a b : Rat}
    (hunit : a * a + b * b = 1) (t : Nat)
    (u : Vec) :
    rotPow a b t (rotPow a (-b) t u) = u := by
  have hunit' : a * a + (-b) * (-b) = 1 := by grind
  have h := rotPow_inv_cancel hunit' t u
  rwa [show (- -b) = b by grind] at h

/-! ## Candidate inputs and an illustrative witness

The stated confidence values, preferred window, and classifier tiers are adopted
inputs. The tuple from the published Figure 3 supplies a witness in the model window.
-/

/-- Warp confidence at 80-400 AU, percent: `98`. -/
@[expose] def confWide : Rat := 98

/-- Warp confidence at 80-200 AU, percent: `96`. -/
@[expose] def confNarrow : Rat := 96

/-- Preferred perturber semimajor axis window,
AU: `100`. -/
@[expose] def semiMin : Rat := 100

/-- Preferred perturber semimajor axis window,
AU: `200`. -/
@[expose] def semiMax : Rat := 200

/-- Preferred perturber mass window, Earth
masses: `0.06`. -/
@[expose] def massMin : Rat := 3 / 50

/-- Preferred perturber mass window, Earth
masses: `1`. -/
@[expose] def massMax : Rat := 1

/-- Preferred perturber inclination floor,
degrees: `10`. -/
@[expose] def inclMin : Rat := 10

/-- Candidate floor, sigma: `2`. -/
@[expose] def sigmaFloor : Rat := 2

/-- Evidence bar, sigma: `3`. -/
@[expose] def sigmaEvidence : Rat := 3

/-- Independent strict tier, sigma: `0.329`. -/
@[expose] def sigmaStrict : Rat := 329 / 1000

/-- Independent moderate tier, sigma: `0.63`. -/
@[expose] def sigmaModerate : Rat := 63 / 100

/-- Any-clone non-librating tier for 80–400 AU in the stress test, sigma: `1.19`. -/
@[expose] def sigmaAnyClone : Rat := 119 / 100

/-- Independent non-librating cc tier, sigma:
`1.608`. -/
@[expose] def sigmaNonlibCc : Rat := 201 / 125

/-- Independent strict cc tier, sigma: `1.978`. -/
@[expose] def sigmaStrictCc : Rat := 989 / 500

/-- Published Figure 3 mass, Earth masses: `0.1`.
Illustrative input only, not a constraint. -/
@[expose] def exampleMass : Rat := 1 / 10

/-- Published Figure 3 semimajor axis, AU: `130`.
Illustrative input only, not a constraint. -/
@[expose] def exampleSemi : Rat := 130

/-- Published Figure 3 perihelion, AU: `120`.
Illustrative input only, not a measurement. -/
@[expose] def examplePeri : Rat := 120

/-- Published Figure 3 inclination, degrees: `10`.
Illustrative input only, not a constraint. -/
@[expose] def exampleIncl : Rat := 10

theorem semiMin_pos : 0 < semiMin := by
  unfold semiMin; grind

theorem semiMin_le_semiMax : semiMin ≤ semiMax := by
  unfold semiMin semiMax; grind

theorem massMin_pos : 0 < massMin := by
  unfold massMin; grind

theorem massMin_le_massMax : massMin ≤ massMax := by
  unfold massMin massMax; grind

theorem example_in_window :
    massMin ≤ exampleMass ∧ exampleMass ≤ massMax ∧
      semiMin ≤ exampleSemi ∧
      exampleSemi ≤ semiMax ∧
      inclMin ≤ exampleIncl := by
  unfold massMin exampleMass massMax semiMin
    exampleSemi semiMax inclMin exampleIncl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem tiers_below_floor :
    sigmaStrict < sigmaFloor ∧
      sigmaModerate < sigmaFloor ∧
      sigmaAnyClone < sigmaFloor ∧
      sigmaNonlibCc < sigmaFloor ∧
      sigmaStrictCc < sigmaFloor := by
  unfold sigmaStrict sigmaModerate sigmaAnyClone
    sigmaNonlibCc sigmaStrictCc sigmaFloor
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conf_order :
    confNarrow < confWide ∧ confWide < 100 := by
  unfold confNarrow confWide
  constructor <;> grind

/-! ## Kepler quantities in declared units

Normalization, stated explicitly: units are
chosen so the gravitational parameter is one.
Then period squared equals semimajor axis cubed
and mean motion squared is its reciprocal. This
is a unit choice, not data, and no period in
years is asserted anywhere in this package. -/

/-- Orbital period squared, normalized units:
`a^3`. -/
@[expose] def periodSq (a : Rat) : Rat := a * a * a

/-- Mean motion squared, normalized units:
`1 / a^3`. A function of the semimajor axis
alone: no eccentricity, phase, spin, or mass
enters. -/
@[expose] def meanMotionSq (a : Rat) : Rat :=
  1 / periodSq a

theorem periodSq_pos {a : Rat} (ha : 0 < a) :
    0 < periodSq a := by
  unfold periodSq
  exact Rat.mul_pos (Rat.mul_pos ha ha) ha

theorem meanMotionSq_pos {a : Rat} (ha : 0 < a) :
    0 < meanMotionSq a := by
  exact one_div_pos.mpr (periodSq_pos ha)

theorem meanMotionSq_mul_periodSq {a : Rat}
    (_ha : a ≠ 0) :
    meanMotionSq a * periodSq a = 1 := by
  unfold meanMotionSq periodSq
  grind

theorem periodSq_mono {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) :
    periodSq a ≤ periodSq b := by
  unfold periodSq
  have hb : 0 ≤ b := by grind
  have h1 : a * a ≤ b * b := by
    have g1 := mul_le_mul_of_nonneg_right h ha
    have g2 := mul_le_mul_of_nonneg_left h hb
    grind
  have g3 : a * a * a ≤ b * b * a :=
    mul_le_mul_of_nonneg_right h1 ha
  have g4 : b * b * a ≤ b * b * b :=
    mul_le_mul_of_nonneg_left h
      (show (0 : Rat) ≤ b * b by
        exact Rat.mul_nonneg hb hb)
  exact Rat.le_trans g3 g4

theorem periodSq_window {a : Rat}
    (h1 : semiMin ≤ a) (h2 : a ≤ semiMax) :
    100 * 100 * 100 ≤ periodSq a ∧
      periodSq a ≤ 200 * 200 * 200 := by
  have g1 := periodSq_mono (by unfold semiMin; grind)
    h1
  have g2 := periodSq_mono (by grind [semiMin_pos] :
    (0 : Rat) ≤ a) h2
  unfold periodSq semiMin at g1
  unfold periodSq semiMax at g2
  exact ⟨g1, g2⟩

/-! ## Perihelion, aphelion, eccentricity

For semimajor axis `a` and eccentricity `e` in
[0, 1): perihelion `q = a (1 - e)`, aphelion
`Q = a (1 + e)`. The three-field readout leaves `e` unspecified. -/

/-- Perihelion distance: `a (1 - e)`. -/
@[expose] def perihelion (a e : Rat) : Rat :=
  a * (1 - e)

/-- Aphelion distance: `a (1 + e)`. -/
@[expose] def aphelion (a e : Rat) : Rat :=
  a * (1 + e)

/-- Eccentricity that realizes perihelion `q` at
semimajor axis `a`: `1 - q / a`. -/
@[expose] def eccOfPeri (a q : Rat) : Rat :=
  1 - q / a

theorem perihelion_add_aphelion (a e : Rat) :
    perihelion a e + aphelion a e = 2 * a := by
  unfold perihelion aphelion; grind

theorem aphelion_sub_perihelion (a e : Rat) :
    aphelion a e - perihelion a e = 2 * a * e := by
  unfold perihelion aphelion; grind

theorem perihelion_circular (a : Rat) :
    perihelion a 0 = a := by
  unfold perihelion; grind

theorem aphelion_circular (a : Rat) :
    aphelion a 0 = a := by
  unfold aphelion; grind

theorem perihelion_pos {a e : Rat}
    (ha : 0 < a) (he : e < 1) :
    0 < perihelion a e := by
  unfold perihelion
  exact Rat.mul_pos ha (by grind)

theorem perihelion_le_semi {a e : Rat}
    (ha : 0 ≤ a) (he : 0 ≤ e) :
    perihelion a e ≤ a := by
  unfold perihelion
  have := Rat.mul_nonneg ha he
  grind

theorem semi_le_aphelion {a e : Rat}
    (ha : 0 ≤ a) (he : 0 ≤ e) :
    a ≤ aphelion a e := by
  unfold aphelion
  have := Rat.mul_nonneg ha he
  grind

theorem aphelion_lt_two_semi {a e : Rat}
    (ha : 0 < a) (he : e < 1) :
    aphelion a e < 2 * a := by
  unfold aphelion
  have := Rat.mul_pos ha (show (0 : Rat) < 1 - e by
    grind)
  grind

theorem perihelion_le_aphelion {a e : Rat}
    (ha : 0 ≤ a) (he : 0 ≤ e) :
    perihelion a e ≤ aphelion a e := by
  have h1 := perihelion_le_semi ha he
  have h2 := semi_le_aphelion ha he
  grind

theorem perihelion_eq_semi_iff {a e : Rat}
    (ha : a ≠ 0) :
    perihelion a e = a ↔ e = 0 := by
  unfold perihelion
  constructor
  · intro h
    have : a * (1 - e) = a * 1 := by grind
    grind
  · intro h; rw [h]; grind

theorem eccOfPeri_nonneg {a q : Rat}
    (ha : 0 < a) (hq : q ≤ a) :
    0 ≤ eccOfPeri a q := by
  unfold eccOfPeri
  have h : q / a ≤ 1 := div_le_one_of_le₀ hq ha.le
  grind

theorem eccOfPeri_lt_one {a q : Rat}
    (ha : 0 < a) (hq : 0 < q) :
    eccOfPeri a q < 1 := by
  unfold eccOfPeri
  have h : 0 < q / a := div_pos hq ha
  grind

theorem perihelion_eccOfPeri {a q : Rat}
    (_ha : a ≠ 0) :
    perihelion a (eccOfPeri a q) = q := by
  unfold perihelion eccOfPeri
  grind

theorem aphelion_eccOfPeri {a q : Rat}
    (_ha : a ≠ 0) :
    aphelion a (eccOfPeri a q) = 2 * a - q := by
  unfold aphelion eccOfPeri
  grind

/-- Eccentricity of the Figure 3 witness: at semimajor
axis 130 AU, perihelion 120 AU corresponds to
eccentricity exactly 1/13. Illustrative input,
not a measurement. -/
theorem example_eccentricity :
    eccOfPeri exampleSemi examplePeri = 1 / 13 ∧
      perihelion exampleSemi (1 / 13) =
        examplePeri := by
  unfold eccOfPeri perihelion exampleSemi examplePeri
  constructor <;> grind

/-! ## Current distance chart and vis-viva

The current heliocentric distance is read through
a prescribed rational chart factor `u` in [-1, 1],
with `r = a (1 - e u)`. The factors `1` and `-1`
give perihelion and aphelion. This factor is an input
independent of the orbital phase update.

Scaled speed squared, declared normalized units
(gravitational parameter one): `s = 2 / r - 1 /
a`, the vis-viva relation in these units. -/

/-- Current distance in the chart: `a (1 - e u)`. -/
@[expose] def distChart (a e u : Rat) : Rat :=
  a * (1 - e * u)

/-- Scaled speed squared, normalized units:
`2 / r - 1 / a`. -/
@[expose] def visViva (a r : Rat) : Rat :=
  2 / r - 1 / a

theorem distChart_perihelion (a e : Rat) :
    distChart a e 1 = perihelion a e := by
  unfold distChart perihelion; grind

theorem distChart_aphelion (a e : Rat) :
    distChart a e (-1) = aphelion a e := by
  unfold distChart aphelion; grind

theorem distChart_circular (a u : Rat) :
    distChart a 0 u = a := by
  unfold distChart; grind

theorem perihelion_le_distChart {a e u : Rat}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hu : u ≤ 1) :
    perihelion a e ≤ distChart a e u := by
  unfold perihelion distChart
  have h1 : e * u ≤ e * 1 :=
    mul_le_mul_of_nonneg_left hu he
  have h2 := mul_le_mul_of_nonneg_left
    (show (1 : Rat) - e ≤ 1 - e * u by grind) ha
  grind

theorem distChart_le_aphelion {a e u : Rat}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hu : -1 ≤ u) :
    distChart a e u ≤ aphelion a e := by
  unfold aphelion distChart
  have h1 : e * (-1) ≤ e * u :=
    mul_le_mul_of_nonneg_left hu he
  have h2 := mul_le_mul_of_nonneg_left
    (show (1 : Rat) - e * u ≤ 1 + e by grind) ha
  grind

theorem distChart_pos {a e u : Rat}
    (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hu : u ≤ 1) :
    0 < distChart a e u := by
  have h1 := perihelion_le_distChart
    (by grind : (0 : Rat) ≤ a) he0 hu
  have h2 := perihelion_pos ha he1
  grind

theorem visViva_perihelion {a e : Rat}
    (_ha : a ≠ 0) (he : e ≠ 1) :
    visViva a (perihelion a e) =
      (1 + e) / perihelion a e := by
  unfold visViva perihelion
  grind

theorem visViva_aphelion {a e : Rat}
    (_ha : a ≠ 0) (he : e ≠ -1) :
    visViva a (aphelion a e) =
      (1 - e) / aphelion a e := by
  unfold visViva aphelion
  grind

theorem visViva_circular (a : Rat) :
    visViva a a = 1 / a := by
  unfold visViva
  grind

/-- Vis-viva is strictly decreasing in current
distance at fixed semimajor axis: closer is
faster, in scaled speed squared. -/
theorem visViva_antitone {_a r s : Rat}
    (hr : 0 < r) (hs : 0 < s) (h : r < s) :
    visViva _a s < visViva _a r := by
  unfold visViva
  have h1 : (1 : Rat) / s < 1 / r :=
    one_div_lt_one_div_of_lt hr hs h
  grind

theorem visViva_pos_of_dist_lt {a r : Rat}
    (ha : 0 < a) (hr : 0 < r) (h : r < 2 * a) :
    0 < visViva a r := by
  unfold visViva
  have h1 : (1 : Rat) / a < 2 / r :=
    div_lt_div_of_lt ha hr (by
      have := Rat.mul_pos ha hr
      grind)
  grind

end

end LeanPool.PlanetYSpinPerihelion
