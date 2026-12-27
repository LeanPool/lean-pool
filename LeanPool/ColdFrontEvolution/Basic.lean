/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.Interface

/-!
# A rational lattice model for cold-front packets

The light and dense sides each carry incoming and outgoing characteristic
amplitudes on Nat-indexed sites, with site `0` next to the front. Each time
step shifts the bulk fields one lattice site on both sides. This is an
assumption about the discrete coordinates. A physical interpretation would
need a choice of site spacings and time step.

The model takes positive density contrast `c` and factor `q`, with impedance
ratio `z = c * q`. Under the acoustic interpretation `Z = ρv`, `q` is the
dense-to-light wave-speed ratio. The temperature-based boxes take `q ^ 2`
to be the dense-to-light temperature ratio as a model input. The designated
interface amplitudes use BounceInterface's sharp coefficients. The
formalization concerns the specified rational update and its evolved packets.
Whether an observed cold front realizes the update remains open.

The A3667 and RXCJ0352 inputs model the published errors as independent hard
intervals around exact decimals. The rational temperature-factor box
endpoints are rounded outward. The corner attainment theorems apply to
these rounded boxes, and the bounds apply to rational points in the
observational intervals.
-/

namespace LeanPool.ColdFrontEvolution

public section

/-!
## Rational helpers

Core `Rat` plus `grind` handles linear and field arithmetic once nonzero denominators
are supplied; sign facts about products and squares are supplied explicitly, once, here.
-/

/-- A rational square, written as a product, is nonnegative. -/
theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

/-- A nonzero rational square is strictly positive. -/
theorem sq_pos {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg a
  by_cases h2 : a * a = 0
  · cases Rat.mul_eq_zero.mp h2 with
    | inl h3 =>
      exact absurd h3 h
    | inr h3 =>
      exact absurd h3 h
  · grind

/-- Product of a nonnegative and a nonpositive rational is nonpositive. -/
theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

/-- Product of a positive and a negative rational is negative. -/
theorem mul_neg_of_pos_of_neg
    {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

/-- Quotient of positives is positive. -/
theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

/-- Quotient of a nonnegative by a positive is nonnegative. -/
theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have hpos := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

/-- Quotient of a negative by a positive is negative. -/
theorem div_neg_of_neg_of_pos
    {a b : Rat} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  rw [Rat.div_lt_iff hb]
  grind

/-- Multiplying an inequality by a nonnegative factor preserves it. -/
theorem mul_le_mul_of_nonneg_right
    {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h1 := Rat.mul_nonneg
    (show (0 : Rat) ≤ b - a by grind) hc
  grind

/-- Multiplying an inequality on the left by a nonnegative factor preserves it. -/
theorem mul_le_mul_of_nonneg_left
    {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 := Rat.mul_nonneg hc
    (show (0 : Rat) ≤ b - a by grind)
  grind

/--
Product of two ordered nonnegative pairs is ordered: the corner bound behind every box
estimate.
-/
theorem mul_le_mul_of_nonneg
    {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have h3 := mul_le_mul_of_nonneg_right h1 hc
  have h4 := mul_le_mul_of_nonneg_left h2
    (show (0 : Rat) ≤ b by grind)
  grind

/-- Strict version of the product bound, with a positive factor on the strict side. -/
theorem mul_lt_mul_of_nonneg_of_pos
    {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 := Rat.mul_pos
    (show (0 : Rat) < b - a by grind) hc
  grind

/-- Non-strict division comparison, derived from the strict form by trichotomy. -/
theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff (a := b) (b := a) (c := c) hc
  constructor <;> intro h1 <;> grind

/-- Non-strict division comparison, other side. -/
theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff (a := b) (b := c) (c := a) hc
  constructor <;> intro h1 <;> grind

/-! ## Parameters and state -/

/--
Declared front parameters: density contrast `c` (dense over light) and temperature
factor `q`, where conceptually `q^2` is the dense to light temperature ratio. Both are
model inputs, not derived constants.
-/
structure FrontParams where
  /-- Density contrast, dense over light. -/
  contrast : Rat
  /--
Temperature factor, square root of the dense to light temperature ratio in the declared
model.
-/
  tempFactor : Rat

/--
Impedance ratio of the front: `z = c * q`. The light side is normalized to impedance
`1`.
-/
@[expose] def impedance (p : FrontParams) : Rat :=
  p.contrast * p.tempFactor

/--
A state of the coupled system. Site `0` of each field is adjacent to the front; larger
sites are farther away on that side.
-/
structure FrontState where
  /-- Light-side amplitude travelling toward the front. -/
  lightIn : Nat → Rat
  /-- Light-side amplitude travelling away from the front: the reflected field. -/
  lightOut : Nat → Rat
  /-- Dense-side amplitude travelling away from the front: the transmitted field. -/
  denseOut : Nat → Rat
  /-- Dense-side amplitude travelling toward the front. -/
  denseIn : Nat → Rat

/-- Two states with pointwise equal fields are equal. -/
theorem FrontState.ext_fields {s t : FrontState}
    (h1 : ∀ i, s.lightIn i = t.lightIn i)
    (h2 : ∀ i, s.lightOut i = t.lightOut i)
    (h3 : ∀ i, s.denseOut i = t.denseOut i)
    (h4 : ∀ i, s.denseIn i = t.denseIn i) : s = t := by
  cases s; cases t
  simp only [FrontState.mk.injEq]
  exact ⟨funext h1, funext h2, funext h3, funext h4⟩

/-- The zero state: no wave anywhere. -/
@[expose] def zeroState : FrontState where
  lightIn := fun _ => 0
  lightOut := fun _ => 0
  denseOut := fun _ => 0
  denseIn := fun _ => 0

/-- Pointwise sum of states: superposition. -/
@[expose] def addState (s t : FrontState) : FrontState where
  lightIn := fun i => s.lightIn i + t.lightIn i
  lightOut := fun i => s.lightOut i + t.lightOut i
  denseOut := fun i => s.denseOut i + t.denseOut i
  denseIn := fun i => s.denseIn i + t.denseIn i

/-- Pointwise scaling of a state. -/
@[expose] def scaleState (k : Rat) (s : FrontState) : FrontState where
  lightIn := fun i => k * s.lightIn i
  lightOut := fun i => k * s.lightOut i
  denseOut := fun i => k * s.denseOut i
  denseIn := fun i => k * s.denseIn i

/-!
## Coefficients, defined from the matching problem

The interface module proves these are the unique outgoing amplitudes matching pressure
and velocity; they are named here so the step can be stated.
-/

/-- Reflection coefficient at impedance ratio `z`: `R = (z - 1) / (z + 1)`. -/
@[expose] def reflectCoeff (z : Rat) : Rat :=
  LeanPool.BounceInterface.rFromZRatio z

/--
Transmission coefficient at impedance ratio `z`: `T = 2 * z / (z + 1)`, the dense-side
outgoing amplitude per unit light-side incoming amplitude.
-/
@[expose] def transmitCoeff (z : Rat) : Rat :=
  LeanPool.BounceInterface.transmit 1 z

/--
Cross coefficient `2 / (z + 1)`: the light-side outgoing amplitude per unit dense-side
incoming amplitude.
-/
@[expose] def crossCoeff (z : Rat) : Rat :=
  2 / (z + 1)

/-- The impedance ratio normalizes the incident-side impedance to `1`. -/
theorem reflectCoeff_eq_sharp (z : Rat) :
    reflectCoeff z = LeanPool.BounceInterface.reflect 1 z := rfl

/-- Reverse-incidence transmission equals the cross coefficient. -/
theorem crossCoeff_eq_sharp (z : Rat) :
    crossCoeff z = LeanPool.BounceInterface.transmit z 1 := by
  unfold crossCoeff LeanPool.BounceInterface.transmit
  grind

/--
Outgoing light-side amplitude produced at the front by incoming amplitudes `a` (light)
and `d` (dense).
-/
@[expose] def outLight (z a d : Rat) : Rat :=
  reflectCoeff z * a + crossCoeff z * d

/--
Outgoing dense-side amplitude produced at the front by incoming amplitudes `a` (light)
and `d` (dense).
-/
@[expose] def outDense (z a d : Rat) : Rat :=
  transmitCoeff z * a - reflectCoeff z * d

/--
Impedance ratio read back from a reflection coefficient: the readout a future
measurement of an attained reflected packet would use.
-/
@[expose] def impedanceFromReflect (r : Rat) : Rat :=
  (1 + r) / (1 - r)

/-!
## Pressure, velocity, flux, energy density

Pressure is the sum of the two amplitudes at a site; velocity is their difference over
the side impedance (light `1`, dense `z`); signed flux is pressure times velocity;
energy density is the sum of squares over the side impedance.
-/

/-- Pressure at a light-side site. -/
@[expose] def pressureLight (s : FrontState) (i : Nat) :
    Rat := s.lightIn i + s.lightOut i

/-- Pressure at a dense-side site. -/
@[expose] def pressureDense (s : FrontState) (j : Nat) :
    Rat := s.denseOut j + s.denseIn j

/-- Velocity at a light-side site, impedance `1`. -/
@[expose] def velocityLight (s : FrontState) (i : Nat) :
    Rat := s.lightIn i - s.lightOut i

/-- Velocity at a dense-side site, impedance `z`. -/
@[expose] def velocityDense (z : Rat) (s : FrontState)
    (j : Nat) : Rat := (s.denseOut j - s.denseIn j) / z

/-- Signed energy flux at a light-side site, positive toward the front. -/
@[expose] def fluxLight (s : FrontState) (i : Nat) : Rat :=
  s.lightIn i * s.lightIn i - s.lightOut i * s.lightOut i

/-- Signed energy flux at a dense-side site, positive away from the front. -/
@[expose] def fluxDense (z : Rat) (s : FrontState)
    (j : Nat) : Rat :=
  (s.denseOut j * s.denseOut j - s.denseIn j * s.denseIn j) / z

/-- Energy density at a light-side site. -/
@[expose] def densityLight (s : FrontState) (i : Nat) : Rat :=
  s.lightIn i * s.lightIn i + s.lightOut i * s.lightOut i

/-- Energy density at a dense-side site. -/
@[expose] def densityDense (z : Rat) (s : FrontState)
    (j : Nat) : Rat :=
  (s.denseOut j * s.denseOut j + s.denseIn j * s.denseIn j) / z

/--
Sum of `f` over sites `0 .. n - 1`, by recursion on `n` so segment theorems are
inductions on length.
-/
@[expose] def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- Energy in the segment of the first `n` sites on each side of the front. -/
@[expose] def segmentEnergy (p : FrontParams)
    (s : FrontState) (n : Nat) : Rat :=
  sumTo (densityLight s) n + sumTo (densityDense (impedance p) s) n

/-! ## Coefficient identities -/

/-- Transmission exceeds reflection by exactly `1`: `T = 1 + R`. -/
theorem transmit_eq_one_add_reflect {z : Rat}
    (hz : z + 1 ≠ 0) : transmitCoeff z = 1 + reflectCoeff z := by
  rw [reflectCoeff_eq_sharp]
  exact LeanPool.BounceInterface.transmit_eq_one_add_reflect 1 z hz

/-- The cross coefficient is `1 - R`. -/
theorem cross_eq_one_sub_reflect {z : Rat}
    (hz : z + 1 ≠ 0) : crossCoeff z = 1 - reflectCoeff z := by
  rw [crossCoeff_eq_sharp, reflectCoeff_eq_sharp]
  have h := LeanPool.BounceInterface.transmit_eq_one_add_reflect z 1 (by grind)
  rw [LeanPool.BounceInterface.reflect_swap_eq_neg 1 z] at h
  grind

/-- Reflection plus cross is `1`. -/
theorem reflect_add_cross {z : Rat} (hz : z + 1 ≠ 0) :
    reflectCoeff z + crossCoeff z = 1 := by
  rw [cross_eq_one_sub_reflect hz]
  grind

/--
Transmission minus cross is twice the reflection: the two one-sided responses differ by
`2 * R`.
-/
theorem transmit_sub_cross {z : Rat} (_hz : z + 1 ≠ 0) : transmitCoeff z - crossCoeff z
      = 2 * reflectCoeff z := by
  unfold transmitCoeff
    LeanPool.BounceInterface.transmit crossCoeff reflectCoeff LeanPool.BounceInterface.rFromZRatio
  grind

/--
Energy partition identity: reflected fraction `R^2` plus transmitted fraction `4 * z /
(z + 1)^2` is exactly `1`.
-/
theorem reflect_sq_add_transmitted {z : Rat}
    (hz : z + 1 ≠ 0) : reflectCoeff z * reflectCoeff z + 4 * z / (z + 1) ^ 2 = 1 := by
  have h := LeanPool.BounceInterface.energy_conservation_of_sum_ne_zero 1 z hz
  rw [LeanPool.BounceInterface.transmittedEnergy_eq] at h
  unfold LeanPool.BounceInterface.reflectedEnergy at h
  rw [reflectCoeff_eq_sharp]
  grind

/-- Transmitted fraction in coefficient form: `T^2 / z = 4 * z / (z + 1)^2` for nonzero `z`. -/
theorem transmit_sq_div {z : Rat} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) : transmitCoeff z * transmitCoeff z / z
      = 4 * z / (z + 1) ^ 2 := by
  unfold transmitCoeff LeanPool.BounceInterface.transmit
  grind

/--
Cross energy identity: `cross^2` weighted by the dense impedance balances the dense-side
reflection.
-/
theorem cross_sq_mul {z : Rat} (_hz : z + 1 ≠ 0) : z * (crossCoeff z * crossCoeff z)
      = 4 * z / (z + 1) ^ 2 := by
  unfold crossCoeff
  grind

/--
Exact difference formula for the reflection coefficient. Every sensitivity and width
statement in this project is a consequence of this identity; no derivative is needed and
none is claimed.
-/
theorem reflect_sub {a b : Rat} (ha : a + 1 ≠ 0)
    (hb : b + 1 ≠ 0) : reflectCoeff b - reflectCoeff a
      = 2 * (b - a) / ((a + 1) * (b + 1)) := by
  unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio
  grind

/-- The readout inverts the coefficient: impedance read back from `R(z)` is `z`. -/
theorem impedanceFromReflect_reflect {z : Rat}
    (hz : z + 1 ≠ 0) (hz0 : z ≠ 0) : impedanceFromReflect (reflectCoeff z) = z := by
  unfold impedanceFromReflect reflectCoeff LeanPool.BounceInterface.rFromZRatio
  grind

/-- The coefficient inverts the readout on `(-1, 1)`. -/
theorem reflect_impedanceFromReflect {r : Rat}
    (h1 : r ≠ 1) (h2 : r ≠ -1) : reflectCoeff (impedanceFromReflect r) = r := by
  unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio impedanceFromReflect
  grind

/-! ## Sign, bounds, monotonicity of the coefficients -/

/-- Reflection is strictly increasing in the impedance ratio on positive ratios. -/
theorem reflect_strictMono {a b : Rat} (ha : 0 < a)
    (hab : a < b) : reflectCoeff a < reflectCoeff b := by
  exact LeanPool.BounceInterface.rFromZRatio_mono a b ha hab

/-- Reflection is monotone in the impedance ratio. -/
theorem reflect_mono {a b : Rat} (ha : 0 < a)
    (hab : a ≤ b) : reflectCoeff a ≤ reflectCoeff b := by
  by_cases he : a = b
  · rw [he]; exact Rat.le_refl
  · have hlt : a < b := by grind
    have h := reflect_strictMono ha hlt
    grind

/--
Injectivity on positive ratios: distinct impedance ratios reflect distinctly, so an
attained reflection has at most one readout.
-/
theorem reflect_injective {a b : Rat} (ha : 0 < a)
    (hb : 0 < b)
    (h : reflectCoeff a = reflectCoeff b) : a = b := by
  by_cases hlt : a < b
  · have h2 := reflect_strictMono ha hlt
    grind
  · by_cases hgt : b < a
    · have h2 := reflect_strictMono hb hgt
      grind
    · grind

/-- Reflection is positive iff the dense side is the higher-impedance side, `z > 1`. -/
theorem reflect_pos_iff {z : Rat} (hz : 0 < z) : 0 < reflectCoeff z ↔ 1 < z := by
  rw [reflectCoeff_eq_sharp]
  exact (LeanPool.BounceInterface.reflect_pos_iff 1 z (by grind) hz)

/-- Reflection is negative iff `z < 1`. -/
theorem reflect_neg_iff {z : Rat} (hz : 0 < z) : reflectCoeff z < 0 ↔ z < 1 := by
  rw [reflectCoeff_eq_sharp]
  exact (LeanPool.BounceInterface.reflect_neg_iff 1 z (by grind) hz)

/-- No reflection iff the front is impedance-matched, `z = 1`. -/
theorem reflect_zero_iff {z : Rat} (hz : 0 < z) : reflectCoeff z = 0 ↔ z = 1 := by
  rw [reflectCoeff_eq_sharp]
  have h := LeanPool.BounceInterface.reflect_eq_zero_iff 1 z (by grind) hz
  exact ⟨fun hr => (h.mp hr).symm, fun he => h.mpr he.symm⟩

/-- Reflection is nonnegative iff `z ≥ 1`. -/
theorem reflect_nonneg_iff {z : Rat} (hz : 0 < z) : 0 ≤ reflectCoeff z ↔ 1 ≤ z := by
  by_cases h : z = 1
  · rw [h]
    have h0 : reflectCoeff (1 : Rat) = 0 := by
      unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind
    rw [h0]
    constructor <;> intro _ <;> grind
  · have hpos := reflect_pos_iff hz
    have hneg := reflect_neg_iff hz
    constructor <;> intro h1 <;> grind

/-- Reflection is nonpositive iff `z ≤ 1`. -/
theorem reflect_nonpos_iff {z : Rat} (hz : 0 < z) : reflectCoeff z ≤ 0 ↔ z ≤ 1 := by
  by_cases h : z = 1
  · rw [h]
    have h0 : reflectCoeff (1 : Rat) = 0 := by
      unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind
    rw [h0]
    constructor <;> intro _ <;> grind
  · have hpos := reflect_pos_iff hz
    have hneg := reflect_neg_iff hz
    constructor <;> intro h1 <;> grind

/--
Trichotomy: every positive impedance ratio reflects positive, negative, or not at all,
decided by comparison of `z` with `1` alone.
-/
theorem reflect_trichotomy {z : Rat} (hz : 0 < z) : (0 < reflectCoeff z ∧ 1 < z)
      ∨ (reflectCoeff z = 0 ∧ z = 1) ∨ (reflectCoeff z < 0 ∧ z < 1) := by
  by_cases h1 : 1 < z
  · exact Or.inl ⟨(reflect_pos_iff hz).mpr h1, h1⟩
  · by_cases h2 : z = 1
    · exact Or.inr (Or.inl
        ⟨(reflect_zero_iff hz).mpr h2, h2⟩)
    · have h3 : z < 1 := by grind
      exact Or.inr (Or.inr
        ⟨(reflect_neg_iff hz).mpr h3, h3⟩)

/--
Reflection is always below `1` at positive ratio: no passive front reflects more than
everything.
-/
theorem reflect_lt_one {z : Rat} (hz : 0 < z) : reflectCoeff z < 1 := by
  rw [reflectCoeff_eq_sharp]
  exact (LeanPool.BounceInterface.reflect_mem 1 z (by grind) hz).2

/-- Reflection is always above `-1` at positive ratio. -/
theorem neg_one_lt_reflect {z : Rat} (hz : 0 < z) : -1 < reflectCoeff z := by
  rw [reflectCoeff_eq_sharp]
  exact (LeanPool.BounceInterface.reflect_mem 1 z (by grind) hz).1

/-- Transmission is positive at positive ratio. -/
theorem transmit_pos {z : Rat} (hz : 0 < z) : 0 < transmitCoeff z := by
  exact LeanPool.BounceInterface.transmit_pos 1 z (by grind) hz

/-- Transmission is below `2` at positive ratio. -/
theorem transmit_lt_two {z : Rat} (hz : 0 < z) : transmitCoeff z < 2 := by
  exact LeanPool.BounceInterface.transmit_lt_two 1 z (by grind) hz

/--
Transmission exceeds `1` iff the dense side is stiffer, `z > 1`: amplitude can grow
while flux does not, because the dense impedance divides the flux.
-/
theorem transmit_gt_one_iff {z : Rat} (hz : 0 < z) : 1 < transmitCoeff z ↔ 1 < z := by
  have h := transmit_eq_one_add_reflect
    (z := z) (by grind)
  have hpos := reflect_pos_iff hz
  grind

/-- The cross coefficient is positive and below `2` at positive ratio. -/
theorem cross_pos_lt_two {z : Rat} (hz : 0 < z) :
    0 < crossCoeff z ∧ crossCoeff z < 2 := by
  unfold crossCoeff
  constructor
  · exact div_pos_of_pos_of_pos (by grind) (by grind)
  · rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
    grind

/--
Reflected energy fraction is below `1` at positive ratio, with deficit exactly the
transmitted fraction.
-/
theorem reflect_sq_lt_one {z : Rat} (hz : 0 < z) :
    reflectCoeff z * reflectCoeff z < 1 := by
  have h := reflect_sq_add_transmitted
    (z := z) (by grind)
  have hpos : 0 < 4 * z / (z + 1) ^ 2 :=
    div_pos_of_pos_of_pos (by grind) (by
      have hsq := sq_pos (show z + 1 ≠ 0 by grind)
      have hpow : (z + 1) ^ 2 = (z + 1) * (z + 1) := by
        grind
      rw [hpow]
      exact hsq)
  grind

/-- Transmitted energy fraction is positive and at most `1`, attained only at matching. -/
theorem transmitted_fraction_bounds {z : Rat}
    (hz : 0 < z) : 0 < 4 * z / (z + 1) ^ 2 ∧ 4 * z / (z + 1) ^ 2 ≤ 1 := by
  have hpos : 0 < 4 * z / (z + 1) ^ 2 :=
    div_pos_of_pos_of_pos (by grind) (by
      have hsq := sq_pos (show z + 1 ≠ 0 by grind)
      have hpow : (z + 1) ^ 2 = (z + 1) * (z + 1) := by
        grind
      rw [hpow]
      exact hsq)
  have h := reflect_sq_add_transmitted
    (z := z) (by grind)
  have hsq := sq_nonneg (reflectCoeff z)
  exact ⟨hpos, by grind⟩

/-! ## Flux and density facts -/

/-- Light-side flux is pressure times velocity. -/
theorem fluxLight_eq_pressure_mul_velocity
    (s : FrontState) (i : Nat) : fluxLight s i
      = pressureLight s i * velocityLight s i := by
  unfold fluxLight pressureLight velocityLight
  grind

/-- Dense-side flux is pressure times velocity. -/
theorem fluxDense_eq_pressure_mul_velocity
    {z : Rat} (_hz : z ≠ 0) (s : FrontState) (j : Nat) : fluxDense z s j
      = pressureDense s j * velocityDense z s j := by
  unfold fluxDense pressureDense velocityDense
  grind

/-- Light-side energy density is nonnegative. -/
theorem densityLight_nonneg (s : FrontState) (i : Nat) : 0 ≤ densityLight s i := by
  unfold densityLight
  have h1 := sq_nonneg (s.lightIn i)
  have h2 := sq_nonneg (s.lightOut i)
  grind

/-- Dense-side energy density is nonnegative at positive impedance. -/
theorem densityDense_nonneg {z : Rat} (hz : 0 < z)
    (s : FrontState) (j : Nat) : 0 ≤ densityDense z s j := by
  unfold densityDense
  apply div_nonneg_of_nonneg_of_pos _ hz
  have h1 := sq_nonneg (s.denseOut j)
  have h2 := sq_nonneg (s.denseIn j)
  grind

/-- Segment sums of a nonnegative field are nonnegative, by induction on segment length. -/
theorem sumTo_nonneg {f : Nat → Rat}
    (hf : ∀ i, 0 ≤ f i) : ∀ n, 0 ≤ sumTo f n := by
  intro n
  induction n with
  | zero =>
      unfold sumTo; grind
  | succ k ih =>
    unfold sumTo
    have hk := hf k
    grind

/-- A segment sum of an identically zero field is zero. -/
theorem sumTo_eq_zero_of_forall {f : Nat → Rat}
    (hf : ∀ i, f i = 0) : ∀ n, sumTo f n = 0 := by
  intro n
  induction n with
  | zero =>
      unfold sumTo; grind
  | succ k ih =>
    unfold sumTo
    rw [ih, hf k]
    grind

/-- Segment energy is nonnegative at positive impedance ratio. -/
theorem segmentEnergy_nonneg {p : FrontParams}
    (hz : 0 < impedance p) (s : FrontState) (n : Nat) : 0 ≤ segmentEnergy p s n := by
  unfold segmentEnergy
  have h1 := sumTo_nonneg (densityLight_nonneg s) n
  have h2 := sumTo_nonneg
    (densityDense_nonneg hz s) n
  grind

/-- The zero state has zero segment energy. -/
theorem segmentEnergy_zeroState (p : FrontParams)
    (n : Nat) : segmentEnergy p zeroState n = 0 := by
  unfold segmentEnergy
  have h1 : sumTo (densityLight zeroState) n = 0 :=
    sumTo_eq_zero_of_forall (fun i => by
      unfold densityLight zeroState; grind) n
  have h2 : sumTo (densityDense (impedance p)
      zeroState) n = 0 :=
    sumTo_eq_zero_of_forall (fun i => by
      unfold densityDense zeroState; grind) n
  rw [h1, h2]
  grind

/-!
## Measured boxes

Published centres and errors as exact decimals, independent symmetric closed hard
intervals, and outward-rounded temperature-factor brackets. The boxes contain rational
points satisfying the observational squared-ratio constraints.
-/

/--
Membership in a hard error box for contrast and temperature factor. A point in the box
is admissible, a point outside is excluded, and no probability weight inside the box is
claimed.
-/
@[expose] def InBox (clo chi qlo qhi c q : Rat) : Prop :=
  clo ≤ c ∧ c ≤ chi ∧ qlo ≤ q ∧ q ≤ qhi

/--
A3667 box: density jump `3.9 ± 0.8`, temperature factor bracket `[69/100, 767/1000]`
outward-rounded from the published temperature drop `1.9 ± 0.2` (Vikhlinin et al. 2001,
arXiv:astro-ph/0008496).
-/
@[expose] def A3667Box (c q : Rat) : Prop :=
  InBox (31 / 10) (47 / 10) (69 / 100) (767 / 1000) c q

/--
RXCJ0352.9+1941 box: density jump `1.37 ± 0.05`, temperature factor bracket `[678/1000,
864/1000]` outward-rounded from temperatures `2.01 ± 0.19` over `3.45 ± 0.50` keV,
spectral errors 90 percent confidence (Sonkamble et al. 2024, arXiv:2404.19549).
-/
@[expose] def RXCJBox (c q : Rat) : Prop :=
  InBox (132 / 100) (142 / 100) (678 / 1000)
    (864 / 1000) c q

/-- Parameters built from a contrast and temperature factor pair. -/
@[expose] def paramsOf (c q : Rat) : FrontParams where
  contrast := c
  tempFactor := q

/-- The impedance of `paramsOf c q` is `c * q`. -/
theorem impedance_paramsOf (c q : Rat) : impedance (paramsOf c q) = c * q := rfl

/--
Box product bounds: on a nonnegative box the impedance ratio lies between the corner
products.
-/
theorem box_impedance_bounds
    {clo chi qlo qhi c q : Rat}
    (hclo : 0 ≤ clo) (hqlo : 0 ≤ qlo)
    (h : InBox clo chi qlo qhi c q) : clo * qlo ≤ c * q ∧ c * q ≤ chi * qhi := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · exact mul_le_mul_of_nonneg h1 h3 hclo hqlo
  · exact mul_le_mul_of_nonneg h2 h4
      (by grind) (by grind)

/-- Every A3667 box point has positive contrast and temperature factor. -/
theorem a3667_box_pos {c q : Rat} (h : A3667Box c q) : 0 < c ∧ 0 < q := by
  obtain ⟨h1, -, h3, -⟩ := h
  constructor <;> grind

/-- Every RXCJ0352 box point has positive contrast and temperature factor. -/
theorem rxcj_box_pos {c q : Rat} (h : RXCJBox c q) : 0 < c ∧ 0 < q := by
  obtain ⟨h1, -, h3, -⟩ := h
  constructor <;> grind

/--
A3667 impedance window on the rounded box: `2139/1000 ≤ z ≤ 36049/10000`. The top is the
exact rounded-box corner product; `3619/1000` would only be a looser valid upper bound.
-/
theorem a3667_impedance_window {c q : Rat}
    (h : A3667Box c q) : 2139 / 1000 ≤ c * q ∧ c * q ≤ 36049 / 10000 := by
  have hb := box_impedance_bounds
    (clo := 31 / 10) (chi := 47 / 10)
    (qlo := 69 / 100) (qhi := 767 / 1000)
    (by grind) (by grind) h
  constructor <;> grind

/--
RXCJ0352 impedance window on the rounded box: the low corner is below matching and the
high corner above it, which is why its sign is open.
-/
theorem rxcj_impedance_window {c q : Rat}
    (h : RXCJBox c q) : 132 / 100 * (678 / 1000) ≤ c * q
      ∧ c * q ≤ 142 / 100 * (864 / 1000) := by
  exact box_impedance_bounds
    (clo := 132 / 100) (chi := 142 / 100)
    (qlo := 678 / 1000) (qhi := 864 / 1000)
    (by grind) (by grind) h

/--
The A3667 rounded-box temperature endpoints are outward rounding, not observational
endpoints: `(69/100)^2` is below the published squared floor `10/21` and `(767/1000)^2`
is above `10/17`. Exact corner attainment below is therefore a statement about the
rounded box, not about the sky.
-/
theorem a3667_endpoints_outward : (69 / 100 : Rat) ^ 2 < 10 / 21
      ∧ (10 / 17 : Rat) < (767 / 1000) ^ 2 := by
  constructor <;> grind

/-! ## Explicit states -/

/--
A single incoming packet on the light side: site `n` carries amplitude `A`, everything
else is zero. Its evolution is the attainment experiment.
-/
@[expose] def spikeState (n : Nat) (A : Rat) : FrontState where
  lightIn := fun i => if i = n then A else 0
  lightOut := fun _ => 0
  denseOut := fun _ => 0
  denseIn := fun _ => 0

/-- A general incoming profile on the light side, no other field present. -/
@[expose] def profileState (f : Nat → Rat) : FrontState where
  lightIn := f
  lightOut := fun _ => 0
  denseOut := fun _ => 0
  denseIn := fun _ => 0

/-- A single incoming packet on the dense side. -/
@[expose] def denseSpikeState (n : Nat) (D : Rat) : FrontState where
  lightIn := fun _ => 0
  lightOut := fun _ => 0
  denseOut := fun _ => 0
  denseIn := fun j => if j = n then D else 0

/--
The steady two-sided stream at impedance ratio `z`: constant incoming amplitudes `A` and
`D`, with the outgoing fields constantly at the interface output. The attainment module
proves it is a fixed point of the evolution.
-/
@[expose] def steadyState (z A D : Rat) : FrontState where
  lightIn := fun _ => A
  lightOut := fun _ => outLight z A D
  denseOut := fun _ => outDense z A D
  denseIn := fun _ => D

/-- The spike packet at its own site carries `A`. -/
theorem spikeState_lightIn_self (n : Nat) (A : Rat) :
    (spikeState n A).lightIn n = A := by
  unfold spikeState
  grind

/-- The spike packet is zero at every other incoming site. -/
theorem spikeState_lightIn_ne {n i : Nat} (A : Rat)
    (h : i ≠ n) : (spikeState n A).lightIn i = 0 := by
  unfold spikeState
  grind

/-- The spike packet has no outgoing or dense field initially. -/
theorem spikeState_other_fields (n : Nat) (A : Rat)
    (i : Nat) : (spikeState n A).lightOut i = 0 ∧ (spikeState n A).denseOut i = 0
      ∧ (spikeState n A).denseIn i = 0 :=
  ⟨rfl, rfl, rfl⟩

/--
Segment energy of a spike inside the segment is exactly `A^2`: the incident energy the
attained reflected and transmitted packets must split.
-/
theorem segmentEnergy_spikeState (p : FrontParams)
    {n N : Nat} (hn : n < N) (A : Rat) :
    segmentEnergy p (spikeState n A) N = A * A := by
  have hsum : ∀ m, sumTo (fun i => (if i = n then A else 0)
        * (if i = n then A else 0)) m = if n < m then A * A else 0 := by
    intro m
    induction m with
    | zero =>
      unfold sumTo; grind
    | succ k ih =>
      unfold sumTo
      rw [ih]
      by_cases hk : k = n
      · subst hk
        grind
      · have h1 : ¬ (n < k + 1 ∧ ¬ n < k) := by
          intro hcon
          exact hk (by omega)
        grind
  unfold segmentEnergy densityLight densityDense
    spikeState
  rw [show sumTo (fun i => (if i = n then A else 0)
        * (if i = n then A else 0) + 0 * 0) N = sumTo (fun i => (if i = n then A else 0)
          * (if i = n then A else 0)) N from by
    congr 1
    funext i
    grind]
  rw [hsum N]
  have hdense : sumTo (fun _ => ((0 : Rat) * 0 + 0 * 0) / impedance p) N = 0 :=
    sumTo_eq_zero_of_forall (fun _ => by grind) N
  rw [hdense]
  grind

end

end LeanPool.ColdFrontEvolution
