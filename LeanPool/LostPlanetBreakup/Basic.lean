/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Lost planet, comet breakup, and gravity hesitance

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known relations and the
specified dynamics. The only numerals are structural
ones already inside those known relations: the escape
relation and the tidal relation carry their own factor,
and fragment splitting is into two pieces per step by
definition of the specified cascade.

Joe's candidate, stated plainly: a planet pushed far
from its sun becomes a lost, dying body, and comets
and meteors are such bodies falling apart for lack of
gravity. This package tests that claim by sign, and
the sign splits it in two.

What falls out of the known relations: solar gravity,
solar tide across the body, and solar flux all fall as
distance grows, while the body's self-gravity and
escape speed do not contain distance at all. So lack
of the sun's gravity cannot break the body in this
model: pushing a bound body farther out strictly
raises its tidal binding margin. Distance alone
stabilizes. That is a proved obstruction to the
literal far-from-the-sun breakup reading, and it also
separates the comet channel: tidal stress and heating
rise inward, so activity that rises toward the sun has
the opposite distance sign from far-loss breakup.

What can break the body in the candidate is gravity
hesitance at its own boundary: effective self-gravity
is the declared self-gravity scaled by `H / (H + sigma)`
for declared cohesion scale `H` and hesitance width
`sigma`. Against a declared internal stress `s`
(rotation, pressure, and cohesion lumped as one
declared input), the binding margin is positive,
zero, or negative exactly as `sigma` is below, at, or
above the threshold `H * (g - s) / s`, which falls out
of the relations and is not assigned. Breakup is
therefore a width crossing, not a distance crossing,
and the two channels are distinguishable by their
distance sign. Whether any physical boundary realizes
this hesitance, and whether any comet or meteor is a
dead planet fragment, remains open and is not claimed.

Known relations used as declared inputs: solar gravity
`G * M / (a * a)`, solar tide across radius `R` as
`2 * G * M * R / (a * a * a)`, flux `L / (a * a)`,
self-gravity `G * m / (R * R)`, escape speed squared
`2 * G * m / R`. No values are assigned to any input;
in particular no Planet Y distance, mass, or orbit
number is used. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 Lean source. Exact `Rat` throughout; no
square root, floating point, or Mathlib.
-/

namespace LeanPool.LostPlanetBreakup

public section

/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg a
  have h2 : a * a ≠ 0 := by
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h3 => exact h h3
    | inr h3 => exact h h3
  grind

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_lt_one_of_lt_of_pos
    {a b : Rat} (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [Rat.div_lt_iff hb]
  grind

theorem div_le_one_of_le_of_pos
    {a b : Rat} (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  by_cases hc : a = b
  · rw [hc]; grind
  · have := div_lt_one_of_lt_of_pos hb
      (show a < b by grind)
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Absolute value, powers, sums -/

/-- Absolute value on `Rat`, by cases on sign. -/
@[expose] def absR (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) :
    absR a = a := by
  simp [absR, h]

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) :
    absR a = -a := by
  by_cases h1 : 0 ≤ a
  · have : a = 0 := by grind
    rw [this]
    simp [absR]
  · simp [absR, h1]

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; exact h
  · rw [absR_of_nonpos (by grind)]; grind

theorem le_absR (a : Rat) : a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_sq (a : Rat) : absR a * absR a = a * a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_mul (a b : Rat) :
    absR (a * b) = absR a * absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absR_of_nonneg (Rat.mul_nonneg ha hb),
      absR_of_nonneg ha, absR_of_nonneg hb]
  · rw [absR_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha (by grind)),
      absR_of_nonneg ha, absR_of_nonpos (by grind : b ≤ 0)]
    grind
  · have hle : a * b ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos hb
        (show a ≤ 0 by grind)
      grind
    rw [absR_of_nonpos hle, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonneg hb]
    grind
  · have h : (0 : Rat) ≤ a * b := by
      have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absR_of_nonneg h, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonpos (by grind : b ≤ 0)]
    grind

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h1 : 0 ≤ a
    · rw [absR_of_nonneg h1] at h; exact h
    · rw [absR_of_nonpos (by grind)] at h; grind
  · intro h; rw [h]; simp [absR]

/-- Rational power by recursion on the exponent. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => a * powR a n

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = a * powR a n := rfl

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_nonneg ha ih

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_pos ha ih

theorem powR_ne_zero {a : Rat} (ha : a ≠ 0) (n : Nat) :
    powR a n ≠ 0 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => exact ha h1
    | inr h1 => exact ih h1

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_lt_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {n : Nat} (hn : 0 < n) : powR a n < 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [powR_succ]
    have hle := powR_le_one ha0 (by grind) k
    have hnn := powR_nonneg ha0 k
    by_cases hk : powR a k = 0
    · rw [hk]; grind
    · have hpos : 0 < powR a k := by grind
      have h := (Rat.mul_lt_mul_right hpos).mpr ha1
      grind

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ]
    constructor
    · intro h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 => exact h1
      | inr h1 =>
        by_cases hk : k = 0
        · rw [hk] at h1; grind [powR]
        · exact (ih (by omega)).mp h1
    · intro h; rw [h]; grind

theorem powR_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : Nat) : powR a n ≤ powR b n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ]
    have hb : 0 ≤ b := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left ih ha
    have h2 := Rat.mul_le_mul_of_nonneg_right hab
      (powR_nonneg hb k)
    grind

theorem powR_strict_mono {a b : Rat} (ha : 0 < a)
    (hab : a < b) {n : Nat} (hn : 0 < n) :
    powR a n < powR b n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ, powR_succ]
    by_cases hk : k = 0
    · rw [hk]; grind [powR]
    · have hlt := ih (by omega)
      have hpos := powR_pos ha k
      have h1 := (Rat.mul_lt_mul_left ha).mpr hlt
      have h2 := (Rat.mul_lt_mul_right
        (powR_pos (by grind : 0 < b) k)).mpr hab
      grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hcast]
    have hnn := nat_cast_nonneg k
    have h1 := Rat.mul_le_mul_of_nonneg_left ih
      (show (0 : Rat) ≤ 1 + x by grind)
    have h2 : (0 : Rat) ≤ k * (x * x) :=
      Rat.mul_nonneg hnn (sq_nonneg x)
    have hexp : (1 + x) * (1 + k * x)
        = 1 + ((k : Rat) + 1) * x + k * (x * x) := by
      grind
    grind

theorem powR_inv {r : Rat} (hr0 : 0 < r) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, ih]
    have hp := powR_pos hr0 k
    have hp' : powR r k ≠ 0 := by grind
    have hr' : r ≠ 0 := by grind
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by grind
  rw [hbase] at hb
  have hpow : powR (1 / r) n = 1 / powR r n :=
    powR_inv hr0 n
  rw [hpow] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have hnn := nat_cast_nonneg n
    have h := Rat.mul_nonneg hnn hx
    grind
  have hp := powR_pos hr0 n
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (by grind : (0 : Rat) ≤ powR r n)
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    grind
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r)) < powR r n := by
      grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := by
  by_cases hr : r = 0
  · exact ⟨1, by rw [hr]; grind [powR]⟩
  · have hrpos : 0 < r := by grind
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((1 / eps) / ((1 - r) / r))
    refine ⟨n, ?_⟩
    have hb := powR_decay_bound hrpos hr1 n
    have hx : (0 : Rat) < (1 - r) / r :=
      div_pos_of_pos_of_pos (by grind) hrpos
    have hnn := nat_cast_nonneg n
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg hnn (by grind : (0 : Rat)
        ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps < 1 + n * ((1 - r) / r) := by
        grind
      have h2 := (Rat.mul_lt_mul_left heps).mpr h1
      have e : eps * (1 / eps) = 1 := by grind
      grind
    grind

/-- Finite sum by recursion on the number of terms. -/
@[expose] def sumR (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem sumR_zero (f : Nat → Rat) : sumR f 0 = 0 := rfl

theorem sumR_succ (f : Nat → Rat) (n : Nat) :
    sumR f (n + 1) = sumR f n + f n := rfl

theorem geometric_sum {a : Rat} (ha : a ≠ 1) (n : Nat) :
    sumR (fun k => powR a k) n
      = (1 - powR a n) / (1 - a) := by
  induction n with
  | zero => grind [sumR, powR]
  | succ k ih =>
    rw [sumR_succ, ih, powR_succ]
    have h : (1 : Rat) - a ≠ 0 := by grind
    grind

theorem sumR_nonneg {f : Nat → Rat}
    (hf : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ sumR f n := by
  induction n with
  | zero => grind [sumR]
  | succ k ih => rw [sumR_succ]; have := hf k; grind

/-! ## Declared known relations

Inputs only. No values are assigned anywhere in this
project; these are the known relations Joe's rule
allows, and everything else falls out of them. -/

/-- Scale height from declared thermal input `T`
(thermal constant absorbed), particle mass `m`, and
surface gravity `g`: `H = T / (m * g)`. -/

theorem div_le_div_of_le {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hlt : b / c < a / c
  · rw [Rat.div_lt_iff hc] at hlt
    have hba : b < a := by
      by_cases h2 : b < a
      · exact h2
      · have h3 := Rat.mul_le_mul_of_nonneg_right
          (show a ≤ b by grind) (show (0 : Rat) ≤ c by grind)
        grind
    grind
  · grind

theorem div_lt_div_of_lt {a b c : Rat} (hc : 0 < c)
    (h : a < b) : a / c < b / c := by
  by_cases hle : b / c ≤ a / c
  · have h1 : b / c * c ≤ a / c * c :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    have e1 : b / c * c = b := by grind
    have e2 : a / c * c = a := by grind
    grind
  · grind

theorem div_anti_of_pos {x a b : Rat} (hx : 0 < x)
    (ha : 0 < a) (hab : a < b) : x / b < x / a := by
  rw [Rat.div_lt_iff (by grind : 0 < b)]
  have hpos : 0 < x / a := div_pos_of_pos_of_pos hx ha
  have h1 := (Rat.mul_lt_mul_left hpos).mpr hab
  have e : x / a * a = x := by grind
  grind

theorem div_nonpos_of_nonneg_of_nonpos {a b : Rat}
    (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ha hb

theorem div_le_anti_of_pos {x a b : Rat} (hx : 0 ≤ x)
    (ha : 0 < a) (hab : a ≤ b) : x / b ≤ x / a := by
  by_cases h : a = b
  · rw [h]; grind
  · by_cases hx0 : x = 0
    · rw [hx0]; grind
    · have := div_anti_of_pos (show 0 < x by grind) ha
        (show a < b by grind)
      grind

theorem mul_le_of_le_of_nonneg {a b c : Rat}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

theorem powR_add (a : Rat) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := by
  induction m with
  | zero => grind [powR]
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h, powR_succ, ih, powR_succ]
    grind

theorem powR_mul_base (a b : Rat) (n : Nat) :
    powR (a * b) n = powR a n * powR b n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ, powR_succ, powR_succ, ih]; grind

theorem powR_ge_one {a : Rat} (ha : 1 ≤ a) (n : Nat) :
    1 ≤ powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h1 := Rat.mul_le_mul_of_nonneg_left ih
      (show (0 : Rat) ≤ a by grind)
    grind

theorem powR_mono_step {a : Rat} (ha : 1 ≤ a) (n : Nat) :
    powR a n ≤ powR a (n + 1) := by
  rw [powR_succ]
  have hp := powR_nonneg (show (0 : Rat) ≤ a by grind) n
  have h1 := Rat.mul_le_mul_of_nonneg_right ha hp
  grind

/-! ## Declared known relations

Inputs only. No values are assigned anywhere in this
project; these are the known relations Joe's rule
allows, and everything else falls out of them. -/

/-- Solar gravity at declared distance `a` from a sun
of declared mass `M`: `G * M / (a * a)`. -/
@[expose] def solarGravity (G M a : Rat) : Rat :=
  G * M / (a * a)

/-- Solar tidal acceleration across a body of declared
radius `R` at distance `a`:
`2 * G * M * R / (a * a * a)`. The factor is the known
relation's own. -/
@[expose] def solarTide (G M R a : Rat) : Rat :=
  2 * G * M * R / (a * a * a)

/-- Solar flux at distance `a` for declared luminosity
input `L`: `L / (a * a)`. Heating and sublimation
proxies are monotone in this declared input. -/
@[expose] def solarFlux (L a : Rat) : Rat :=
  L / (a * a)

/-- The body's self-gravity for declared mass `m` and
radius `R`: `G * m / (R * R)`. Distance does not
appear. -/
@[expose] def selfGravity (G m R : Rat) : Rat :=
  G * m / (R * R)

/-- Escape speed squared from the body:
`2 * G * m / R`. Distance does not appear. -/
@[expose] def escapeSq (G m R : Rat) : Rat :=
  2 * G * m / R

/-- Hesitance fraction at declared cohesion scale `H`
and width `sigma`: `sigma / (H + sigma)`. -/
@[expose] def delta (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Effective gravity fraction under hesitance:
`H / (H + sigma)`. -/
@[expose] def yStar (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Effective self-gravity under hesitance: declared
self-gravity `g` scaled by the effective fraction. -/
@[expose] def effGravity (g H sigma : Rat) : Rat :=
  g * yStar H sigma

/-- Binding margin: effective self-gravity minus
declared internal stress `s`. Positive is bound,
negative is breakup in the candidate. -/
@[expose] def margin (g H sigma s : Rat) : Rat :=
  effGravity g H sigma - s

/-- Breakup threshold width, falling out of the
relations: `H * (g - s) / s`. Not assigned. -/
@[expose] def sigmaStar (g H s : Rat) : Rat :=
  H * (g - s) / s

/-- Tidal binding margin at distance `a`: declared
self-gravity `g` minus solar tide. This is the
distance channel, kept separate from hesitance. -/
@[expose] def tidalMargin (g G M R a : Rat) : Rat :=
  g - solarTide G M R a

theorem solarGravity_pos {G M a : Rat} (hG : 0 < G)
    (hM : 0 < M) (ha : 0 < a) : 0 < solarGravity G M a :=
  div_pos_of_pos_of_pos (Rat.mul_pos hG hM)
    (Rat.mul_pos ha ha)

theorem solarTide_pos {G M R a : Rat} (hG : 0 < G)
    (hM : 0 < M) (hR : 0 < R) (ha : 0 < a) :
    0 < solarTide G M R a := by
  apply div_pos_of_pos_of_pos
  · have h1 := Rat.mul_pos hG hM
    have h2 := Rat.mul_pos h1 hR
    grind
  · exact Rat.mul_pos (Rat.mul_pos ha ha) ha

theorem solarFlux_pos {L a : Rat} (hL : 0 < L)
    (ha : 0 < a) : 0 < solarFlux L a :=
  div_pos_of_pos_of_pos hL (Rat.mul_pos ha ha)

theorem selfGravity_pos {G m R : Rat} (hG : 0 < G)
    (hm : 0 < m) (hR : 0 < R) : 0 < selfGravity G m R :=
  div_pos_of_pos_of_pos (Rat.mul_pos hG hm)
    (Rat.mul_pos hR hR)

theorem escapeSq_pos {G m R : Rat} (hG : 0 < G)
    (hm : 0 < m) (hR : 0 < R) : 0 < escapeSq G m R := by
  apply div_pos_of_pos_of_pos _ hR
  have h1 := Rat.mul_pos hG hm
  grind

theorem tide_eq_gravity_ratio {G M R a : Rat}
    (ha : a ≠ 0) :
    solarTide G M R a
      = 2 * (R / a) * solarGravity G M a := by
  unfold solarTide solarGravity
  grind

theorem escape_eq_twice_self {G m R : Rat} (hR : R ≠ 0) :
    escapeSq G m R = 2 * selfGravity G m R * R := by
  unfold escapeSq selfGravity
  grind

theorem solarGravity_anti {G M a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (ha : 0 < a) (hab : a < b) :
    solarGravity G M b < solarGravity G M a := by
  unfold solarGravity
  apply div_anti_of_pos (Rat.mul_pos hG hM)
    (Rat.mul_pos ha ha)
  have h1 := (Rat.mul_lt_mul_left ha).mpr hab
  have h2 := (Rat.mul_lt_mul_right (show 0 < b by grind)).mpr hab
  grind

theorem solarFlux_anti {L a b : Rat} (hL : 0 < L)
    (ha : 0 < a) (hab : a < b) :
    solarFlux L b < solarFlux L a := by
  unfold solarFlux
  apply div_anti_of_pos hL (Rat.mul_pos ha ha)
  have h1 := (Rat.mul_lt_mul_left ha).mpr hab
  have h2 := (Rat.mul_lt_mul_right (show 0 < b by grind)).mpr hab
  grind

theorem solarTide_anti {G M R a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (hR : 0 < R) (ha : 0 < a) (hab : a < b) :
    solarTide G M R b < solarTide G M R a := by
  unfold solarTide
  have hx : 0 < 2 * G * M * R := by
    have h1 := Rat.mul_pos hG hM
    have h2 := Rat.mul_pos h1 hR
    grind
  apply div_anti_of_pos hx
    (Rat.mul_pos (Rat.mul_pos ha ha) ha)
  have hb : 0 < b := by grind
  have hsq : a * a < b * b := by
    have h1 := (Rat.mul_lt_mul_left ha).mpr hab
    have h2 := (Rat.mul_lt_mul_right hb).mpr hab
    grind
  have h1 := (Rat.mul_lt_mul_left
    (Rat.mul_pos ha ha)).mpr hab
  have h2 := (Rat.mul_lt_mul_right hb).mpr hsq
  grind

theorem tidalMargin_mono {g G M R a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (hR : 0 < R) (ha : 0 < a) (hab : a < b) :
    tidalMargin g G M R a < tidalMargin g G M R b := by
  unfold tidalMargin
  have h := solarTide_anti hG hM hR ha hab
  grind

theorem yStar_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < yStar H sigma :=
  div_pos_of_pos_of_pos hH (by grind)

theorem yStar_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : yStar H sigma ≤ 1 :=
  div_le_one_of_le_of_pos (by grind) (by grind)

theorem yStar_lt_one_iff {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    yStar H sigma < 1 ↔ 0 < sigma := by
  unfold yStar
  constructor
  · intro h
    rw [Rat.div_lt_iff (by grind : 0 < H + sigma)] at h
    grind
  · intro h
    exact div_lt_one_of_lt_of_pos (by grind) (by grind)

theorem delta_nonneg {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 ≤ delta H sigma :=
  div_nonneg_of_nonneg_of_pos hs (by grind)

theorem yStar_add_delta {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    yStar H sigma + delta H sigma = 1 := by
  unfold yStar delta
  have h : H + sigma ≠ 0 := by grind
  grind

theorem effGravity_pos {g H sigma : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effGravity g H sigma :=
  Rat.mul_pos hg (yStar_pos hH hs)

theorem effGravity_le {g H sigma : Rat} (hg : 0 ≤ g)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effGravity g H sigma ≤ g := by
  unfold effGravity
  have h1 := Rat.mul_le_mul_of_nonneg_left
    (yStar_le_one hH hs) hg
  grind

theorem effGravity_lt_iff {g H sigma : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effGravity g H sigma < g ↔ 0 < sigma := by
  unfold effGravity
  constructor
  · intro h
    by_cases hsg : 0 < sigma
    · exact hsg
    · have h0 : sigma = 0 := by grind
      rw [h0] at h
      unfold yStar at h
      have hH' : H ≠ 0 := by grind
      have e : H / (H + 0) = 1 := by grind
      rw [e] at h
      grind
  · intro h
    have hy := (yStar_lt_one_iff hH hs).mpr h
    have h1 := (Rat.mul_lt_mul_left hg).mpr hy
    grind

theorem effGravity_strict_anti {g H s1 s2 : Rat}
    (hg : 0 < g) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h12 : s1 < s2) :
    effGravity g H s2 < effGravity g H s1 := by
  unfold effGravity yStar
  have hy : H / (H + s2) < H / (H + s1) :=
    div_anti_of_pos hH (by grind) (by grind)
  exact (Rat.mul_lt_mul_left hg).mpr hy

theorem margin_eq {g H sigma s : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hstress : 0 < s) :
    margin g H sigma s
      = s * (sigmaStar g H s - sigma) / (H + sigma) := by
  unfold margin effGravity yStar sigmaStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : s ≠ 0 := by grind
  grind

theorem margin_pos_iff {g H sigma s : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hstress : 0 < s) :
    0 < margin g H sigma s ↔ sigma < sigmaStar g H s := by
  rw [margin_eq hH hs hstress]
  constructor
  · intro h
    by_cases hc : sigma < sigmaStar g H s
    · exact hc
    · have hle : s * (sigmaStar g H s - sigma) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by grind) (by grind)
      have hdiv := div_nonpos_of_nonneg_of_nonpos
        (show (0 : Rat) ≤ 1 / (H + sigma) by
          have := div_pos_of_pos_of_pos
            (show (0 : Rat) < 1 by grind) (by grind : 0 < H + sigma)
          grind) hle
      have heq : s * (sigmaStar g H s - sigma) / (H + sigma)
          = (1 / (H + sigma))
            * (s * (sigmaStar g H s - sigma)) := by
        have hne : H + sigma ≠ 0 := by grind
        grind
      grind
  · intro h
    apply div_pos_of_pos_of_pos _ (by grind)
    exact Rat.mul_pos hstress (by grind)

theorem margin_neg_iff {g H sigma s : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hstress : 0 < s) :
    margin g H sigma s < 0 ↔ sigmaStar g H s < sigma := by
  rw [margin_eq hH hs hstress]
  constructor
  · intro h
    by_cases hc : sigmaStar g H s < sigma
    · exact hc
    · have hnn : 0 ≤ s * (sigmaStar g H s - sigma) :=
        Rat.mul_nonneg (by grind) (by grind)
      have hdiv := div_nonneg_of_nonneg_of_pos hnn
        (by grind : 0 < H + sigma)
      grind
  · intro h
    have hneg : s * (sigmaStar g H s - sigma) < 0 := by
      have h1 := Rat.mul_pos hstress
        (show 0 < sigma - sigmaStar g H s by grind)
      grind
    by_cases hc : s * (sigmaStar g H s - sigma) / (H + sigma) < 0
    · exact hc
    · have hge : 0 ≤ s * (sigmaStar g H s - sigma) := by
        by_cases h2 : 0 ≤ s * (sigmaStar g H s - sigma)
        · exact h2
        · exfalso
          have h3 : (0 : Rat)
              < -(s * (sigmaStar g H s - sigma)) / (H + sigma) :=
            div_pos_of_pos_of_pos (by grind) (by grind)
          have heq : -(s * (sigmaStar g H s - sigma)) / (H + sigma)
              = -(s * (sigmaStar g H s - sigma) / (H + sigma)) := by
            have hne : H + sigma ≠ 0 := by grind
            grind
          grind
      grind

theorem margin_zero_iff {g H sigma s : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hstress : 0 < s) :
    margin g H sigma s = 0 ↔ sigma = sigmaStar g H s := by
  have hp : 0 < margin g H sigma s ↔ sigma < sigmaStar g H s :=
    margin_pos_iff hH hs hstress
  have hn : margin g H sigma s < 0 ↔ sigmaStar g H s < sigma :=
    margin_neg_iff hH hs hstress
  constructor
  · intro h
    by_cases hc : sigma = sigmaStar g H s
    · exact hc
    · by_cases hlt : sigma < sigmaStar g H s
      · have := hp.mpr hlt; grind
      · have := hn.mpr (show sigmaStar g H s < sigma by grind)
        grind
  · intro h
    by_cases hc : margin g H sigma s = 0
    · exact hc
    · by_cases hpos : 0 < margin g H sigma s
      · have := hp.mp hpos; grind
      · have := hn.mp (show margin g H sigma s < 0 by grind)
        grind

theorem sigmaStar_pos_iff {g H s : Rat} (hH : 0 < H)
    (hstress : 0 < s) :
    0 < sigmaStar g H s ↔ s < g := by
  unfold sigmaStar
  constructor
  · intro h
    by_cases hc : s < g
    · exact hc
    · have hle : H * (g - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by grind) (by grind)
      have hdiv : H * (g - s) / s ≤ 0 := by
        by_cases h2 : 0 < H * (g - s) / s
        · rw [Rat.lt_div_iff hstress] at h2; grind
        · grind
      grind
  · intro h
    exact div_pos_of_pos_of_pos
      (Rat.mul_pos hH (by grind)) hstress

theorem margin_strict_anti {g H s1 s2 s : Rat}
    (hg : 0 < g) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h12 : s1 < s2) :
    margin g H s2 s < margin g H s1 s := by
  unfold margin
  have h := effGravity_strict_anti hg hH hs1 h12
  grind

/-! ## Mains: known relations, distance sign, threshold -/

/-- Main declaration: the known relations fall out and
distance appears only where it should. Tide is twice
the radius-over-distance ratio times solar gravity;
escape squared is twice self-gravity times radius;
all five quantities are positive on positive inputs;
self-gravity and escape contain no distance, and the
distance ratios are exact inverse squares and cube. -/
theorem known_distance_relations
    {G M m L R a b : Rat} (hG : 0 < G) (hM : 0 < M)
    (hm : 0 < m) (hL : 0 < L) (hR : 0 < R) (ha : 0 < a)
    (hb : 0 < b) :
    solarTide G M R a
        = 2 * (R / a) * solarGravity G M a
      ∧ escapeSq G m R = 2 * selfGravity G m R * R
      ∧ 0 < solarGravity G M a
      ∧ 0 < solarTide G M R a
      ∧ 0 < solarFlux L a
      ∧ 0 < selfGravity G m R
      ∧ 0 < escapeSq G m R
      ∧ solarGravity G M b / solarGravity G M a
          = (a * a) / (b * b)
      ∧ solarFlux L b / solarFlux L a = (a * a) / (b * b)
      ∧ solarTide G M R b / solarTide G M R a
          = (a * a * a) / (b * b * b) := by
  exact ⟨tide_eq_gravity_ratio (by grind),
    escape_eq_twice_self (by grind),
    solarGravity_pos hG hM ha,
    solarTide_pos hG hM hR ha,
    solarFlux_pos hL ha,
    selfGravity_pos hG hm hR,
    escapeSq_pos hG hm hR, by
      unfold solarGravity
      have hp : 0 < G * M := Rat.mul_pos hG hM
      have h1 : G * M ≠ 0 := by grind
      have h2 : a ≠ 0 := by grind
      have h3 : b ≠ 0 := by grind
      grind, by
      unfold solarFlux
      have h1 : L ≠ 0 := by grind
      have h2 : a ≠ 0 := by grind
      have h3 : b ≠ 0 := by grind
      grind, by
      unfold solarTide
      have h1 : 2 * G * M * R ≠ 0 := by
        have hp := Rat.mul_pos (Rat.mul_pos hG hM) hR
        grind
      have h2 : a ≠ 0 := by grind
      have h3 : b ≠ 0 := by grind
      grind⟩

/-- Main declaration: distance alone stabilizes. At a
strictly larger distance solar gravity, solar tide,
and solar flux are all strictly smaller, the tidal
binding margin is strictly larger, and a body bound
against tide at the nearer distance is bound at the
farther one. Lack of the sun's gravity does not break
the body in this model; it protects it. -/
theorem distance_alone_stabilizes
    {g G M L R a b : Rat} (hG : 0 < G) (hM : 0 < M)
    (hL : 0 < L) (hR : 0 < R) (ha : 0 < a) (hab : a < b) :
    solarGravity G M b < solarGravity G M a
      ∧ solarTide G M R b < solarTide G M R a
      ∧ solarFlux L b < solarFlux L a
      ∧ tidalMargin g G M R a < tidalMargin g G M R b
      ∧ (0 < tidalMargin g G M R a
          → 0 < tidalMargin g G M R b)
      ∧ (tidalMargin g G M R b ≤ 0
          → tidalMargin g G M R a < 0) := by
  have hmargin : tidalMargin g G M R a < tidalMargin g G M R b :=
    tidalMargin_mono hG hM hR ha hab
  exact ⟨solarGravity_anti hG hM ha hab,
    solarTide_anti hG hM hR ha hab,
    solarFlux_anti hL ha hab,
    hmargin,
    fun h => by grind,
    fun h => by grind⟩

/-- Main declaration: hesitance breakup is a width
threshold. The margin has the exact threshold form,
is positive, zero, or negative exactly as the width
is below, at, or above `sigmaStar`, the threshold is
positive exactly when internal stress is below
self-gravity, effective gravity is strictly below
self-gravity exactly at positive width, and the margin
strictly falls as width grows. -/
theorem hesitance_breakup_threshold
    {g H sigma s : Rat} (hg : 0 < g) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hstress : 0 < s) :
    margin g H sigma s
        = s * (sigmaStar g H s - sigma) / (H + sigma)
      ∧ (0 < margin g H sigma s
          ↔ sigma < sigmaStar g H s)
      ∧ (margin g H sigma s = 0
          ↔ sigma = sigmaStar g H s)
      ∧ (margin g H sigma s < 0
          ↔ sigmaStar g H s < sigma)
      ∧ (0 < sigmaStar g H s ↔ s < g)
      ∧ (effGravity g H sigma < g ↔ 0 < sigma)
      ∧ effGravity g H sigma ≤ g
      ∧ yStar H sigma + delta H sigma = 1 := by
  exact ⟨margin_eq hH hs hstress,
    margin_pos_iff hH hs hstress,
    margin_zero_iff hH hs hstress,
    margin_neg_iff hH hs hstress,
    sigmaStar_pos_iff hH hstress,
    effGravity_lt_iff hg hH hs,
    effGravity_le (by grind) hH hs,
    yStar_add_delta hH hs⟩

end

end LeanPool.LostPlanetBreakup
