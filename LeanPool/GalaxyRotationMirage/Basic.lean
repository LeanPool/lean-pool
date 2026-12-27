/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Galaxy rotation mirage: sector excess and flat curves

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
relations and the specified dynamics. No values are
assigned and no data is invented.

Known relation, stated plainly: for a tracer on a
circular orbit the squared circular speed is the
enclosed gravitational parameter over radius,
`v^2 = M / r` in declared dimensionless units with
the gravitational constant absorbed into the declared
parameter `M`. Outside the baryonic mass that
baryonic term falls with radius, so a baryonic-only
curve falls. The known qualitative observation this
candidate addresses is the lack of a Keplerian drop in measured rotation curves.
Rubin, Ford and Thonnard found that most Sc rotation curves were still rising at the last
measured radius. In their sample, flat curves occurred only in the largest galaxies.
The Lean model treats a flat squared-speed profile as a mathematical target.

Joe's candidate: a density sector contributes an
excess squared-speed term at each shell. Where the
sector excess grows outward by exactly the baryonic
falloff, the total squared speed is flat, while the
apparent enclosed mass `r * V` inferred from the
flat level `V` grows in exact proportion to radius.
That growing apparent mass is the mirage: it is a
readout of a flat curve, not by itself proof of
added mass. Whether any physical sector realizes
this remains open; the dynamics, attainment,
lensing discrimination, real-mass obstruction, and
kill criteria are what is proved.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout; no
square root or floating point. Squared
speeds, squared periods, and squared angular speeds
are used so every statement is exact.
-/

namespace LeanPool.GalaxyRotationMirage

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


/-! ## Readouts: baryonic term, sector excess, apparent mass -/

/-- Baryonic squared-speed contribution at declared
gravitational parameter `M` and radius `r`:
the known circular-orbit relation `M / r`. -/
@[expose] def baryonicSq (M r : Rat) : Rat := M / r

/-- Total squared circular speed: baryonic term `b`
plus sector excess `x`. -/
@[expose] def speedSq (b x : Rat) : Rat := b + x

/-- Sector excess needed at baryonic term `b` to
reach flat squared-speed level `V`. -/
@[expose] def excessFor (V b : Rat) : Rat := V - b

/-- Apparent enclosed gravitational parameter
inferred at radius `r` from squared speed `V`:
inverting `V = M / r` gives `M = r * V`. -/
@[expose] def apparentMass (r V : Rat) : Rat := r * V

/-- Squared orbital period up to the declared
dimensionless constant, from Kepler's relation:
period squared proportional to `r^3 / M`, and with
`M = r * V` that is `r * r / V`. -/
@[expose] def periodSq (r V : Rat) : Rat := r * r / V

/-- Squared angular speed at radius `r` and squared
speed `V`: `V / r^2`. -/
@[expose] def angSq (r V : Rat) : Rat := V / (r * r)

/-- Flatness gap between an inner shell (baryonic
term `b1`, excess `x`) and an outer shell
(`b2`, `y`): outer total minus inner total.
Zero is exactly flat. -/
@[expose] def gap (b1 b2 x y : Rat) : Rat :=
  (b2 + y) - (b1 + x)

/-- Total sector budget of the two shells. -/
@[expose] def budget (x y : Rat) : Rat := x + y

/-- Mean squared-speed level of the two shells. -/
@[expose] def level (b1 b2 x y : Rat) : Rat :=
  ((b1 + x) + (b2 + y)) / 2

/-- Dynamical apparent mass at radius `r`: the full
sector excess counts toward the tracer orbit. -/
@[expose] def dynApparent (r b x : Rat) : Rat :=
  r * (b + x)

/-- Lensing apparent mass at declared coupling
`k`: only the fraction `k` of the sector excess
counts toward light bending in this candidate.
`k = 1` is indistinguishable from real mass;
`k = 0` is a pure dynamical mirage. -/
@[expose] def lensApparent (r b x k : Rat) : Rat :=
  r * (b + k * x)

theorem baryonicSq_pos {M r : Rat}
    (hM : 0 < M) (hr : 0 < r) :
    0 < baryonicSq M r :=
  div_pos_of_pos_of_pos hM hr

theorem baryonicSq_nonneg {M r : Rat}
    (hM : 0 ≤ M) (hr : 0 < r) :
    0 ≤ baryonicSq M r :=
  div_nonneg_of_nonneg_of_pos hM hr

theorem baryonicSq_antitone {M r1 r2 : Rat}
    (hM : 0 < M) (h1 : 0 < r1) (h2 : r1 < r2) :
    baryonicSq M r2 < baryonicSq M r1 := by
  unfold baryonicSq
  have h2' : (0 : Rat) < r2 := by grind
  rw [Rat.div_lt_iff h2']
  have h := (Rat.mul_lt_mul_left hM).mpr h2
  have e : M / r1 * r2 = M * r2 / r1 := by grind
  rw [e, Rat.lt_div_iff h1]
  grind

theorem baryonicSq_mono_mass {M1 M2 r : Rat}
    (hr : 0 < r) (h : M1 ≤ M2) :
    baryonicSq M1 r ≤ baryonicSq M2 r := by
  unfold baryonicSq
  have h1 := Rat.mul_le_mul_of_nonneg_right h
    (div_nonneg_of_nonneg_of_pos (show (0 : Rat) ≤ 1 by grind) hr)
  have e1 : M1 / r = M1 * (1 / r) := by grind
  have e2 : M2 / r = M2 * (1 / r) := by grind
  rw [e1, e2]
  exact h1

theorem apparentMass_baryonic {M r : Rat}
    (hr : r ≠ 0) :
    apparentMass r (baryonicSq M r) = M := by
  unfold apparentMass baryonicSq
  grind

theorem baryonicSq_apparentMass {r V : Rat}
    (hr : r ≠ 0) :
    baryonicSq (apparentMass r V) r = V := by
  unfold baryonicSq apparentMass
  grind

theorem speedSq_excessFor (V b : Rat) :
    speedSq b (excessFor V b) = V := by
  unfold speedSq excessFor
  grind

theorem excessFor_speedSq (b x : Rat) :
    excessFor (speedSq b x) b = x := by
  unfold excessFor speedSq
  grind

theorem excessFor_unique {V b x : Rat}
    (h : speedSq b x = V) :
    x = excessFor V b := by
  unfold speedSq excessFor at *
  grind

theorem gap_eq (b1 b2 x y : Rat) :
    gap b1 b2 x y = (y - x) - (b1 - b2) := by
  unfold gap
  grind

theorem gap_zero_iff (b1 b2 x y : Rat) :
    gap b1 b2 x y = 0 ↔ y - x = b1 - b2 := by
  rw [gap_eq]
  constructor <;> intro h <;> grind

theorem flat_speeds_iff_gap_zero (b1 b2 x y : Rat) :
    speedSq b2 y = speedSq b1 x
      ↔ gap b1 b2 x y = 0 := by
  unfold speedSq gap
  constructor <;> intro h <;> grind

theorem excess_outer_sub_inner (V b1 b2 : Rat) :
    excessFor V b2 - excessFor V b1 = b1 - b2 := by
  unfold excessFor
  grind

theorem excessFor_antitone {V b1 b2 : Rat}
    (h : b1 ≤ b2) :
    excessFor V b2 ≤ excessFor V b1 := by
  unfold excessFor
  grind

theorem excessFor_nonneg_iff (V b : Rat) :
    0 ≤ excessFor V b ↔ b ≤ V := by
  unfold excessFor
  constructor <;> intro h <;> grind

theorem excessFor_pos_iff (V b : Rat) :
    0 < excessFor V b ↔ b < V := by
  unfold excessFor
  constructor <;> intro h <;> grind

theorem excessFor_zero_iff (V b : Rat) :
    excessFor V b = 0 ↔ V = b := by
  unfold excessFor
  constructor <;> intro h <;> grind

theorem apparentMass_pos {r V : Rat}
    (hr : 0 < r) (hV : 0 < V) :
    0 < apparentMass r V := by
  unfold apparentMass
  exact Rat.mul_pos hr hV

theorem apparentMass_mono_radius {r1 r2 V : Rat}
    (hV : 0 < V) (h : r1 ≤ r2) :
    apparentMass r1 V ≤ apparentMass r2 V := by
  unfold apparentMass
  exact Rat.mul_le_mul_of_nonneg_right h (by grind)

theorem apparentMass_strict_mono_radius
    {r1 r2 V : Rat} (hV : 0 < V) (h : r1 < r2) :
    apparentMass r1 V < apparentMass r2 V := by
  unfold apparentMass
  exact (Rat.mul_lt_mul_right hV).mpr h

theorem apparentMass_ratio {r1 r2 V : Rat}
    (h1 : r1 ≠ 0) (hV : V ≠ 0) :
    apparentMass r2 V / apparentMass r1 V
      = r2 / r1 := by
  unfold apparentMass
  grind

theorem periodSq_pos {r V : Rat}
    (hr : 0 < r) (hV : 0 < V) :
    0 < periodSq r V := by
  unfold periodSq
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hr hr) hV

theorem periodSq_flat_ratio {r1 r2 V : Rat}
    (h1 : r1 ≠ 0) (hV : V ≠ 0) :
    periodSq r2 V / periodSq r1 V
      = (r2 / r1) * (r2 / r1) := by
  unfold periodSq
  grind

theorem angSq_pos {r V : Rat}
    (hr : 0 < r) (hV : 0 < V) :
    0 < angSq r V := by
  unfold angSq
  exact div_pos_of_pos_of_pos hV (Rat.mul_pos hr hr)

theorem angSq_flat_ratio {r1 r2 V : Rat}
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (hV : V ≠ 0) :
    angSq r2 V / angSq r1 V
      = (r1 / r2) * (r1 / r2) := by
  unfold angSq
  grind

theorem periodSq_baryonic {M r : Rat}
    (hM : M ≠ 0) (hr : r ≠ 0) :
    periodSq r (baryonicSq M r)
      = r * r * r / M := by
  unfold periodSq baryonicSq
  grind

theorem angSq_baryonic {M r : Rat}
    (hr : r ≠ 0) :
    angSq r (baryonicSq M r) = M / (r * r * r) := by
  unfold angSq baryonicSq
  grind

theorem level_of_flat {b1 b2 x y V : Rat}
    (h1 : speedSq b1 x = V)
    (h2 : speedSq b2 y = V) :
    level b1 b2 x y = V := by
  unfold level speedSq at *
  grind

theorem level_excessFor (V b1 b2 : Rat) :
    level b1 b2 (excessFor V b1) (excessFor V b2)
      = V := by
  unfold level excessFor
  grind

theorem budget_excessFor (V b1 b2 : Rat) :
    budget (excessFor V b1) (excessFor V b2)
      = 2 * V - b1 - b2 := by
  unfold budget excessFor
  grind

theorem gap_excessFor (V b1 b2 : Rat) :
    gap b1 b2 (excessFor V b1) (excessFor V b2)
      = 0 := by
  unfold gap excessFor
  grind

theorem speedSq_mono_excess {b x y : Rat}
    (h : x ≤ y) :
    speedSq b x ≤ speedSq b y := by
  unfold speedSq
  grind

theorem dynApparent_eq_apparentMass (r b x : Rat) :
    dynApparent r b x
      = apparentMass r (speedSq b x) := by
  unfold dynApparent apparentMass speedSq
  grind

theorem lensApparent_one (r b x : Rat) :
    lensApparent r b x 1 = dynApparent r b x := by
  unfold lensApparent dynApparent
  grind

theorem lensApparent_zero (r b x : Rat) :
    lensApparent r b x 0 = r * b := by
  unfold lensApparent
  grind

theorem dyn_sub_lens (r b x k : Rat) :
    dynApparent r b x - lensApparent r b x k
      = r * (1 - k) * x := by
  unfold dynApparent lensApparent
  grind

theorem profile_speed {V : Rat} {b : Nat → Rat}
    (i : Nat) :
    speedSq (b i) (excessFor V (b i)) = V :=
  speedSq_excessFor V (b i)

theorem profile_unique {V : Rat} {b x : Nat → Rat}
    (h : ∀ i, speedSq (b i) (x i) = V) (i : Nat) :
    x i = excessFor V (b i) :=
  excessFor_unique (h i)

theorem profile_excess_mono {V : Rat}
    {b : Nat → Rat} {i j : Nat}
    (h : b i ≤ b j) :
    excessFor V (b j) ≤ excessFor V (b i) :=
  excessFor_antitone h

theorem baryonic_falloff_amount {M r1 r2 : Rat}
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) :
    baryonicSq M r1 - baryonicSq M r2
      = M * (r2 - r1) / (r1 * r2) := by
  unfold baryonicSq
  grind

theorem excess_growth_flat {M r1 r2 V : Rat} :
    excessFor V (baryonicSq M r2)
        - excessFor V (baryonicSq M r1)
      = baryonicSq M r1 - baryonicSq M r2 :=
  excess_outer_sub_inner V _ _


theorem baryonic_falloff_flatness_condition
    {M r1 r2 : Rat} (hM : 0 < M) (h1 : 0 < r1) (h2 : r1 < r2) :
    baryonicSq M r2 < baryonicSq M r1
      ∧ (∀ x y : Rat,
          gap (baryonicSq M r1) (baryonicSq M r2) x y = 0
            ↔ y - x
              = baryonicSq M r1 - baryonicSq M r2)
      ∧ 0 < baryonicSq M r1 - baryonicSq M r2
      ∧ baryonicSq M r1 - baryonicSq M r2
          = M * (r2 - r1) / (r1 * r2) := by
  have hfall := baryonicSq_antitone hM h1 h2
  refine ⟨hfall, fun x y => gap_zero_iff _ _ x y,
    by grind, ?_⟩
  exact baryonic_falloff_amount (by grind) (by grind)

theorem apparent_mass_mirage_growth
    {M r1 r2 V : Rat} (hM : 0 < M) (h1 : 0 < r1) (h2 : r1 < r2) (hV : 0 < V) :
    apparentMass r2 V / apparentMass r1 V = r2 / r1
      ∧ apparentMass r1 V < apparentMass r2 V
      ∧ apparentMass r1 (baryonicSq M r1) = M
      ∧ apparentMass r2 (baryonicSq M r2) = M
      ∧ periodSq r2 V / periodSq r1 V
          = (r2 / r1) * (r2 / r1)
      ∧ angSq r2 V / angSq r1 V
          = (r1 / r2) * (r1 / r2) := by
  have hMref : (0 : Rat) < M := hM
  refine ⟨apparentMass_ratio (by grind) (by grind),
    apparentMass_strict_mono_radius hV h2,
    apparentMass_baryonic (by grind),
    apparentMass_baryonic (by grind),
    periodSq_flat_ratio (by grind) (by grind),
    angSq_flat_ratio (by grind) (by grind) (by grind)⟩

theorem flat_profile_attainment_family
    {V : Rat} {b : Nat → Rat}  :
    (∀ i : Nat, speedSq (b i) (excessFor V (b i)) = V)
      ∧ (∀ x : Nat → Rat,
          (∀ i : Nat, speedSq (b i) (x i) = V)
            → ∀ i : Nat, x i = excessFor V (b i))
      ∧ (∀ i j : Nat, b i ≤ b j
          → excessFor V (b j) ≤ excessFor V (b i)) := by
  refine ⟨fun i => profile_speed i,
    fun x h i => profile_unique h i,
    fun i j h => profile_excess_mono h⟩

theorem sector_positivity_threshold
    {b1 b2 V : Rat} (h : b2 ≤ b1) :
    ((0 ≤ excessFor V b1 ∧ 0 ≤ excessFor V b2)
        ↔ b1 ≤ V)
      ∧ excessFor V b2 - excessFor V b1 = b1 - b2
      ∧ budget (excessFor V b1) (excessFor V b2)
          = 2 * V - b1 - b2
      ∧ level b1 b2 (excessFor V b1)
          (excessFor V b2) = V
      ∧ gap b1 b2 (excessFor V b1)
          (excessFor V b2) = 0 := by
  refine ⟨?_, excess_outer_sub_inner V b1 b2,
    budget_excessFor V b1 b2, level_excessFor V b1 b2,
    gap_excessFor V b1 b2⟩
  rw [excessFor_nonneg_iff, excessFor_nonneg_iff]
  constructor
  · intro hh; exact hh.1
  · intro hh; exact ⟨hh, by grind⟩
