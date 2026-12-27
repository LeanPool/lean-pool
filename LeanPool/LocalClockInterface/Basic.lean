/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Local clock interface: width softens the depth a clock feels

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
clock relation and the specified dynamics. No values
are assigned and no data is invented.

Known relation, stated plainly: a clock deeper in a
gravitational potential runs slower. In declared
units the squared local clock rate is one minus the
potential depth, the depth absorbing every constant
of the known relation so no constant is assigned
here; the square is carried throughout so no root
is ever taken. The known qualitative record this
candidate addresses is that the rate difference is
measured (Pound and Rebka 1960, cited qualitatively
only in the card and formalization, no measured
value used anywhere).

Joe's candidate: density is the sector and sigma is
the interface width, so the depth a local clock
feels is not the sharp sector depth `u` but the
effective depth `u * H / (H + sigma)`, where `H` is
a declared interface scale. The hesitance fraction
`sigma / (H + sigma)` of the depth is held back:
the clock runs faster than sharp, deeper still runs
slower, wider runs faster, the squared redshift
between two clocks is the ratio of squared rates,
three clocks close exactly around any loop, an
absolute squared-rate readout identifies width at known depth and scale.
The deficit ratio cancels width. A measured squared redshift ratio can
recover width at two known depths and scale. A wide enough interface
keeps the squared rate positive past the sharp
stopping depth. Whether any physical interface
realizes the width remains open; ordering,
identification, evolution, attainment, obstructions,
and kill criteria are what is proved.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout; no
square root or floating point.
-/

namespace LeanPool.LocalClockInterface

public section

/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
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

/-! ## Absolute value and powers -/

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

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < absR a := by
  have h1 := absR_nonneg a
  by_cases h2 : absR a = 0
  · by_cases h3 : 0 ≤ a
    · rw [absR_of_nonneg h3] at h2; exact absurd h2 h
    · rw [absR_of_nonpos (by grind)] at h2
      exact absurd (by grind : a = 0) h
  · grind

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h1 : 0 ≤ a
    · rw [absR_of_nonneg h1] at h; exact h
    · rw [absR_of_nonpos (by grind)] at h; grind
  · intro h; rw [h]; simp [absR]

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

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

/-- Rational exponentiation in the project’s original notation. -/
@[expose] def powR (a : Rat) (n : Nat) : Rat := a ^ n

theorem powR_zero (a : Rat) : powR a 0 = 1 := Rat.pow_zero a

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = a * powR a n := by
  simpa only [powR, Rat.mul_comm] using Rat.pow_succ a n

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := Rat.pow_nonneg ha

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < powR a n := Rat.pow_pos ha

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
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

theorem absR_powR (a : Rat) (n : Nat) :
    absR (powR a n) = powR (absR a) n := by
  induction n with
  | zero => rw [powR_zero, powR_zero, absR_of_nonneg (by grind)]
  | succ k ih => rw [powR_succ, powR_succ, absR_mul, ih]

theorem powR_add (a : Rat) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := by
  induction m with
  | zero => grind [powR]
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h, powR_succ, powR_succ, ih]
    grind

theorem powR_le_of_le_add {a : Rat} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (m n : Nat) :
    powR a (m + n) ≤ powR a m := by
  rw [powR_add]
  have h1 := powR_nonneg ha0 m
  have h2 := powR_le_one ha0 ha1 n
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 h1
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
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by grind
  rw [hbase] at hb
  rw [powR_inv hr0 n] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have h := Rat.mul_nonneg (nat_cast_nonneg n) hx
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
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg (nat_cast_nonneg n)
        (by grind : (0 : Rat) ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps < 1 + n * ((1 - r) / r) := by
        grind
      rw [Rat.div_lt_iff heps] at h1
      grind
    grind


/-! ## The candidate: effective depth and squared clock rate -/

/-- Hesitance fraction of the interface: the share of
the sharp depth held back by the width. -/
@[expose] def hesitance (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Effective depth a local clock feels: sharp depth
scaled down by the interface. -/
@[expose] def effDepth (u H sigma : Rat) : Rat :=
  u * H / (H + sigma)

/-- Squared local clock rate at effective depth. The
square is carried so no root is taken. -/
@[expose] def rateSq (u H sigma : Rat) : Rat :=
  1 - effDepth u H sigma

/-- Sharp-boundary squared rate at the bare depth. -/
@[expose] def sharpRateSq (u : Rat) : Rat := 1 - u

/-- Squared redshift of a signal sent from the deeper
clock to the shallower: ratio of squared rates, so
no root is taken. -/
@[expose] def redshiftSq (deep shallow H sigma : Rat) :
    Rat :=
  rateSq shallow H sigma / rateSq deep H sigma

/-- Width recovered from an absolute squared-rate
readout `r` at known depth and scale. -/
@[expose] def recoveredSigma (u H r : Rat) : Rat :=
  H * (u - (1 - r)) / (1 - r)

/-- Depth recovered from an absolute squared-rate
readout at known scale and width. -/
@[expose] def recoveredDepth (H sigma r : Rat) : Rat :=
  (1 - r) * (H + sigma) / H

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    by_cases he : a / b = c / d
    · have hbne : b ≠ 0 := by grind
      have hdne : d ≠ 0 := by grind
      have : a * d = c * b := by grind
      grind
    · have hlt : a / b < c / d := by grind
      have := (div_lt_div_of_pos hb hd).mp hlt
      grind
  · intro h
    by_cases he : a * d = c * b
    · have hbne : b ≠ 0 := by grind
      have hdne : d ≠ 0 := by grind
      have : a / b = c / d := by grind
      grind
    · have hlt : a * d < c * b := by grind
      have := (div_lt_div_of_pos hb hd).mpr hlt
      grind

theorem hesitance_nonneg {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ hesitance H sigma := by
  unfold hesitance
  exact div_nonneg_of_nonneg_of_pos hs (by grind)

theorem hesitance_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < hesitance H sigma := by
  unfold hesitance
  exact div_pos_of_pos_of_pos hs (by grind)

theorem hesitance_lt_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance H sigma < 1 := by
  unfold hesitance
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < H + sigma)]
  grind

theorem hesitance_eq_zero_iff {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance H sigma = 0 ↔ sigma = 0 := by
  unfold hesitance
  constructor
  · intro h
    have hne : H + sigma ≠ 0 := by grind
    grind
  · intro h
    rw [h]
    grind

theorem hesitance_add_complement {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance H sigma + H / (H + sigma) = 1 := by
  unfold hesitance
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem hesitance_half {H : Rat} (hH : 0 < H) :
    hesitance H H = 1 / 2 := by
  unfold hesitance
  have hne : H + H ≠ 0 := by grind
  grind

theorem hesitance_mono_sigma {H s1 s2 : Rat}
    (hH : 0 < H) (hs1 : 0 ≤ s1) (h : s1 < s2) :
    hesitance H s1 < hesitance H s2 := by
  unfold hesitance
  have h1 : (0 : Rat) < H + s1 := by grind
  have h2 : (0 : Rat) < H + s2 := by grind
  rw [div_lt_div_of_pos h1 h2]
  have hmul := Rat.mul_lt_mul_of_pos_right h hH
  grind

theorem hesitance_anti_scale {H1 H2 sigma : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (h : H1 < H2) :
    hesitance H2 sigma < hesitance H1 sigma := by
  unfold hesitance
  have h1 : (0 : Rat) < H1 + sigma := by grind
  have h2 : (0 : Rat) < H2 + sigma := by grind
  rw [div_lt_div_of_pos h2 h1]
  have hmul := Rat.mul_lt_mul_of_pos_right h hs
  grind

theorem effDepth_nonneg {u H sigma : Rat}
    (hu : 0 ≤ u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ effDepth u H sigma := by
  unfold effDepth
  exact div_nonneg_of_nonneg_of_pos
    (Rat.mul_nonneg hu (by grind)) (by grind)

theorem effDepth_pos {u H sigma : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effDepth u H sigma := by
  unfold effDepth
  exact div_pos_of_pos_of_pos (Rat.mul_pos hu hH)
    (by grind)

theorem effDepth_zero_depth (H sigma : Rat) :
    effDepth 0 H sigma = 0 := by
  unfold effDepth
  grind

theorem effDepth_zero_width {u H : Rat} (hH : 0 < H) :
    effDepth u H 0 = u := by
  unfold effDepth
  have hne : H ≠ 0 := by grind
  grind

theorem effDepth_lt_depth {u H sigma : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 < sigma) :
    effDepth u H sigma < u := by
  unfold effDepth
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < H + sigma)]
  have hmul := Rat.mul_lt_mul_of_pos_left hs hu
  grind

theorem effDepth_le_depth {u H sigma : Rat}
    (hu : 0 ≤ u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effDepth u H sigma ≤ u := by
  by_cases h1 : u = 0
  · rw [h1, effDepth_zero_depth]
    grind
  · by_cases h2 : sigma = 0
    · rw [h2, effDepth_zero_width hH]
      grind
    · have := effDepth_lt_depth
        (show (0 : Rat) < u by grind) hH
        (show (0 : Rat) < sigma by grind)
      grind

theorem effDepth_eq_depth_iff {u H sigma : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effDepth u H sigma = u ↔ sigma = 0 := by
  constructor
  · intro h
    by_cases hne : sigma = 0
    · exact hne
    · have hlt := effDepth_lt_depth hu hH
        (show (0 : Rat) < sigma by grind)
      grind
  · intro h
    rw [h, effDepth_zero_width hH]

theorem effDepth_held_back {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    u - effDepth u H sigma = u * hesitance H sigma := by
  unfold effDepth hesitance
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem effDepth_complement {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effDepth u H sigma
      = u * (1 - hesitance H sigma) := by
  have h := effDepth_held_back (u := u) hH hs
  grind

theorem effDepth_mono_depth {u1 u2 H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : u1 < u2) :
    effDepth u1 H sigma < effDepth u2 H sigma := by
  unfold effDepth
  have hpos : (0 : Rat) < H + sigma := by grind
  rw [div_lt_div_of_pos hpos hpos]
  have hmul := Rat.mul_lt_mul_of_pos_right h hH
  have hmul2 := Rat.mul_lt_mul_of_pos_right hmul hpos
  grind

theorem effDepth_le_of_depth_le {u1 u2 H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : u1 ≤ u2) :
    effDepth u1 H sigma ≤ effDepth u2 H sigma := by
  by_cases he : u1 = u2
  · rw [he]
    grind
  · have := effDepth_mono_depth hH hs
      (show u1 < u2 by grind)
    grind

theorem effDepth_anti_sigma {u H s1 s2 : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h : s1 < s2) :
    effDepth u H s2 < effDepth u H s1 := by
  unfold effDepth
  have h1 : (0 : Rat) < H + s1 := by grind
  have h2 : (0 : Rat) < H + s2 := by grind
  rw [div_lt_div_of_pos h2 h1]
  have hmul := Rat.mul_pos hu hH
  have hmul2 := Rat.mul_lt_mul_of_pos_left h hmul
  grind

theorem effDepth_mono_scale {u H1 H2 sigma : Rat}
    (hu : 0 < u) (hH1 : 0 < H1) (hs : 0 < sigma)
    (h : H1 < H2) :
    effDepth u H1 sigma < effDepth u H2 sigma := by
  unfold effDepth
  have h1 : (0 : Rat) < H1 + sigma := by grind
  have h2 : (0 : Rat) < H2 + sigma := by grind
  rw [div_lt_div_of_pos h1 h2]
  have hmul := Rat.mul_lt_mul_of_pos_right h hs
  have hmul2 := Rat.mul_lt_mul_of_pos_left hmul hu
  grind

theorem effDepth_ratio {u1 u2 H sigma : Rat}
    (hu2 : u2 ≠ 0) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effDepth u1 H sigma / effDepth u2 H sigma
      = u1 / u2 := by
  unfold effDepth
  have hne : H + sigma ≠ 0 := by grind
  have hHne : H ≠ 0 := by grind
  grind

theorem effDepth_scaling {u H sigma t : Rat}
    (ht : 0 < t) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effDepth u (t * H) (t * sigma)
      = effDepth u H sigma := by
  unfold effDepth
  have hne : H + sigma ≠ 0 := by grind
  have htne : t ≠ 0 := by grind
  grind

theorem hesitance_scaling {H sigma t : Rat}
    (ht : 0 < t) (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance (t * H) (t * sigma) = hesitance H sigma := by
  unfold hesitance
  have hne : H + sigma ≠ 0 := by grind
  have htne : t ≠ 0 := by grind
  grind

theorem effDepth_half_width {u H : Rat} (hH : 0 < H) :
    effDepth u H H = u / 2 := by
  unfold effDepth
  have hne : H + H ≠ 0 := by grind
  grind

theorem rateSq_le_one {u H sigma : Rat}
    (hu : 0 ≤ u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u H sigma ≤ 1 := by
  unfold rateSq
  have := effDepth_nonneg hu hH hs
  grind

theorem rateSq_lt_one {u H sigma : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u H sigma < 1 := by
  unfold rateSq
  have := effDepth_pos hu hH hs
  grind

theorem rateSq_zero_depth (H sigma : Rat) :
    rateSq 0 H sigma = 1 := by
  unfold rateSq
  rw [effDepth_zero_depth]
  grind

theorem rateSq_zero_width {u H : Rat} (hH : 0 < H) :
    rateSq u H 0 = sharpRateSq u := by
  unfold rateSq sharpRateSq
  rw [effDepth_zero_width hH]

theorem rateSq_gt_sharp {u H sigma : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 < sigma) :
    sharpRateSq u < rateSq u H sigma := by
  unfold rateSq sharpRateSq
  have := effDepth_lt_depth hu hH hs
  grind

theorem rateSq_ge_sharp {u H sigma : Rat}
    (hu : 0 ≤ u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpRateSq u ≤ rateSq u H sigma := by
  unfold rateSq sharpRateSq
  have := effDepth_le_depth hu hH hs
  grind

theorem rateSq_gain_exact {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u H sigma - sharpRateSq u
      = u * hesitance H sigma := by
  unfold rateSq sharpRateSq
  have h := effDepth_held_back (u := u) hH hs
  grind

theorem deficit_eq {u H sigma : Rat} :
    1 - rateSq u H sigma = effDepth u H sigma := by
  unfold rateSq
  grind

theorem rateSq_anti_depth {u1 u2 H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : u1 < u2) :
    rateSq u2 H sigma < rateSq u1 H sigma := by
  unfold rateSq
  have := effDepth_mono_depth hH hs h
  grind

theorem rateSq_mono_sigma {u H s1 s2 : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h : s1 < s2) :
    rateSq u H s1 < rateSq u H s2 := by
  unfold rateSq
  have := effDepth_anti_sigma hu hH hs1 h
  grind

theorem rateSq_anti_scale {u H1 H2 sigma : Rat}
    (hu : 0 < u) (hH1 : 0 < H1) (hs : 0 < sigma)
    (h : H1 < H2) :
    rateSq u H2 sigma < rateSq u H1 sigma := by
  unfold rateSq
  have := effDepth_mono_scale hu hH1 hs h
  grind

theorem rateSq_eq_one_iff {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u H sigma = 1 ↔ u = 0 := by
  unfold rateSq effDepth
  constructor
  · intro h
    have hne : H + sigma ≠ 0 := by grind
    have hHne : H ≠ 0 := by grind
    grind
  · intro h
    rw [h]
    grind

/-- Main: width softens the depth a clock feels. The
effective depth is below the sharp depth, the squared
rate is above the sharp squared rate by exactly the
held-back share, the deficit is the effective depth,
and the hesitance fraction lies strictly below one. -/
theorem rate_softening
    {u H sigma : Rat} (hu : 0 < u) (hH : 0 < H)
    (hs : 0 < sigma) :
    effDepth u H sigma < u
      ∧ sharpRateSq u < rateSq u H sigma
      ∧ rateSq u H sigma - sharpRateSq u
        = u * hesitance H sigma
      ∧ 1 - rateSq u H sigma = effDepth u H sigma
      ∧ effDepth u H sigma
        = u * (1 - hesitance H sigma)
      ∧ 0 < hesitance H sigma
      ∧ hesitance H sigma < 1
      ∧ rateSq u H sigma < 1 := by
  refine ⟨effDepth_lt_depth hu hH hs,
    rateSq_gt_sharp hu hH hs,
    rateSq_gain_exact hH (by grind), deficit_eq,
    effDepth_complement hH (by grind),
    hesitance_pos hH hs,
    hesitance_lt_one hH (by grind),
    rateSq_lt_one hu hH (by grind)⟩

/-- Main: ordering is exact. Deeper runs slower,
wider runs faster, larger scale runs slower toward
sharp, and equal depth at equal width and scale is
the only way two squared rates agree across depths. -/
theorem depth_ordering
    {u1 u2 H H2 s1 s2 : Rat} (hu1 : 0 < u1)
    (hH : 0 < H) (hs1 : 0 < s1) (hdepth : u1 < u2)
    (hwidth : s1 < s2) (hscale : H < H2) :
    rateSq u2 H s1 < rateSq u1 H s1
      ∧ rateSq u1 H s1 < rateSq u1 H s2
      ∧ rateSq u1 H2 s1 < rateSq u1 H s1
      ∧ effDepth u1 H s1 < effDepth u2 H s1
      ∧ hesitance H s1 < hesitance H s2
      ∧ hesitance H2 s1 < hesitance H s1
      ∧ (rateSq u1 H s1 = rateSq u2 H s1 ↔ u1 = u2) := by
  refine ⟨rateSq_anti_depth hH (by grind) hdepth,
    rateSq_mono_sigma hu1 hH (by grind) hwidth,
    rateSq_anti_scale hu1 hH hs1 hscale,
    effDepth_mono_depth hH (by grind) hdepth,
    hesitance_mono_sigma hH (by grind) hwidth,
    hesitance_anti_scale hH hs1 hscale, ?_⟩
  constructor
  · intro h
    by_cases hne : u1 = u2
    · exact hne
    · have hlt := rateSq_anti_depth (H := H)
        (sigma := s1) hH (by grind) hdepth
      grind
  · intro h
    rw [h]

theorem redshiftSq_eq {deep shallow H sigma : Rat} :
    redshiftSq deep shallow H sigma
      = rateSq shallow H sigma
        / rateSq deep H sigma := rfl

theorem redshiftSq_self {u H sigma : Rat}
    (hr : rateSq u H sigma ≠ 0) :
    redshiftSq u u H sigma = 1 := by
  unfold redshiftSq
  grind

theorem redshiftSq_gt_one {deep shallow H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : shallow < deep)
    (hr : 0 < rateSq deep H sigma) :
    1 < redshiftSq deep shallow H sigma := by
  unfold redshiftSq
  rw [Rat.lt_div_iff hr]
  have hlt := rateSq_anti_depth hH hs h
  grind

theorem redshiftSq_lt_one {deep shallow H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : deep < shallow)
    (hr : 0 < rateSq deep H sigma) :
    redshiftSq deep shallow H sigma < 1 := by
  unfold redshiftSq
  rw [Rat.div_lt_iff hr]
  have hlt := rateSq_anti_depth hH hs h
  grind

theorem redshiftSq_reciprocal
    {u1 u2 H sigma : Rat}
    (h1 : rateSq u1 H sigma ≠ 0)
    (h2 : rateSq u2 H sigma ≠ 0) :
    redshiftSq u1 u2 H sigma
      * redshiftSq u2 u1 H sigma = 1 := by
  unfold redshiftSq
  grind

theorem redshiftSq_softened {deep shallow H sigma : Rat}
    (_hdeep : 0 < deep) (_hshallow : 0 ≤ shallow)
    (hH : 0 < H) (hs : 0 < sigma)
    (h : shallow < deep)
    (hr : 0 < rateSq deep H sigma)
    (hsharp : 0 < sharpRateSq deep) :
    redshiftSq deep shallow H sigma
      < sharpRateSq shallow / sharpRateSq deep := by
  unfold redshiftSq sharpRateSq rateSq effDepth
  have hpos : (0 : Rat) < H + sigma := by grind
  have hne : H + sigma ≠ 0 := by grind
  have hr' : (0 : Rat)
      < 1 - deep * H / (H + sigma) := hr
  have hsharp' : (0 : Rat) < 1 - deep := hsharp
  rw [div_lt_div_of_pos hr' hsharp']
  have e1 : shallow * H / (H + sigma)
      = shallow * (H / (H + sigma)) := by grind
  have e2 : deep * H / (H + sigma)
      = deep * (H / (H + sigma)) := by grind
  rw [e1, e2]
  have hA1 : H / (H + sigma) < 1 := by
    rw [Rat.div_lt_iff hpos]
    grind
  have hprod : (0 : Rat)
      < (deep - shallow) * (1 - H / (H + sigma)) :=
    Rat.mul_pos (by grind) (by grind)
  have e : (1 - shallow) * (1 - deep * (H / (H + sigma)))
      - (1 - shallow * (H / (H + sigma))) * (1 - deep)
      = (deep - shallow) * (1 - H / (H + sigma)) := by
    grind
  rw [← e] at hprod
  grind

/-- Main: squared redshift between two clocks is the
ratio of squared rates, above one exactly when the
sender is deeper, reciprocal under swap, and strictly
softened below the sharp ratio at positive width. -/
theorem redshift_ratio
    {deep shallow H sigma : Rat} (hdeep : 0 < deep)
    (hshallow : 0 ≤ shallow) (hH : 0 < H)
    (hs : 0 < sigma) (h : shallow < deep)
    (hr : 0 < rateSq deep H sigma)
    (hsharp : 0 < sharpRateSq deep) :
    redshiftSq deep shallow H sigma
        = rateSq shallow H sigma
          / rateSq deep H sigma
      ∧ 1 < redshiftSq deep shallow H sigma
      ∧ redshiftSq deep shallow H sigma
          * redshiftSq shallow deep H sigma = 1
      ∧ redshiftSq deep shallow H sigma
          < sharpRateSq shallow / sharpRateSq deep
      ∧ rateSq deep H sigma < rateSq shallow H sigma := by
  refine ⟨rfl,
    redshiftSq_gt_one hH (by grind) h hr,
    redshiftSq_reciprocal (by grind) ?_,
    redshiftSq_softened hdeep hshallow hH hs h hr
      hsharp,
    rateSq_anti_depth hH (by grind) h⟩
  have hlt := rateSq_anti_depth hH
    (show (0 : Rat) ≤ sigma by grind) h
  grind

theorem deficit_ratio_eq {u1 u2 H sigma : Rat}
    (hu2 : u2 ≠ 0) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (1 - rateSq u1 H sigma)
        / (1 - rateSq u2 H sigma)
      = u1 / u2 := by
  rw [deficit_eq, deficit_eq]
  exact effDepth_ratio hu2 hH hs

theorem rate_ratio_closure {u1 u2 u3 H sigma : Rat}
    (h1 : rateSq u1 H sigma ≠ 0)
    (h2 : rateSq u2 H sigma ≠ 0)
    (h3 : rateSq u3 H sigma ≠ 0) :
    redshiftSq u1 u2 H sigma
        * redshiftSq u2 u3 H sigma
        * redshiftSq u3 u1 H sigma = 1 := by
  unfold redshiftSq
  grind

theorem deficit_closure {u1 u2 u3 H sigma : Rat}
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    ((1 - rateSq u1 H sigma)
        / (1 - rateSq u2 H sigma))
      * ((1 - rateSq u2 H sigma)
        / (1 - rateSq u3 H sigma))
      * ((1 - rateSq u3 H sigma)
        / (1 - rateSq u1 H sigma)) = 1 := by
  rw [deficit_ratio_eq hu2 hH hs,
    deficit_ratio_eq hu3 hH hs,
    deficit_ratio_eq hu1 hH hs]
  grind

/-- Main: three clocks close exactly. Squared-rate
ratios multiply to one around any loop, deficit
ratios are depth ratios with width and scale
cancelled, and deficit ratios also close to one.
Any measured mismatch kills the candidate. -/
theorem three_clock_closure
    {u1 u2 u3 H sigma : Rat} (hu1 : 0 < u1)
    (hu2 : 0 < u2) (hu3 : 0 < u3) (hH : 0 < H)
    (hs : 0 ≤ sigma)
    (h1 : rateSq u1 H sigma ≠ 0)
    (h2 : rateSq u2 H sigma ≠ 0)
    (h3 : rateSq u3 H sigma ≠ 0) :
    redshiftSq u1 u2 H sigma
        * redshiftSq u2 u3 H sigma
        * redshiftSq u3 u1 H sigma = 1
      ∧ (1 - rateSq u1 H sigma)
          / (1 - rateSq u2 H sigma) = u1 / u2
      ∧ (1 - rateSq u2 H sigma)
          / (1 - rateSq u3 H sigma) = u2 / u3
      ∧ ((1 - rateSq u1 H sigma)
          / (1 - rateSq u2 H sigma))
        * ((1 - rateSq u2 H sigma)
          / (1 - rateSq u3 H sigma))
        * ((1 - rateSq u3 H sigma)
          / (1 - rateSq u1 H sigma)) = 1 := by
  refine ⟨rate_ratio_closure h1 h2 h3,
    deficit_ratio_eq (by grind) hH hs,
    deficit_ratio_eq (by grind) hH hs,
    deficit_closure (by grind) (by grind) (by grind)
      hH hs⟩

theorem recoveredSigma_rateSq {u H sigma : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredSigma u H (rateSq u H sigma) = sigma := by
  unfold recoveredSigma rateSq effDepth
  have hne : H + sigma ≠ 0 := by grind
  have hne2 : u * H / (H + sigma) ≠ 0 := by
    have hpos := effDepth_pos hu hH hs
    unfold effDepth at hpos
    grind
  grind

theorem rateSq_recoveredSigma {u H r : Rat}
    (hu : 0 < u) (hH : 0 < H) (hr : r < 1)
    (_hpos : 0 ≤ recoveredSigma u H r) :
    rateSq u H (recoveredSigma u H r) = r := by
  unfold rateSq effDepth recoveredSigma
  have hne : (1 : Rat) - r ≠ 0 := by grind
  have hne2 : H + H * (u - (1 - r)) / (1 - r) ≠ 0 := by
    intro hc
    have h1 : H * (u - (1 - r)) / (1 - r) = -H := by
      grind
    have h2 : u - (1 - r) = -(1 - r) := by
      have hHne : H ≠ 0 := by grind
      grind
    grind
  grind

theorem recoveredDepth_rateSq {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredDepth H sigma (rateSq u H sigma) = u := by
  unfold recoveredDepth rateSq effDepth
  have hne : H + sigma ≠ 0 := by grind
  have hHne : H ≠ 0 := by grind
  grind

theorem rateSq_recoveredDepth {H sigma r : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq (recoveredDepth H sigma r) H sigma = r := by
  unfold rateSq effDepth recoveredDepth
  have hne : H + sigma ≠ 0 := by grind
  have hHne : H ≠ 0 := by grind
  grind

/-- Main: an absolute squared-rate readout identifies
the width exactly and uniquely at known depth and
scale, and identifies the depth exactly and uniquely
at known scale and width. Ratios alone do not; that
obstruction is proved separately. -/
theorem width_identification
    {u H r : Rat} (hu : 0 < u) (hH : 0 < H)
    (hr : r < 1) (hpos : 0 ≤ recoveredSigma u H r) :
    rateSq u H (recoveredSigma u H r) = r
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
        rateSq u H sigma = r →
        sigma = recoveredSigma u H r)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
        recoveredSigma u H (rateSq u H sigma)
          = sigma)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
        recoveredDepth H sigma (rateSq u H sigma)
          = u) := by
  refine ⟨rateSq_recoveredSigma hu hH hr hpos, ?_,
    fun sigma hs => recoveredSigma_rateSq hu hH hs,
    fun sigma hs => recoveredDepth_rateSq hH hs⟩
  intro sigma hs h
  have h1 := recoveredSigma_rateSq hu hH hs
  rw [h] at h1
  grind

theorem rateSq_pos_iff {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < rateSq u H sigma ↔ H * (u - 1) < sigma := by
  unfold rateSq effDepth
  have hpos : (0 : Rat) < H + sigma := by grind
  constructor
  · intro h
    have h2 : u * H / (H + sigma) < 1 := by grind
    rw [Rat.div_lt_iff hpos] at h2
    grind
  · intro h
    have h2 : u * H / (H + sigma) < 1 := by
      rw [Rat.div_lt_iff hpos]
      grind
    grind

theorem rateSq_eq_zero_iff {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u H sigma = 0 ↔ sigma = H * (u - 1) := by
  unfold rateSq effDepth
  have hne : H + sigma ≠ 0 := by grind
  constructor
  · intro h
    grind
  · intro h
    grind

theorem rateSq_neg_iff {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u H sigma < 0 ↔ sigma < H * (u - 1) := by
  have h1 := rateSq_pos_iff (u := u) hH hs
  have h2 := rateSq_eq_zero_iff (u := u) hH hs
  constructor <;> intro h <;> grind

theorem sharp_stops {u : Rat} (hu : 1 ≤ u) :
    sharpRateSq u ≤ 0 := by
  unfold sharpRateSq
  grind

/-- Main: the horizon threshold is exact. The squared
rate is positive iff the width exceeds scale times
excess depth, zero exactly at the threshold, and
negative below it. The sharp clock stops at unit
depth; a wide enough interface keeps the squared
rate positive past it. -/
theorem horizon_threshold
    {u H sigma : Rat} (hu : 1 < u) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    (0 < rateSq u H sigma ↔ H * (u - 1) < sigma)
      ∧ (rateSq u H sigma = 0
        ↔ sigma = H * (u - 1))
      ∧ (rateSq u H sigma < 0
        ↔ sigma < H * (u - 1))
      ∧ sharpRateSq u < 0
      ∧ 0 < H * (u - 1)
      ∧ rateSq u H (H * (u - 1) + H) > 0 := by
  refine ⟨rateSq_pos_iff hH hs,
    rateSq_eq_zero_iff hH hs,
    rateSq_neg_iff hH hs, ?_, ?_, ?_⟩
  · unfold sharpRateSq
    grind
  · exact Rat.mul_pos hH (by grind)
  · have h := (rateSq_pos_iff (u := u) hH
      (show (0 : Rat) ≤ H * (u - 1) + H by
        have h1 := Rat.mul_pos hH
          (show (0 : Rat) < u - 1 by grind)
        grind)).mpr (by grind)
    exact h
