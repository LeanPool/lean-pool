/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Field.LinearFractional

/-! # Eddington limit interface: width softens gravity, blowout threshold exact

For spherical accretion, the conventional Eddington luminosity is
`4π G M c / κ`. Below it, gravity exceeds radiative acceleration in
that force balance. [Wyoming lecture notes](https://physics.uwyo.edu/~chip/Classes/ASTR4610/Lec_Gravity.pdf#page=15)

[Eddington, *The Internal Constitution of the Stars*, §82](https://archive.org/details/internalconstitu0000unse_n4w5/page/115/mode/1up)
derives a necessary upper bound on opacity under stellar equilibrium assumptions.
The rational candidate model groups the constants into a declared coefficient `k`
and stipulates an effective mass with width factor `H / (H + sigma)`. At positive
width and positive parameters, the candidate margin and critical opacity fall below
their sharp values, and the critical mass rises above its sharp value.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Eddington
relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.EddingtonLimitInterface

public section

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


/-- Rational absolute value, retained as the name used in the exercises. -/
@[expose] def absR (a : Rat) : Rat := a.abs

private theorem absR_eq_abs (a : Rat) : absR a = |a| := by
  unfold absR
  by_cases h : 0 ≤ a
  · rw [Rat.abs_of_nonneg h, abs_of_nonneg h]
  · have ha : a ≤ 0 := (lt_of_not_ge h).le
    rw [Rat.abs_of_nonpos ha, abs_of_nonpos ha]

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) : absR a = a := Rat.abs_of_nonneg h

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) : absR a = -a := Rat.abs_of_nonpos h

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := Rat.abs_nonneg

theorem le_absR (a : Rat) : a ≤ absR a := by simpa only [absR_eq_abs] using le_abs_self a

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by simpa only [absR_eq_abs] using neg_le_abs a

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < absR a := Rat.abs_pos_iff.mpr h

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := Rat.abs_eq_zero_iff

theorem absR_neg (x : Rat) : absR (-x) = absR x := Rat.abs_neg

theorem absR_mul (a b : Rat) : absR (a * b) = absR a * absR b := by
  simpa only [absR_eq_abs] using abs_mul a b

/-- Natural power on the rationals, retained as the name used in the exercises. -/
@[expose] def powR (a : Rat) (n : Nat) : Rat := a ^ n

theorem powR_zero (a : Rat) : powR a 0 = 1 := Rat.pow_zero a

theorem powR_succ (a : Rat) (n : Nat) : powR a (n + 1) = a * powR a n := pow_succ' a n

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ powR a n := Rat.pow_nonneg ha

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) : 0 < powR a n := Rat.pow_pos ha

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := pow_le_one₀ ha0 ha1

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := pow_eq_zero_iff hn.ne'

theorem absR_powR (a : Rat) (n : Nat) : absR (powR a n) = powR (absR a) n := by
  simpa only [absR_eq_abs, powR] using abs_pow a n

theorem powR_add (a : Rat) (m n : Nat) : powR a (m + n) = powR a m * powR a n := pow_add a m n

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
  by_cases hM : r = 0
  · exact ⟨1, by rw [hM]; grind [powR]⟩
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


theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  simpa only [not_lt] using not_congr (div_lt_div_of_pos (a := c) (c := a) hd hb)

theorem neg_div_of_pos {x d : Rat} (hd : 0 < d) :
    (-x) / d = -(x / d) := by
  have hne : d ≠ 0 := by grind
  grind

theorem div_nonpos_of_nonpos_of_pos {a d : Rat}
    (ha : a ≤ 0) (hd : 0 < d) : a / d ≤ 0 := by
  have h2 := div_nonneg_of_nonneg_of_pos
    (show (0 : Rat) ≤ -a by grind) hd
  rw [neg_div_of_pos hd] at h2
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  simpa only [not_lt] using not_congr (Rat.div_lt_iff (a := b) (c := a) hc)

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  simpa only [not_lt] using not_congr (Rat.lt_div_iff (a := b) (b := a) hc)

/-! ## Square helpers -/

theorem absR_add_le (a b : Rat) :
    absR (a + b) ≤ absR a + absR b := by
  simpa only [absR_eq_abs] using abs_add_le a b

theorem sq_pos_of_pos {a : Rat} (ha : 0 < a) :
    0 < a * a :=
  Rat.mul_pos ha ha

theorem sq_lt_sq {a b : Rat} (ha : 0 ≤ a)
    (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b :=
    Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem sq_le_sq {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a * a ≤ b * b := by
  by_cases he : a = b
  · rw [he]
  · have := sq_lt_sq ha (show a < b by grind)
    grind

theorem sq_eq_of_pos {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) (h : a * a = b * b) : a = b := by
  by_cases hlt : a < b
  · have := sq_lt_sq (by grind) hlt; grind
  · by_cases hgt : b < a
    · have := sq_lt_sq (by grind) hgt; grind
    · grind

theorem one_lt_sq {a : Rat} (h : 1 < a) :
    1 < a * a := by
  have := sq_lt_sq (show (0 : Rat) ≤ 1 by grind) h
  grind

theorem sq_lt_one {a : Rat} (ha : 0 ≤ a)
    (h : a < 1) : a * a < 1 := by
  have := sq_lt_sq ha h
  grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]


/-! ## Candidate definitions -/

/-- Softening factor: scale over scale plus width. -/
@[expose] def soft (H sigma : Rat) : Rat := H / (H + sigma)

/-- Hesitance fraction held back by the width. -/
@[expose] def hesitance (H sigma : Rat) : Rat := sigma / (H + sigma)

/-- Effective mass gravity reads through the width. -/
@[expose] def effMass (M H sigma : Rat) : Rat :=
  M * soft H sigma

/-- Eddington limit luminosity at opacity `op`, declared
coefficient `k` absorbing the known constants: limit
proportional to effective mass over opacity. -/
@[expose] def limitTerm (k M op H sigma : Rat) : Rat :=
  k * effMass M H sigma / op

/-- Candidate margin: the model limit minus actual luminosity.
Its positive, zero, and negative signs denote the model's bound, critical, and blowout regimes. -/
@[expose] def margin (lum k M op H sigma : Rat) : Rat :=
  limitTerm k M op H sigma - lum

/-- Sharp margin at zero width. -/
@[expose] def sharpMargin (lum k M op : Rat) : Rat :=
  k * M / op - lum

/-- Critical opacity where the margin vanishes. -/
@[expose] def critOpacity (lum k M H sigma : Rat) : Rat :=
  limitTerm k M lum H sigma

/-- Sharp critical opacity at zero width. -/
@[expose] def sharpCritOpacity (lum k M : Rat) : Rat :=
  k * M / lum

/-- Critical mass where the margin vanishes. -/
@[expose] def critMass (lum k op H sigma : Rat) : Rat :=
  lum * op / (k * soft H sigma)

/-- Width recovered from a critical-opacity readout `y`. -/
@[expose] def recoveredSigma (lum k M H y : Rat) : Rat :=
  H * (k * M / (y * lum) - 1)

/-- Luminosity recovered from a critical readout. -/
@[expose] def recoveredLuminosity (k M H sigma y : Rat) : Rat :=
  k * effMass M H sigma / y

/-- Accumulated margin over repeated steps at fixed state. -/
@[expose] def marginSum (lum k M op H sigma : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => marginSum lum k M op H sigma n
      + margin lum k M op H sigma

/-! ## Softening and hesitance -/

theorem soft_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < soft H sigma := by
  unfold soft
  exact div_pos_of_pos_of_pos hH (by grind)

theorem soft_nonneg {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 ≤ soft H sigma := by
  have := soft_pos hH hs; grind

theorem soft_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soft H sigma < 1 := by
  unfold soft
  rw [Rat.div_lt_iff (show (0 : Rat) < H + sigma by grind)]
  grind

theorem soft_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soft H sigma ≤ 1 := by
  by_cases h : sigma = 0
  · rw [h]; unfold soft
    have e : H ≠ 0 := by grind
    grind
  · have := soft_lt_one hH (show 0 < sigma by grind)
    grind

theorem hesitance_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < hesitance H sigma := by
  unfold hesitance
  exact div_pos_of_pos_of_pos hs (by grind)

theorem hesitance_nonneg {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 ≤ hesitance H sigma := by
  unfold hesitance
  exact div_nonneg_of_nonneg_of_pos hs (by grind)

theorem hesitance_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : hesitance H sigma < 1 := by
  unfold hesitance
  rw [Rat.div_lt_iff (show (0 : Rat) < H + sigma by grind)]
  grind

theorem soft_add_hesitance {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    soft H sigma + hesitance H sigma = 1 := by
  unfold soft hesitance
  have e : H + sigma ≠ 0 := by grind
  grind

theorem hesitance_eq_one_sub_soft {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance H sigma = 1 - soft H sigma := by
  have := soft_add_hesitance hH hs; grind

theorem soft_zero_width {H : Rat} (hH : 0 < H) :
    soft H 0 = 1 := by
  unfold soft
  have e : H ≠ 0 := by grind
  grind

theorem hesitance_zero_width {H : Rat} :
    hesitance H 0 = 0 := by
  unfold hesitance; grind

theorem soft_width_eq_scale {H : Rat} (hH : 0 < H) :
    soft H H = 1 / 2 := by
  unfold soft
  have e : H ≠ 0 := by grind
  grind

theorem hesitance_width_eq_scale {H : Rat} (hH : 0 < H) :
    hesitance H H = 1 / 2 := by
  unfold hesitance
  have e : H ≠ 0 := by grind
  grind

theorem soft_anti_width {H s1 s2 : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h : s1 < s2) :
    soft H s2 < soft H s1 := by
  unfold soft
  apply (div_lt_div_of_pos (by grind) (by grind)).mpr
  have := Rat.mul_lt_mul_of_pos_left h hH
  grind

theorem hesitance_mono_width {H s1 s2 : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h : s1 < s2) :
    hesitance H s1 < hesitance H s2 := by
  have e1 := hesitance_eq_one_sub_soft hH h1
  have e2 := hesitance_eq_one_sub_soft (sigma := s2) hH
    (by grind)
  have := soft_anti_width hH h1 h
  grind

theorem soft_mono_scale {H1 H2 sigma : Rat}
    (h1 : 0 < H1) (hs : 0 < sigma) (h : H1 < H2) :
    soft H1 sigma < soft H2 sigma := by
  unfold soft
  apply (div_lt_div_of_pos (by grind) (by grind)).mpr
  have := Rat.mul_lt_mul_of_pos_left h hs
  grind

theorem soft_scaling {H sigma t : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (ht : 0 < t) :
    soft (t * H) (t * sigma) = soft H sigma := by
  unfold soft
  have e1 : t ≠ 0 := by grind
  have e2 : H + sigma ≠ 0 := by grind
  grind

theorem hesitance_scaling {H sigma t : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (ht : 0 < t) :
    hesitance (t * H) (t * sigma) = hesitance H sigma := by
  have e1 := hesitance_eq_one_sub_soft (H := t * H)
    (sigma := t * sigma) (Rat.mul_pos ht hH)
    (Rat.mul_nonneg (by grind) hs)
  have e2 := hesitance_eq_one_sub_soft hH hs
  rw [soft_scaling hH hs ht] at e1
  grind

/-! ## Effective mass, limit, margin -/

theorem effMass_pos {M H sigma : Rat}
    (hM : 0 < M) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effMass M H sigma :=
  Rat.mul_pos hM (soft_pos hH hs)

theorem effMass_lt_mass {M H sigma : Rat}
    (hM : 0 < M) (hH : 0 < H) (hs : 0 < sigma) :
    effMass M H sigma < M := by
  unfold effMass
  have h1 := soft_lt_one hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hM
  grind

theorem effMass_le_mass {M H sigma : Rat}
    (hM : 0 ≤ M) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effMass M H sigma ≤ M := by
  unfold effMass
  have h1 := soft_le_one hH hs
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hM
  grind

theorem effMass_zero_width {M H : Rat} (hH : 0 < H) :
    effMass M H 0 = M := by
  unfold effMass
  rw [soft_zero_width hH]; grind

theorem limitTerm_pos {k M op H sigma : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < limitTerm k M op H sigma := by
  unfold limitTerm
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hk (effMass_pos hM hH hs)) hop

theorem limitTerm_lt_sharp {k M op H sigma : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (hs : 0 < sigma) :
    limitTerm k M op H sigma < k * M / op := by
  unfold limitTerm
  apply (div_lt_div_of_pos hop hop).mpr
  have h1 := effMass_lt_mass hM hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hk
  have h3 := Rat.mul_lt_mul_of_pos_right h2 hop
  grind

theorem margin_lt_sharp {lum k M op H sigma : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (hs : 0 < sigma) :
    margin lum k M op H sigma < sharpMargin lum k M op := by
  unfold margin sharpMargin
  have := limitTerm_lt_sharp hk hM hop hH hs
  grind

theorem margin_sub_sharp {lum k M op H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    margin lum k M op H sigma - sharpMargin lum k M op
      = -(k * M / op * hesitance H sigma) := by
  have hsoft : soft H sigma = 1 - hesitance H sigma := by
    have := soft_add_hesitance hH hs
    grind
  simp only [margin, sharpMargin, limitTerm, effMass, div_eq_mul_inv, hsoft]
  ring

theorem margin_zero_width {lum k M op H : Rat} (hH : 0 < H) :
    margin lum k M op H 0 = sharpMargin lum k M op := by
  unfold margin sharpMargin limitTerm
  rw [effMass_zero_width hH]

theorem margin_lt_limit {lum k M op H sigma : Rat}
    (hlum : 0 < lum) :
    margin lum k M op H sigma < limitTerm k M op H sigma := by
  unfold margin; grind

theorem margin_anti_width {lum k M op H s1 s2 : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 < s2) :
    margin lum k M op H s2 < margin lum k M op H s1 := by
  unfold margin limitTerm effMass
  have hsoft := soft_anti_width hH h1 h
  have h2 := Rat.mul_lt_mul_of_pos_left hsoft hM
  have h3 := Rat.mul_lt_mul_of_pos_left h2 hk
  have h4 := (div_lt_div_of_pos hop hop).mpr
    (Rat.mul_lt_mul_of_pos_right h3 hop)
  grind

theorem margin_mono_mass {lum k r1 r2 op H sigma : Rat}
    (hk : 0 < k) (hop : 0 < op) (hH : 0 < H)
    (hs : 0 ≤ sigma) (h : r1 < r2) :
    margin lum k r1 op H sigma < margin lum k r2 op H sigma := by
  unfold margin limitTerm effMass
  have hsoft := soft_pos hH hs
  have h2 := Rat.mul_lt_mul_of_pos_right h hsoft
  have h3 := Rat.mul_lt_mul_of_pos_left h2 hk
  have h4 := (div_lt_div_of_pos hop hop).mpr
    (Rat.mul_lt_mul_of_pos_right h3 hop)
  grind

theorem margin_anti_opacity {lum k M op1 op H sigma : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop1 : 0 < op1)
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : op1 < op) :
    margin lum k M op H sigma < margin lum k M op1 H sigma := by
  unfold margin limitTerm
  have hpos : 0 < k * effMass M H sigma :=
    Rat.mul_pos hk (effMass_pos hM hH hs)
  have h2 := (div_lt_div_of_pos (by grind : (0:Rat) < op)
    hop1).mpr (show k * effMass M H sigma * op1
      < k * effMass M H sigma * op by
    have := Rat.mul_lt_mul_of_pos_left h hpos; grind)
  grind

theorem margin_anti_luminosity {lum1 lum2 k M op H sigma : Rat}
    (h : lum1 < lum2) :
    margin lum2 k M op H sigma < margin lum1 k M op H sigma := by
  unfold margin; grind

theorem margin_inj_width {lum k M op H s1 s2 : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) :
    margin lum k M op H s1 = margin lum k M op H s2
      ↔ s1 = s2 := by
  constructor
  · intro heq
    by_cases hlt : s1 < s2
    · have hlt2 : margin lum k M op H s2
          < margin lum k M op H s1 :=
        margin_anti_width hk hM hop hH h1 hlt
      grind
    · by_cases hgt : s2 < s1
      · have hgt2 : margin lum k M op H s1
            < margin lum k M op H s2 :=
          margin_anti_width hk hM hop hH h2 hgt
        grind
      · grind
  · intro h; rw [h]

/-! ## Critical opacity and mass -/

theorem critOpacity_pos {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < critOpacity lum k M H sigma := by
  unfold critOpacity limitTerm
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hk (effMass_pos hM hH hs)) hlum

theorem sharpCritOpacity_pos {lum k M : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) :
    0 < sharpCritOpacity lum k M := by
  unfold sharpCritOpacity
  exact div_pos_of_pos_of_pos (Rat.mul_pos hk hM) hlum

theorem critOpacity_lt_sharp {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 < sigma) :
    critOpacity lum k M H sigma < sharpCritOpacity lum k M := by
  unfold critOpacity limitTerm sharpCritOpacity
  apply (div_lt_div_of_pos hlum hlum).mpr
  have h1 := effMass_lt_mass hM hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hk
  have h3 := Rat.mul_lt_mul_of_pos_right h2 hlum
  grind

theorem critOpacity_eq_sharp_mul {lum k M H sigma : Rat} :
    critOpacity lum k M H sigma
      = sharpCritOpacity lum k M * soft H sigma := by
  simp only [critOpacity, limitTerm, sharpCritOpacity, effMass, div_eq_mul_inv]
  ring

theorem critOpacity_ratio_sharp {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) :
    critOpacity lum k M H sigma / sharpCritOpacity lum k M
      = soft H sigma := by
  rw [critOpacity_eq_sharp_mul]
  have e : sharpCritOpacity lum k M ≠ 0 := by
    have := sharpCritOpacity_pos hlum hk hM; grind
  grind

theorem margin_at_crit {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    margin lum k M (critOpacity lum k M H sigma) H sigma = 0 := by
  unfold margin critOpacity limitTerm
  have e1 : k * effMass M H sigma ≠ 0 := by
    have := Rat.mul_pos hk (effMass_pos hM hH hs)
    grind
  have e2 : lum ≠ 0 := by grind
  grind

theorem margin_sign_opacity {lum k M op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (0 < margin lum k M op H sigma
      ↔ op < critOpacity lum k M H sigma)
    ∧ (margin lum k M op H sigma = 0
      ↔ op = critOpacity lum k M H sigma)
    ∧ (margin lum k M op H sigma < 0
      ↔ critOpacity lum k M H sigma < op) := by
  have hpos : 0 < k * effMass M H sigma :=
    Rat.mul_pos hk (effMass_pos hM hH hs)
  unfold margin critOpacity limitTerm
  have e1 : op ≠ 0 := by grind
  have e2 : lum ≠ 0 := by grind
  constructor
  · constructor
    · intro h
      rw [Rat.lt_div_iff hlum]
      have h2 : lum * op < k * effMass M H sigma := by
        have := (Rat.lt_div_iff hop).mp (by grind :
          lum < k * effMass M H sigma / op)
        grind
      grind
    · intro h
      rw [Rat.lt_div_iff hlum] at h
      have h2 : lum < k * effMass M H sigma / op := by
        rw [Rat.lt_div_iff hop]; grind
      grind
  constructor
  · constructor
    · intro h
      have e : k * effMass M H sigma ≠ 0 := by grind
      grind
    · intro h
      rw [h]
      have e : k * effMass M H sigma ≠ 0 := by grind
      grind
  · constructor
    · intro h
      rw [Rat.div_lt_iff hlum]
      have h2 : k * effMass M H sigma < lum * op := by
        have := (Rat.div_lt_iff hop).mp (by grind :
          k * effMass M H sigma / op < lum)
        grind
      grind
    · intro h
      rw [Rat.div_lt_iff hlum] at h
      have h2 : k * effMass M H sigma / op < lum := by
        rw [Rat.div_lt_iff hop]; grind
      grind

theorem critMass_pos {lum k op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hop : 0 < op)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < critMass lum k op H sigma := by
  unfold critMass
  exact div_pos_of_pos_of_pos (Rat.mul_pos hlum hop)
    (Rat.mul_pos hk (soft_pos hH hs))

theorem margin_at_critMass {lum k op H sigma : Rat}
    (hk : 0 < k) (hop : 0 < op) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    margin lum k (critMass lum k op H sigma) op H sigma
      = 0 := by
  unfold margin limitTerm effMass critMass
  have e1 : k ≠ 0 := by grind
  have e2 : op ≠ 0 := by grind
  have e3 : soft H sigma ≠ 0 := by
    have := soft_pos hH hs; grind
  grind

theorem margin_sign_mass {lum k M op H sigma : Rat}
    (hk : 0 < k) (hop : 0 < op)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    (0 < margin lum k M op H sigma
      ↔ critMass lum k op H sigma < M)
    ∧ (margin lum k M op H sigma < 0
      ↔ M < critMass lum k op H sigma) := by
  have hpos : 0 < k * soft H sigma :=
    Rat.mul_pos hk (soft_pos hH hs)
  unfold margin limitTerm effMass critMass
  have e1 : op ≠ 0 := by grind
  constructor
  · constructor
    · intro h
      rw [Rat.div_lt_iff hpos]
      have h2 : lum * op < k * (M * soft H sigma) := by
        have := (Rat.lt_div_iff hop).mp (by grind :
          lum < k * (M * soft H sigma) / op)
        grind
      grind
    · intro h
      rw [Rat.div_lt_iff hpos] at h
      have h2 : lum < k * (M * soft H sigma) / op := by
        rw [Rat.lt_div_iff hop]; grind
      grind
  · constructor
    · intro h
      rw [Rat.lt_div_iff hpos]
      have h2 : k * (M * soft H sigma) < lum * op := by
        have := (Rat.div_lt_iff hop).mp (by grind :
          k * (M * soft H sigma) / op < lum)
        grind
      grind
    · intro h
      rw [Rat.lt_div_iff hpos] at h
      have h2 : k * (M * soft H sigma) / op < lum := by
        rw [Rat.div_lt_iff hop]; grind
      grind

theorem critMass_gt_sharp {lum k op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hop : 0 < op)
    (hH : 0 < H) (hs : 0 < sigma) :
    lum * op / k < critMass lum k op H sigma := by
  unfold critMass
  apply (div_lt_div_of_pos hk
    (Rat.mul_pos hk (soft_pos hH (by grind)))).mpr
  have h1 := soft_lt_one hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hk
  have h3 := Rat.mul_lt_mul_of_pos_left h2
    (Rat.mul_pos hlum hop)
  grind

theorem crit_two_mass_ratio {lum k r1 r2 H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (h1 : 0 < r1)
    (h2 : r1 < r2) (hH : 0 < H) (hs : 0 ≤ sigma) :
    critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma
      = r1 / r2
    ∧ critOpacity lum k r1 H sigma
        / critOpacity lum k r2 H sigma < 1 := by
  have e1 : critOpacity lum k r1 H sigma
      = k * r1 * soft H sigma / lum := by
    unfold critOpacity limitTerm effMass; grind
  have e2 : critOpacity lum k r2 H sigma
      = k * r2 * soft H sigma / lum := by
    unfold critOpacity limitTerm effMass; grind
  rw [e1, e2]
  have hsoft := soft_pos hH hs
  have ne1 : lum ≠ 0 := by grind
  have ne2 : k ≠ 0 := by grind
  have ne3 : r1 ≠ 0 := by grind
  have ne4 : r2 ≠ 0 := by grind
  have ne5 : soft H sigma ≠ 0 := by grind
  have hratio : (k * r1 * soft H sigma / lum) /
      (k * r2 * soft H sigma / lum) = r1 / r2 := by grind
  refine ⟨hratio, ?_⟩
  rw [hratio, Rat.div_lt_iff (by grind : (0 : Rat) < r2)]
  grind

theorem crit_three_closure {lum k r1 r2 r3 H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (h1 : 0 < r1)
    (h2 : 0 < r2) (h3 : 0 < r3) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma)
      * (critOpacity lum k r2 H sigma / critOpacity lum k r3 H sigma)
      * (critOpacity lum k r3 H sigma / critOpacity lum k r1 H sigma)
      = 1 := by
  have c1 := critOpacity_pos hlum hk h1 hH hs
  have c2 := critOpacity_pos hlum hk h2 hH hs
  have c3 := critOpacity_pos hlum hk h3 hH hs
  have e1 : critOpacity lum k r1 H sigma ≠ 0 := by grind
  have e2 : critOpacity lum k r2 H sigma ≠ 0 := by grind
  have e3 : critOpacity lum k r3 H sigma ≠ 0 := by grind
  grind

theorem crit_le_sharp {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    critOpacity lum k M H sigma ≤ sharpCritOpacity lum k M := by
  by_cases h : sigma = 0
  · rw [h]
    unfold critOpacity limitTerm sharpCritOpacity
    rw [effMass_zero_width hH]
  · have := critOpacity_lt_sharp (sigma := sigma) hlum hk hM hH (by grind)
    grind

theorem crit_anti_width {lum k M H s1 s2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 < s2) :
    critOpacity lum k M H s2 < critOpacity lum k M H s1 := by
  unfold critOpacity limitTerm effMass
  apply (div_lt_div_of_pos hlum hlum).mpr
  have hsoft := soft_anti_width hH h1 h
  have h2 := Rat.mul_lt_mul_of_pos_left hsoft hM
  have h3 := Rat.mul_lt_mul_of_pos_left h2 hk
  have h4 := Rat.mul_lt_mul_of_pos_right h3 hlum
  grind

theorem recoveredSigma_le_neg_scale {lum k M H y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hy : y ≤ 0) :
    recoveredSigma lum k M H y ≤ -H := by
  unfold recoveredSigma
  have h1 : k * M / (y * lum) ≤ 0 := by
    have hden : y * lum ≤ 0 := by
      have hh := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : Rat) ≤ lum by grind) hy
      grind
    by_cases hd : y * lum = 0
    · rw [hd]; grind
    · have hpos : (0 : Rat) < -(y * lum) := by grind
      have hnn := div_nonneg_of_nonneg_of_pos
        (show (0 : Rat) ≤ k * M from
          Rat.mul_nonneg (by grind) (by grind)) hpos
      have e : k * M / (y * lum)
          = -(k * M / (-(y * lum))) := by grind
      rw [e]; grind
  have h4 := Rat.mul_le_mul_of_nonneg_left
    (show k * M / (y * lum) - 1 ≤ -1 by grind)
    (show (0 : Rat) ≤ H by grind)
  grind

/-! ## Identification and threshold -/

/-- Critical opacity as a linear fractional function of width. -/
theorem critOpacity_fraction (lum k M H width : Rat) :
    critOpacity lum k M H width = (H * k * M / lum) / (width + H) := by
  unfold critOpacity limitTerm effMass soft
  rw [add_comm H]
  ring

/-- Recovered width as a linear fractional function of a nonzero readout. -/
theorem recoveredSigma_fraction {lum k M H readout : Rat}
    (hlum : lum ≠ 0) (hreadout : readout ≠ 0) :
    recoveredSigma lum k M H readout = (H * k * M / lum - H * readout) / readout := by
  unfold recoveredSigma
  field_simp [hlum, hreadout]

theorem recoveredSigma_crit {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredSigma lum k M H (critOpacity lum k M H sigma)
      = sigma := by
  have hreadout := critOpacity_pos hlum hk hM hH hs
  have hcoefficient : 0 < H * k * M / lum := div_pos (mul_pos (mul_pos hH hk) hM) hlum
  have hpole : 0 < sigma + H := add_pos_of_nonneg_of_pos hs hH
  have inverse := TauCeti.moebius_inv_moebius (a := 0) (b := H * k * M / lum)
    (c := 1) (d := H) (t := sigma)
    (by simpa using hcoefficient.ne') (by simpa using hpole.ne')
  rw [recoveredSigma_fraction hlum.ne' hreadout.ne', critOpacity_fraction]
  simpa only [zero_mul, zero_add, one_mul, neg_mul, add_zero, div_neg_eq_neg_div', neg_sub]
    using inverse

theorem crit_recoveredSigma {lum k M H y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hy : y ≠ 0) :
    critOpacity lum k M H (recoveredSigma lum k M H y) = y := by
  unfold critOpacity limitTerm effMass soft recoveredSigma
  have e1 : lum ≠ 0 := by grind
  have e2 : k ≠ 0 := by grind
  have e3 : M ≠ 0 := by grind
  have e4 : H ≠ 0 := by grind
  have e5 : H + H * (k * M / (y * lum) - 1) ≠ 0 := by
    have h : H + H * (k * M / (y * lum) - 1)
        = H * (k * M / (y * lum)) := by grind
    rw [h]
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h1 => exact e4 h1
    | inr h1 =>
      have h2 : k * M = 0 := by
        have hmul := congrArg (fun z : Rat => z * (y * lum)) h1
        have eyl : y * lum ≠ 0 := by
          intro hc2
          cases Rat.mul_eq_zero.mp hc2 with
          | inl h4 => exact hy h4
          | inr h4 => exact e1 h4
        simp only [Rat.div_mul_cancel eyl] at hmul
        grind
      cases Rat.mul_eq_zero.mp h2 with
      | inl h3 => exact e2 h3
      | inr h3 => exact e3 h3
  grind

theorem recoveredLuminosity_crit {lum k M H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredLuminosity k M H sigma
        (critOpacity lum k M H sigma) = lum := by
  unfold recoveredLuminosity critOpacity limitTerm
  have e : k * effMass M H sigma ≠ 0 := by
    have := Rat.mul_pos hk (effMass_pos hM hH hs)
    grind
  have e2 : lum ≠ 0 := by grind
  grind

theorem crit_inj_width {lum k M H s1 s2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (heq : critOpacity lum k M H s1 = critOpacity lum k M H s2) :
    s1 = s2 := by
  have r1 := recoveredSigma_crit hlum hk hM hH h1
  have r2 := recoveredSigma_crit hlum hk hM hH h2
  rw [heq] at r1
  grind

theorem crit_gt_target_iff {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hy : 0 < y) :
    (y < critOpacity lum k M H sigma
      ↔ sigma < recoveredSigma lum k M H y)
    ∧ (critOpacity lum k M H sigma = y
      ↔ sigma = recoveredSigma lum k M H y) := by
  have hsum : 0 < H + sigma := hH.trans_le (le_add_of_nonneg_right hs)
  have hproduct : 0 < y * lum := mul_pos hy hlum
  have hopacity : critOpacity lum k M H sigma = k * M * H / (H + sigma) / lum := by
    unfold critOpacity limitTerm effMass soft
    ring
  have hwidth : sigma < recoveredSigma lum k M H y ↔
      1 + sigma / H < k * M / (y * lum) := by
    unfold recoveredSigma
    rw [mul_comm H, ← div_lt_iff₀ hH]
    constructor <;> intro h <;> linarith
  have hnormalized : (1 + sigma / H) * (y * lum) = y * lum * (H + sigma) / H := by
    field_simp [hH.ne']
  refine ⟨?_, ?_⟩
  · rw [hopacity, lt_div_iff₀ hlum, lt_div_iff₀ hsum, hwidth, lt_div_iff₀ hproduct,
      hnormalized, div_lt_iff₀ hH]
  · constructor
    · intro h
      simpa only [h] using (recoveredSigma_crit hlum hk hM hH hs).symm
    · rintro rfl
      exact crit_recoveredSigma hlum hk hM hH hy.ne'

theorem marginSum_zero {lum k M op H sigma : Rat} :
    marginSum lum k M op H sigma 0 = 0 := rfl

theorem marginSum_succ {lum k M op H sigma : Rat}
    (n : Nat) :
    marginSum lum k M op H sigma (n + 1)
      = marginSum lum k M op H sigma n
        + margin lum k M op H sigma := rfl

theorem marginSum_closed {lum k M op H sigma : Rat}
    (n : Nat) :
    marginSum lum k M op H sigma n
      = (n : Rat) * margin lum k M op H sigma := by
  induction n with
  | zero => simp [marginSum]
  | succ m ih =>
    rw [marginSum_succ, ih]
    have h : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  induction n with
  | zero => omega
  | succ m _ =>
    have h : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by
      simp
    rw [h]
    have := nat_cast_nonneg m
    grind

/-! ## Mains -/

/-- When the width equals its positive scale, the candidate luminosity limit is halved. -/
theorem margin_at_scale {lum k M op H : Rat} (hH : 0 < H) :
    margin lum k M op H H = k * M / op / 2 - lum := by
  unfold margin limitTerm effMass
  rw [soft_width_eq_scale hH]
  simp only [div_eq_mul_inv]
  ring

/-- At positive width and positive model parameters, the exact held-back share puts the
margin below sharp. When width equals scale the candidate luminosity limit is halved. -/
theorem softening_exact {lum k M op H sigma : Rat}
    (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma) :
    0 < soft H sigma ∧ soft H sigma < 1
    ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ margin lum k M op H sigma < sharpMargin lum k M op
    ∧ margin lum k M op H sigma - sharpMargin lum k M op
        = -(k * M / op * hesitance H sigma)
    ∧ margin lum k M op H H
        = k * M / op / 2 - lum := by
  refine ⟨soft_pos hH (by grind), soft_lt_one hH hs,
    hesitance_pos hH hs, hesitance_lt_one hH (by grind),
    soft_add_hesitance hH (by grind),
    margin_lt_sharp hk hM hop hH hs,
    margin_sub_sharp hH (by grind), margin_at_scale hH⟩

/-- At positive model parameters, a strictly larger nonnegative width lowers the
margin. Increasing mass raises the margin and increasing opacity lowers it. -/
theorem margin_ordering {lum k M op H s1 s2 r2 op3 : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (h1 : 0 ≤ s1) (hwidth : s1 < s2)
    (hr2 : M < r2) (hop3 : op < op3) :
    soft H s2 < soft H s1
    ∧ hesitance H s1 < hesitance H s2
    ∧ margin lum k M op H s2 < margin lum k M op H s1
    ∧ margin lum k M op H s1 < margin lum k r2 op H s1
    ∧ margin lum k M op3 H s1 < margin lum k M op H s1
    ∧ (margin lum k M op H s1 = margin lum k M op H s2
        ↔ s1 = s2) := by
  exact ⟨soft_anti_width hH h1 hwidth,
    hesitance_mono_width hH h1 hwidth,
    margin_anti_width hk hM hop hH h1 hwidth,
    margin_mono_mass hk hop hH h1 hr2,
    margin_anti_opacity hk hM hop hH h1 hop3,
    margin_inj_width hk hM hop hH h1 (by grind)⟩

/-- At positive width and positive model parameters, the candidate margin has exact sign
thresholds. Critical opacity is below sharp and critical mass is above sharp. -/
theorem blowout_threshold_exact {lum k M op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma) :
    (0 < margin lum k M op H sigma
      ↔ op < critOpacity lum k M H sigma)
    ∧ (margin lum k M op H sigma = 0
      ↔ op = critOpacity lum k M H sigma)
    ∧ (margin lum k M op H sigma < 0
      ↔ critOpacity lum k M H sigma < op)
    ∧ (0 < margin lum k M op H sigma
      ↔ critMass lum k op H sigma < M)
    ∧ (margin lum k M op H sigma < 0
      ↔ M < critMass lum k op H sigma)
    ∧ critOpacity lum k M H sigma < sharpCritOpacity lum k M
    ∧ lum * op / k < critMass lum k op H sigma
    ∧ margin lum k M (critOpacity lum k M H sigma) H sigma = 0 := by
  have hlen := margin_sign_opacity (op := op) (sigma := sigma)
    hlum hk hM hop hH (by grind)
  have hden := margin_sign_mass (lum := lum) (M := M) (sigma := sigma)
    hk hop hH (by grind)
  exact ⟨hlen.1, hlen.2.1, hlen.2.2, hden.1, hden.2,
    critOpacity_lt_sharp hlum hk hM hH hs,
    critMass_gt_sharp hlum hk hop hH hs,
    margin_at_crit hlum hk hM hH (by grind)⟩

/-- Critical opacity divided by sharp opacity is the softening factor. The two-mass
ratio is below one when the numerator uses the smaller positive mass. -/
theorem crit_ratio_exact {lum k r1 r2 r3 H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (h1 : 0 < r1)
    (h2 : r1 < r2) (h3 : 0 < r3) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    critOpacity lum k r1 H sigma / sharpCritOpacity lum k r1
        = soft H sigma
    ∧ critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma
        = r1 / r2
    ∧ critOpacity lum k r1 H sigma
        / critOpacity lum k r2 H sigma < 1
    ∧ (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma)
        * (critOpacity lum k r2 H sigma / critOpacity lum k r3 H sigma)
        * (critOpacity lum k r3 H sigma / critOpacity lum k r1 H sigma)
        = 1 := by
  have hratio := crit_two_mass_ratio hlum hk h1 h2 hH hs
  exact ⟨critOpacity_ratio_sharp hlum hk h1, hratio.1,
    hratio.2,
    crit_three_closure hlum hk h1 (by grind) h3 hH hs⟩

/-- Recovery of width and luminosity for physical widths, together with the algebraic inverse
at each nonzero readout. The algebraic inverse can return a signed width. -/
theorem width_identification {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hy : y ≠ 0) :
    recoveredSigma lum k M H (critOpacity lum k M H sigma)
        = sigma
    ∧ critOpacity lum k M H (recoveredSigma lum k M H y) = y
    ∧ recoveredLuminosity k M H sigma
        (critOpacity lum k M H sigma) = lum
    ∧ (∀ t : Rat, 0 ≤ t →
        critOpacity lum k M H t = critOpacity lum k M H sigma
        → t = sigma) := by
  exact ⟨recoveredSigma_crit hlum hk hM hH hs,
    crit_recoveredSigma hlum hk hM hH hy,
    recoveredLuminosity_crit hlum hk hM hH hs,
    fun t ht heq => crit_inj_width hlum hk hM hH ht hs heq⟩

/-- The strict critical-opacity threshold and its algebraic equality. The inverse width
for the target can be signed. -/
theorem crit_threshold {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hy : 0 < y) :
    (y < critOpacity lum k M H sigma
      ↔ sigma < recoveredSigma lum k M H y)
    ∧ (critOpacity lum k M H sigma = y
      ↔ sigma = recoveredSigma lum k M H y)
    ∧ critOpacity lum k M H (recoveredSigma lum k M H y)
        = y := by
  have h := crit_gt_target_iff (y := y) hlum hk hM hH hs hy
  exact ⟨h.1, h.2,
    crit_recoveredSigma hlum hk hM hH (by grind)⟩

/-- At fixed state with positive width and positive model parameters, the total is below
sharp and limit accumulations at every positive step count. The total at step zero is zero. -/
theorem margin_accumulation_exact {lum k M op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma) :
    marginSum lum k M op H sigma 0 = 0
    ∧ (∀ n : Nat, marginSum lum k M op H sigma (n + 1)
        = marginSum lum k M op H sigma n
          + margin lum k M op H sigma)
    ∧ (∀ n : Nat, 0 < n →
        marginSum lum k M op H sigma n
          < (n : Rat) * sharpMargin lum k M op
        ∧ marginSum lum k M op H sigma n
          < (n : Rat) * limitTerm k M op H sigma)
    ∧ (∀ n : Nat,
        marginSum lum k M op H sigma n
          - (n : Rat) * sharpMargin lum k M op
          = -((n : Rat) * (k * M / op * hesitance H sigma))) := by
  refine ⟨marginSum_zero, fun n => marginSum_succ n,
    fun n hn => ?_, fun n => ?_⟩
  · rw [marginSum_closed]
    have hnR : (0 : Rat) < n := nat_cast_pos hn
    constructor
    · have h : margin lum k M op H sigma
          < sharpMargin lum k M op :=
        margin_lt_sharp hk hM hop hH hs
      have h2 := Rat.mul_lt_mul_of_pos_left h hnR
      grind
    · have h : margin lum k M op H sigma
          < limitTerm k M op H sigma :=
        margin_lt_limit hlum
      have h2 := Rat.mul_lt_mul_of_pos_left h hnR
      grind
  · rw [marginSum_closed]
    have h := margin_sub_sharp (lum := lum) (k := k)
      (M := M) (op := op) (sigma := sigma) hH (by grind)
    grind

end

end LeanPool.EddingtonLimitInterface
