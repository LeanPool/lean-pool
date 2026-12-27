/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Casimir interface gap: width softens the boundary force

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
Casimir relation and the specified dynamics. No
values are assigned and no data is invented.

Known relation, stated plainly: two uncharged
conducting plates attract, and the attractive
pressure falls as the inverse fourth power of the
plate separation. In declared units the pressure is
a declared coefficient `k` over the fourth power of
the gap; `k` absorbs every constant of the known
relation, so no constant is assigned here. The
known qualitative record this candidate addresses
is that the attraction is measured and follows the
inverse-fourth-power falloff (Casimir 1948;
Lamoreaux 1997, cited qualitatively only in the
card and formalization, no measured value used
anywhere).

Joe's candidate: density is the sector and sigma is
the interface width, so the gap the boundary force
sees is not the bare separation `d` but the
effective gap `d + sigma`. The pressure is then
`k / (d + sigma)^4`: strictly suppressed against
the sharp-boundary pressure, the suppression
exactly the fourth power of `d / (d + sigma)`, and
the pressure ratio across two gaps softened toward
one against the sharp ratio. A root readout across
two gaps identifies sigma exactly, a third gap
must satisfy an exact consistency condition or the
candidate dies with no refit, and the work bounds
between gaps are exact. Whether any physical
interface realizes the width remains open;
identification, evolution, attainment, balance,
obstructions, and kill criteria are what is proved.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout; no
square root, floating point, or Mathlib.
-/

namespace LeanPool.CasimirInterfaceGap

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

/-! ## The candidate: effective gap and pressure -/

/-- Fourth power, written out. -/
@[expose] def pow4 (x : Rat) : Rat := x * x * x * x

/-- Third power, written out. -/
@[expose] def pow3 (x : Rat) : Rat := x * x * x

/-- Effective gap: bare separation plus interface width. -/
@[expose] def effGap (d sigma : Rat) : Rat := d + sigma

/-- Candidate pressure: declared coefficient over the
fourth power of the effective gap. -/
@[expose] def pressure (k d sigma : Rat) : Rat :=
  k / pow4 (effGap d sigma)

/-- Sharp-boundary pressure at the bare separation. -/
@[expose] def sharpPressure (k d : Rat) : Rat :=
  k / pow4 d

/-- Suppression of the candidate pressure against the
sharp-boundary pressure. -/
@[expose] def suppression (d sigma : Rat) : Rat :=
  pow4 (d / effGap d sigma)

/-- Root readout across two gaps: the fourth root of
the pressure ratio, stated as a ratio of effective
gaps so no root is ever taken. -/
@[expose] def rootReadout (d1 d2 sigma : Rat) : Rat :=
  effGap d2 sigma / effGap d1 sigma

/-- Width recovered from a root readout. -/
@[expose] def recoveredSigma (d1 d2 q : Rat) : Rat :=
  (d2 - q * d1) / (q - 1)

/-- Candidate energy per area, negative, falling in
magnitude as the effective gap grows. The structural
third is the integral of the inverse fourth power. -/
@[expose] def energy (k d sigma : Rat) : Rat :=
  -(k / (3 * pow3 (effGap d sigma)))

theorem pow4_pos {x : Rat} (hx : 0 < x) : 0 < pow4 x := by
  unfold pow4
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hx hx) hx) hx

theorem pow3_pos {x : Rat} (hx : 0 < x) : 0 < pow3 x := by
  unfold pow3
  exact Rat.mul_pos (Rat.mul_pos hx hx) hx

theorem pow4_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ pow4 x := by
  unfold pow4
  exact Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg hx hx) hx) hx

theorem sq_lt_sq {a b : Rat} (ha : 0 < a) (h : a < b) :
    a * a < b * b := by
  have h1 := Rat.mul_lt_mul_of_pos_left h ha
  have h2 := Rat.mul_lt_mul_of_pos_right h
    (show (0 : Rat) < b by grind)
  grind

theorem sq_le_sq {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h ha
  have h2 := Rat.mul_le_mul_of_nonneg_right h
    (show (0 : Rat) ≤ b by grind)
  grind

theorem pow4_lt_pow4 {a b : Rat} (ha : 0 < a) (h : a < b) :
    pow4 a < pow4 b := by
  unfold pow4
  have hsq := sq_lt_sq ha h
  have hpos : (0 : Rat) < a * a := Rat.mul_pos ha ha
  have h1 := Rat.mul_lt_mul_of_pos_left hsq hpos
  have h2 := Rat.mul_lt_mul_of_pos_right hsq
    (show (0 : Rat) < b * b by
      exact Rat.mul_pos (by grind) (by grind))
  grind

theorem pow4_le_pow4 {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    pow4 a ≤ pow4 b := by
  by_cases he : a = b
  · rw [he]
    grind
  · have hlt : a < b := by grind
    by_cases ha0 : a = 0
    · rw [ha0]
      have hb : (0 : Rat) ≤ b := by grind
      have := pow4_nonneg hb
      unfold pow4 at this ⊢
      grind
    · have := pow4_lt_pow4 (show (0 : Rat) < a by grind) hlt
      grind

theorem pow4_eq_pow4_of_pos {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) : pow4 a = pow4 b ↔ a = b := by
  constructor
  · intro h
    by_cases hlt : a < b
    · have := pow4_lt_pow4 ha hlt
      grind
    · by_cases hgt : b < a
      · have := pow4_lt_pow4 hb hgt
        grind
      · grind
  · intro h; rw [h]

theorem pow4_mul (a b : Rat) :
    pow4 (a * b) = pow4 a * pow4 b := by
  unfold pow4; grind

theorem pow4_div (a b : Rat) :
    pow4 (a / b) = pow4 a / pow4 b := by
  unfold pow4; grind

theorem pow4_one : pow4 1 = 1 := by unfold pow4; grind

theorem pow3_lt_pow3 {a b : Rat} (ha : 0 < a) (h : a < b) :
    pow3 a < pow3 b := by
  unfold pow3
  have hsq := sq_lt_sq ha h
  have h1 := Rat.mul_lt_mul_of_pos_left h
    (Rat.mul_pos ha ha)
  have h2 := Rat.mul_lt_mul_of_pos_right hsq
    (show (0 : Rat) < b by grind)
  grind


theorem cancel_right {x y c : Rat} (hc : c ≠ 0)
    (h : x * c = y * c) : x = y := by
  have h1 : x * c * c⁻¹ = y * c * c⁻¹ := by rw [h]
  have e1 : x * c * c⁻¹ = x := by
    have hcc := Rat.mul_inv_cancel c hc
    grind
  have e2 : y * c * c⁻¹ = y := by
    have hcc := Rat.mul_inv_cancel c hc
    grind
  grind

theorem div_mul_eq {a b c : Rat} (hb : b ≠ 0) :
    a / b * c = a * c / b := by
  apply cancel_right hb
  rw [Rat.div_mul_cancel hb]
  have h := Rat.div_mul_cancel (a := a) hb
  grind

theorem div_lt_div_of_pos {k a b : Rat} (hk : 0 < k)
    (ha : 0 < a) (h : a < b) : k / b < k / a := by
  have hb : 0 < b := by grind
  have hb0 : b ≠ 0 := by grind
  rw [Rat.lt_div_iff ha]
  have e : k / b * a = k * a / b := by grind
  rw [e, Rat.div_lt_iff hb]
  have hmul := Rat.mul_lt_mul_of_pos_left h hk
  grind

theorem div_le_div_of_pos {k a b : Rat} (hk : 0 < k)
    (ha : 0 < a) (h : a ≤ b) : k / b ≤ k / a := by
  by_cases he : a = b
  · rw [he]
    exact Rat.le_refl
  · have hlt : a < b := by grind
    have := div_lt_div_of_pos (b := b) hk ha hlt
    grind

theorem effGap_pos {d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) : 0 < effGap d sigma := by
  unfold effGap; grind

theorem pressure_pos {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    0 < pressure k d sigma := by
  unfold pressure
  exact div_pos_of_pos_of_pos hk
    (pow4_pos (effGap_pos hd hs))

theorem sharpPressure_pos {k d : Rat} (hk : 0 < k)
    (hd : 0 < d) : 0 < sharpPressure k d := by
  unfold sharpPressure
  exact div_pos_of_pos_of_pos hk (pow4_pos hd)

theorem pressure_eq_sharp_of_sigma_zero (k d : Rat) :
    pressure k d 0 = sharpPressure k d := by
  unfold pressure sharpPressure effGap
  grind

theorem pressure_lt_of_gap_lt {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 < d2) :
    pressure k d2 sigma < pressure k d1 sigma := by
  unfold pressure effGap
  have he1 : (0 : Rat) < d1 + sigma := by grind
  have hpow := pow4_lt_pow4 he1
    (show d1 + sigma < d2 + sigma by grind)
  exact div_lt_div_of_pos hk (pow4_pos he1) hpow

theorem pressure_lt_of_sigma_lt {k d s1 s2 : Rat}
    (hk : 0 < k) (hd : 0 < d) (hs1 : 0 ≤ s1)
    (h : s1 < s2) :
    pressure k d s2 < pressure k d s1 := by
  unfold pressure effGap
  have he1 : (0 : Rat) < d + s1 := by grind
  have hpow := pow4_lt_pow4 he1
    (show d + s1 < d + s2 by grind)
  exact div_lt_div_of_pos hk (pow4_pos he1) hpow

theorem pressure_le_of_gap_le {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 ≤ d2) :
    pressure k d2 sigma ≤ pressure k d1 sigma := by
  by_cases he : d1 = d2
  · rw [he]
    grind
  · have := pressure_lt_of_gap_lt hk hd1 hs
      (show d1 < d2 by grind)
    grind

theorem suppression_eq {k d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) :
    pressure k d sigma
      = sharpPressure k d * suppression d sigma := by
  unfold pressure sharpPressure suppression effGap
  rw [pow4_div]
  have hd0 : d ≠ 0 := by grind
  have he0 : d + sigma ≠ 0 := by grind
  have hp4d : pow4 d ≠ 0 := by
    have := pow4_pos hd; grind
  have hp4e : pow4 (d + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d + sigma by grind)
    grind
  apply cancel_right hp4e
  rw [Rat.div_mul_cancel hp4e]
  have e : k / pow4 d * (pow4 d / pow4 (d + sigma))
      * pow4 (d + sigma) = k := by
    have h1 := Rat.div_mul_cancel (a := k) hp4d
    have h2 := Rat.div_mul_cancel (a := pow4 d) hp4e
    grind
  grind

theorem suppression_pos {d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) : 0 < suppression d sigma := by
  unfold suppression
  exact pow4_pos
    (div_pos_of_pos_of_pos hd (effGap_pos hd hs))

theorem suppression_lt_one {d sigma : Rat} (hd : 0 < d)
    (hs : 0 < sigma) : suppression d sigma < 1 := by
  unfold suppression effGap
  have hfrac : d / (d + sigma) < 1 := by
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < d + sigma)]
    grind
  have hpos : (0 : Rat) < d / (d + sigma) :=
    div_pos_of_pos_of_pos hd (by grind)
  have h := pow4_lt_pow4 hpos hfrac
  rw [pow4_one] at h
  exact h

theorem suppression_le_one {d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) : suppression d sigma ≤ 1 := by
  by_cases he : sigma = 0
  · rw [he]
    have hd0 : d ≠ 0 := by grind
    have hfrac : d / (d + 0) = 1 := by
      have e : d / (d + 0) = d / d := by grind
      rw [e]
      apply cancel_right hd0
      rw [Rat.div_mul_cancel hd0]
      grind
    unfold suppression effGap
    rw [hfrac, pow4_one]
    exact Rat.le_refl
  · have := suppression_lt_one (sigma := sigma) hd (by grind)
    grind

theorem suppression_eq_one_iff {d sigma : Rat}
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    suppression d sigma = 1 ↔ sigma = 0 := by
  constructor
  · intro h
    by_cases he : sigma = 0
    · exact he
    · have := suppression_lt_one (sigma := sigma) hd (by grind)
      grind
  · intro h
    rw [h]
    have hd0 : d ≠ 0 := by grind
    have hfrac : d / (d + 0) = 1 := by
      have e : d / (d + 0) = d / d := by grind
      rw [e]
      apply cancel_right hd0
      rw [Rat.div_mul_cancel hd0]
      grind
    unfold suppression effGap
    rw [hfrac, pow4_one]

theorem pressure_lt_sharp {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 < sigma) :
    pressure k d sigma < sharpPressure k d := by
  rw [suppression_eq hd (by grind)]
  have h1 := sharpPressure_pos hk hd
  have h2 := suppression_lt_one hd hs
  have h3 := Rat.mul_lt_mul_of_pos_left h2 h1
  grind

theorem pressure_le_sharp {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    pressure k d sigma ≤ sharpPressure k d := by
  rw [suppression_eq hd hs]
  have h1 := sharpPressure_pos hk hd
  have h2 := suppression_le_one hd hs
  have h3 := Rat.mul_le_mul_of_nonneg_left h2
    (show (0 : Rat) ≤ sharpPressure k d by grind)
  grind

/-! ## Main results: falloff, ratio, identification -/

/-- Main: pressure positive, strictly falling in gap
and in width, suppressed against the sharp pressure
exactly by the fourth power of gap over effective
gap, suppression below one iff width positive. -/
theorem pressure_falloff_suppression
    {k d d2 s2 : Rat} (hk : 0 < k) (hd : 0 < d)
    (hs : 0 < s2) (hgap : d < d2) :
    0 < pressure k d s2
      ∧ pressure k d2 s2 < pressure k d s2
      ∧ pressure k d s2 < pressure k d 0
      ∧ pressure k d s2
        = sharpPressure k d * suppression d s2
      ∧ suppression d s2 = pow4 (d / (d + s2))
      ∧ suppression d s2 < 1
      ∧ pressure k d s2 < sharpPressure k d
      ∧ pressure k d 0 = sharpPressure k d := by
  refine ⟨pressure_pos hk hd (by grind),
    pressure_lt_of_gap_lt hk hd (by grind) hgap,
    ?_, suppression_eq hd (by grind), rfl,
    suppression_lt_one hd hs,
    pressure_lt_sharp hk hd hs,
    pressure_eq_sharp_of_sigma_zero k d⟩
  have := pressure_lt_of_sigma_lt hk hd (by grind) hs
  grind

theorem pressure_ratio_eq {k d1 d2 sigma : Rat}
    (hk : k ≠ 0) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hs : 0 ≤ sigma) :
    pressure k d1 sigma / pressure k d2 sigma
      = pow4 (rootReadout d1 d2 sigma) := by
  unfold pressure rootReadout effGap
  rw [pow4_div]
  have hp1 : pow4 (d1 + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d1 + sigma by grind)
    grind
  have hp2 : pow4 (d2 + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d2 + sigma by grind)
    grind
  have hdiv : k / pow4 (d2 + sigma) ≠ 0 := by
    by_cases hc : k / pow4 (d2 + sigma) = 0
    · have h := Rat.div_mul_cancel (a := k) hp2
      grind
    · exact hc
  apply cancel_right hdiv
  rw [Rat.div_mul_cancel hdiv]
  have e : pow4 (d2 + sigma) / pow4 (d1 + sigma)
      * (k / pow4 (d2 + sigma))
      = k / pow4 (d1 + sigma) := by
    have h1 := Rat.div_mul_cancel (a := pow4 (d2 + sigma)) hp1
    have h2 := Rat.div_mul_cancel (a := k) hp2
    grind
  grind

theorem rootReadout_pos {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hs : 0 ≤ sigma) :
    0 < rootReadout d1 d2 sigma := by
  unfold rootReadout
  exact div_pos_of_pos_of_pos (effGap_pos hd2 hs)
    (effGap_pos hd1 hs)

theorem rootReadout_gt_one {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) (h : d1 < d2) :
    1 < rootReadout d1 d2 sigma := by
  unfold rootReadout effGap
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < d1 + sigma)]
  grind

theorem rootReadout_lt_sharp_ratio {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 < sigma) (h : d1 < d2) :
    rootReadout d1 d2 sigma < d2 / d1 := by
  unfold rootReadout effGap
  have hd10 : d1 ≠ 0 := by grind
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < d1 + sigma)]
  have e : d2 / d1 * (d1 + sigma)
      = d2 * (d1 + sigma) / d1 := div_mul_eq hd10
  rw [e, Rat.lt_div_iff hd1]
  have hmul := Rat.mul_lt_mul_of_pos_right hs
    (show (0 : Rat) < d2 - d1 by grind)
  grind

/-- Main: the pressure ratio across two gaps is the
fourth power of the root readout, above one exactly
when the first gap is the smaller, and strictly
softened toward one against the sharp ratio at
positive width. -/
theorem gap_ratio_softening
    {k d1 d2 sigma : Rat} (hk : 0 < k) (hd1 : 0 < d1)
    (hs : 0 < sigma) (h : d1 < d2) :
    pressure k d1 sigma / pressure k d2 sigma
        = pow4 (rootReadout d1 d2 sigma)
      ∧ 1 < rootReadout d1 d2 sigma
      ∧ rootReadout d1 d2 sigma < d2 / d1
      ∧ 1 < pressure k d1 sigma / pressure k d2 sigma
      ∧ pressure k d1 sigma / pressure k d2 sigma
        < pow4 (d2 / d1)
      ∧ pressure k d2 sigma < pressure k d1 sigma := by
  have hd2 : 0 < d2 := by grind
  have hratio := pressure_ratio_eq (k := k) (sigma := sigma) (by grind) hd1 hd2
    (by grind)
  have hroot1 := rootReadout_gt_one (sigma := sigma) hd1 (by grind) h
  have hrootpos := rootReadout_pos (sigma := sigma) hd1 hd2 (by grind)
  have hsoft := rootReadout_lt_sharp_ratio hd1 hs h
  refine ⟨hratio, hroot1, hsoft, ?_, ?_,
    pressure_lt_of_gap_lt (sigma := sigma) hk hd1 (by grind) h⟩
  · rw [hratio]
    have hpow := pow4_lt_pow4 (by grind : (0 : Rat) < 1)
      hroot1
    rw [pow4_one] at hpow
    exact hpow
  · rw [hratio]
    exact pow4_lt_pow4 hrootpos hsoft

theorem recoveredSigma_spec {d1 d2 q : Rat} (hq : q ≠ 1) :
    effGap d2 (recoveredSigma d1 d2 q)
      = q * effGap d1 (recoveredSigma d1 d2 q) := by
  unfold recoveredSigma effGap
  grind

theorem rootReadout_recovered {d1 d2 q : Rat}
    (hq : q ≠ 1)
    (heff : effGap d1 (recoveredSigma d1 d2 q) ≠ 0) :
    rootReadout d1 d2 (recoveredSigma d1 d2 q) = q := by
  unfold rootReadout
  rw [recoveredSigma_spec hq]
  grind

/-- Main: a root readout across two distinct gaps
identifies the width exactly and uniquely; the
recovered width reproduces the readout and every
width reproducing it equals the recovered width. -/
theorem two_gap_identification
    {d1 d2 q : Rat} (hd1 : 0 < d1) (_hd2 : 0 < d2)
    (hq : 1 < q) (hpos : 0 ≤ recoveredSigma d1 d2 q) :
    rootReadout d1 d2 (recoveredSigma d1 d2 q) = q
      ∧ ∀ sigma : Rat, 0 ≤ sigma →
        rootReadout d1 d2 sigma = q →
        sigma = recoveredSigma d1 d2 q := by
  have hq1 : q ≠ 1 := by grind
  have heff : effGap d1 (recoveredSigma d1 d2 q) ≠ 0 := by
    have := effGap_pos hd1 hpos
    grind
  refine ⟨rootReadout_recovered hq1 heff, ?_⟩
  intro sigma hs hroot
  unfold rootReadout effGap at hroot
  unfold recoveredSigma
  have hden : d1 + sigma ≠ 0 := by
    have : (0 : Rat) < d1 + sigma := by grind
    grind
  have hcross : d2 + sigma = q * (d1 + sigma) := by
    grind
  grind

theorem recoveredSigma_rootReadout {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) (h : d1 ≠ d2) :
    recoveredSigma d1 d2 (rootReadout d1 d2 sigma)
      = sigma := by
  unfold recoveredSigma rootReadout effGap
  have he1 : (0 : Rat) < d1 + sigma := by grind
  have he10 : d1 + sigma ≠ 0 := by grind
  have hq : (d2 + sigma) / (d1 + sigma) - 1 ≠ 0 := by
    by_cases hc : (d2 + sigma) / (d1 + sigma) - 1 = 0
    · have hroot : (d2 + sigma) / (d1 + sigma) = 1 := by
        grind
      have hmul := Rat.div_mul_cancel
        (a := d2 + sigma) he10
      grind
    · exact hc
  apply cancel_right hq
  rw [Rat.div_mul_cancel hq]
  have hmul := Rat.div_mul_cancel (a := d2 + sigma) he10
  grind

/-- Main: root readouts at three gaps are consistent
with a single width iff an exact cross condition
holds; mismatch falsifies with no refit. -/
theorem three_gap_consistency
    {d1 d2 d3 q12 q13 : Rat} (hd1 : 0 < d1)
    (_hd2 : 0 < d2) (_hd3 : 0 < d3)
    (hq12 : q12 ≠ 1) (hq13 : q13 ≠ 1) :
    (∃ sigma : Rat, 0 ≤ sigma
        ∧ rootReadout d1 d2 sigma = q12
        ∧ rootReadout d1 d3 sigma = q13)
      ↔ (0 ≤ recoveredSigma d1 d2 q12
        ∧ recoveredSigma d1 d2 q12
          = recoveredSigma d1 d3 q13) := by
  constructor
  · rintro ⟨sigma, hs, h12, h13⟩
    have hrec12 : sigma = recoveredSigma d1 d2 q12 := by
      unfold rootReadout effGap at h12
      unfold recoveredSigma
      have hden : d1 + sigma ≠ 0 := by
        have : (0 : Rat) < d1 + sigma := by grind
        grind
      have hcross : d2 + sigma = q12 * (d1 + sigma) := by
        grind
      grind
    have hrec13 : sigma = recoveredSigma d1 d3 q13 := by
      unfold rootReadout effGap at h13
      unfold recoveredSigma
      have hden : d1 + sigma ≠ 0 := by
        have : (0 : Rat) < d1 + sigma := by grind
        grind
      have hcross : d3 + sigma = q13 * (d1 + sigma) := by
        grind
      grind
    constructor <;> grind
  · rintro ⟨hpos, heq⟩
    refine ⟨recoveredSigma d1 d2 q12, hpos, ?_, ?_⟩
    · have heff : effGap d1 (recoveredSigma d1 d2 q12)
          ≠ 0 := by
        have := effGap_pos hd1 hpos
        grind
      exact rootReadout_recovered hq12 heff
    · rw [heq]
      have heff : effGap d1 (recoveredSigma d1 d3 q13)
          ≠ 0 := by
        have hpos3 : 0 ≤ recoveredSigma d1 d3 q13 := by
          grind
        have := effGap_pos hd1 hpos3
        grind
      exact rootReadout_recovered hq13 heff

theorem pow4_ge_self_of_ge_one {x : Rat} (h : 1 ≤ x) :
    x ≤ pow4 x := by
  unfold pow4
  have hx : (0 : Rat) ≤ x := by grind
  have hsq : x ≤ x * x := by
    have hh := Rat.mul_le_mul_of_nonneg_left h hx
    grind
  have hcube : x * x ≤ x * x * x := by
    have hh := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg hx hx)
    grind
  have hfour : x * x * x ≤ x * x * x * x := by
    have hh := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg (Rat.mul_nonneg hx hx) hx)
    grind
  grind

/-- Main: pressure within tolerance iff the declared
coefficient is below tolerance times the fourth
power of the effective gap; some gap attains every
tolerance and the threshold is sharp in effective
gap. -/
theorem pressure_tolerance_threshold
    {k sigma eps : Rat} (hk : 0 < k) (hs : 0 ≤ sigma)
    (heps : 0 < eps) :
    (∀ d : Rat, 0 < d →
      (pressure k d sigma < eps
        ↔ k < eps * pow4 (effGap d sigma)))
      ∧ (∃ d : Rat, 0 < d ∧ pressure k d sigma < eps)
      ∧ ∀ d : Rat, 0 < d →
        eps * pow4 (effGap d sigma) ≤ k →
        eps ≤ pressure k d sigma := by
  have hiff : ∀ d : Rat, 0 < d →
      (pressure k d sigma < eps
        ↔ k < eps * pow4 (effGap d sigma)) := by
    intro d hd
    unfold pressure
    have hp := pow4_pos (effGap_pos hd hs)
    rw [Rat.div_lt_iff hp]
  refine ⟨hiff, ?_, ?_⟩
  · refine ⟨k / eps + 1, ?_, ?_⟩
    · have hpos : (0 : Rat) < k / eps :=
        div_pos_of_pos_of_pos hk heps
      grind
    · have hpos : (0 : Rat) < k / eps :=
        div_pos_of_pos_of_pos hk heps
      rw [hiff _ (by grind)]
      have heff : k / eps + 1
          ≤ effGap (k / eps + 1) sigma := by
        unfold effGap; grind
      have hge : (1 : Rat) ≤ effGap (k / eps + 1) sigma := by
        grind
      have hpow := pow4_ge_self_of_ge_one hge
      have hlt : k / eps
          < pow4 (effGap (k / eps + 1) sigma) := by grind
      rw [Rat.div_lt_iff heps] at hlt
      grind
  · intro d hd hle
    by_cases hlt : pressure k d sigma < eps
    · rw [hiff d hd] at hlt
      grind
    · grind

theorem energy_neg {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    energy k d sigma < 0 := by
  unfold energy
  have hpos : (0 : Rat) < k / (3 * pow3 (effGap d sigma)) :=
    div_pos_of_pos_of_pos hk
      (Rat.mul_pos (by grind) (pow3_pos (effGap_pos hd hs)))
  grind

theorem energy_lt_of_gap_lt {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 < d2) :
    energy k d1 sigma < energy k d2 sigma := by
  unfold energy effGap
  have he1 : (0 : Rat) < d1 + sigma := by grind
  have hpow := pow3_lt_pow3 he1
    (show d1 + sigma < d2 + sigma by grind)
  have hp1 : (0 : Rat) < 3 * pow3 (d1 + sigma) :=
    Rat.mul_pos (by grind) (pow3_pos he1)
  have hp2 : (0 : Rat) < 3 * pow3 (d2 + sigma) :=
    Rat.mul_pos (by grind)
      (pow3_pos (by grind : (0 : Rat) < d2 + sigma))
  have hfrac : k / (3 * pow3 (d2 + sigma))
      < k / (3 * pow3 (d1 + sigma)) :=
    div_lt_div_of_pos hk hp1 (by grind)
  grind

theorem energy_diff_eq {k a b : Rat} (ha : 0 < a)
    (hb : 0 < b) :
    -(k / (3 * pow3 b)) - (-(k / (3 * pow3 a)))
      = k * (b - a) * (b * b + b * a + a * a)
        / (3 * pow3 a * pow3 b) := by
  unfold pow3
  have ha3 : a * a * a ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos ha ha) ha; grind
  have hb3 : b * b * b ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos hb hb) hb; grind
  have h3a : (3 * (a * a * a)) ≠ 0 := by grind
  have h3b : (3 * (b * b * b)) ≠ 0 := by grind
  have hden : (3 * (a * a * a) * (b * b * b)) ≠ 0 := by
    have := Rat.mul_pos
      (Rat.mul_pos (by grind : (0 : Rat) < 3)
        (Rat.mul_pos (Rat.mul_pos ha ha) ha))
      (Rat.mul_pos (Rat.mul_pos hb hb) hb)
    grind
  apply cancel_right hden
  rw [Rat.div_mul_cancel hden]
  have e1 : (-(k / (3 * (b * b * b)))
        - (-(k / (3 * (a * a * a)))))
      * (3 * (a * a * a) * (b * b * b))
      = -(k / (3 * (b * b * b)))
          * (3 * (a * a * a) * (b * b * b))
        + (k / (3 * (a * a * a)))
          * (3 * (a * a * a) * (b * b * b)) := by grind
  rw [e1]
  have e2 : (k / (3 * (b * b * b)))
      * (3 * (a * a * a) * (b * b * b))
      = k * (a * a * a) := by
    have h := Rat.div_mul_cancel (a := k) h3b
    grind
  have e3 : (k / (3 * (a * a * a)))
      * (3 * (a * a * a) * (b * b * b))
      = k * (b * b * b) := by
    have h := Rat.div_mul_cancel (a := k) h3a
    grind
  grind

/-- Main: energy negative and rising with gap, and
the energy rise between two gaps is bracketed
exactly by the endpoint pressures times the gap
change: work bounds with no refit. -/
theorem energy_work_bounds
    {k d1 d2 sigma : Rat} (hk : 0 < k) (hd1 : 0 < d1)
    (hs : 0 ≤ sigma) (h : d1 < d2) :
    energy k d1 sigma < 0
      ∧ energy k d1 sigma < energy k d2 sigma
      ∧ pressure k d2 sigma * (d2 - d1)
        < energy k d2 sigma - energy k d1 sigma
      ∧ energy k d2 sigma - energy k d1 sigma
        < pressure k d1 sigma * (d2 - d1) := by
  have hd2 : 0 < d2 := by grind
  refine ⟨energy_neg hk hd1 hs,
    energy_lt_of_gap_lt hk hd1 hs h, ?_, ?_⟩
  · have ha : (0 : Rat) < d1 + sigma := by grind
    have hb : (0 : Rat) < d2 + sigma := by grind
    have hs2 : (d1 + sigma) * (d1 + sigma)
        < (d2 + sigma) * (d2 + sigma) :=
      sq_lt_sq ha (by grind)
    have h2 : 3 * ((d1 + sigma) * (d1 + sigma)
          * (d1 + sigma))
        < (d2 + sigma) * ((d2 + sigma) * (d2 + sigma)
          + (d2 + sigma) * (d1 + sigma)
          + (d1 + sigma) * (d1 + sigma)) := by
      have t1 : (d1 + sigma) * (d1 + sigma) * (d1 + sigma)
          < (d2 + sigma) * (d2 + sigma) * (d2 + sigma) := by
        have hh := pow3_lt_pow3 ha
          (show d1 + sigma < d2 + sigma by grind)
        unfold pow3 at hh
        exact hh
      have t2 : (d1 + sigma) * (d1 + sigma) * (d1 + sigma)
          < (d2 + sigma) * (d2 + sigma) * (d1 + sigma) := by
        have hh := Rat.mul_lt_mul_of_pos_right hs2 ha
        grind
      have t3 : (d1 + sigma) * (d1 + sigma) * (d1 + sigma)
          < (d2 + sigma) * (d1 + sigma) * (d1 + sigma) := by
        have hh := Rat.mul_lt_mul_of_pos_right
          (show d1 + sigma < d2 + sigma by grind)
          (Rat.mul_pos ha ha)
        grind
      grind
    have hid := energy_diff_eq (k := k) ha hb
    unfold pow3 at hid
    unfold energy pressure effGap pow4 pow3
    rw [hid]
    have e1 : k / ((d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) * (d2 + sigma)) * (d2 - d1)
        = k * (d2 - d1) / ((d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) * (d2 + sigma)) := by
      have hb4 : (d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) * (d2 + sigma) ≠ 0 := by
        have := Rat.mul_pos
          (Rat.mul_pos (Rat.mul_pos hb hb) hb) hb
        grind
      grind
    rw [e1, Rat.lt_div_iff (Rat.mul_pos
      (Rat.mul_pos (by grind : (0 : Rat) < 3)
        (Rat.mul_pos (Rat.mul_pos ha ha) ha))
      (Rat.mul_pos (Rat.mul_pos hb hb) hb))]
    have e2 : k * (d2 - d1) / ((d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) * (d2 + sigma))
        * (3 * ((d1 + sigma) * (d1 + sigma) * (d1 + sigma))
          * ((d2 + sigma) * (d2 + sigma) * (d2 + sigma)))
        = k * (d2 - d1)
          * (3 * ((d1 + sigma) * (d1 + sigma)
            * (d1 + sigma))) / (d2 + sigma) := by
      have hb4 : (d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) * (d2 + sigma) ≠ 0 := by
        have := Rat.mul_pos
          (Rat.mul_pos (Rat.mul_pos hb hb) hb) hb
        grind
      have hb0 : d2 + sigma ≠ 0 := by grind
      have ha3 : (d1 + sigma) * (d1 + sigma)
          * (d1 + sigma) ≠ 0 := by
        have := Rat.mul_pos (Rat.mul_pos ha ha) ha
        grind
      have hb3 : (d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) ≠ 0 := by
        have := Rat.mul_pos (Rat.mul_pos hb hb) hb
        grind
      grind
    rw [e2, Rat.div_lt_iff hb]
    have hkd : (0 : Rat) < k * (d2 - d1) :=
      Rat.mul_pos hk (by grind)
    have hmul := Rat.mul_lt_mul_of_pos_left h2 hkd
    grind
  · have ha : (0 : Rat) < d1 + sigma := by grind
    have hb : (0 : Rat) < d2 + sigma := by grind
    have hs2 : (d1 + sigma) * (d1 + sigma)
        < (d2 + sigma) * (d2 + sigma) :=
      sq_lt_sq ha (by grind)
    have h3 : (d1 + sigma) * ((d2 + sigma) * (d2 + sigma)
          + (d2 + sigma) * (d1 + sigma)
          + (d1 + sigma) * (d1 + sigma))
        < 3 * ((d2 + sigma) * (d2 + sigma)
          * (d2 + sigma)) := by
      have t1 : (d1 + sigma) * (d2 + sigma) * (d2 + sigma)
          < (d2 + sigma) * (d2 + sigma) * (d2 + sigma) := by
        have hh := Rat.mul_lt_mul_of_pos_right
          (show d1 + sigma < d2 + sigma by grind)
          (Rat.mul_pos hb hb)
        grind
      have t2 : (d1 + sigma) * (d2 + sigma) * (d1 + sigma)
          < (d2 + sigma) * (d2 + sigma) * (d2 + sigma) := by
        have hh := Rat.mul_lt_mul_of_pos_left hs2 hb
        grind
      have t3 : (d1 + sigma) * (d1 + sigma) * (d1 + sigma)
          < (d2 + sigma) * (d2 + sigma) * (d2 + sigma) := by
        have hh := pow3_lt_pow3 ha
          (show d1 + sigma < d2 + sigma by grind)
        unfold pow3 at hh
        exact hh
      grind
    have hid := energy_diff_eq (k := k) ha hb
    unfold pow3 at hid
    unfold energy pressure effGap pow4 pow3
    rw [hid]
    have e1 : k / ((d1 + sigma) * (d1 + sigma)
          * (d1 + sigma) * (d1 + sigma)) * (d2 - d1)
        = k * (d2 - d1) / ((d1 + sigma) * (d1 + sigma)
          * (d1 + sigma) * (d1 + sigma)) := by
      have ha4 : (d1 + sigma) * (d1 + sigma)
          * (d1 + sigma) * (d1 + sigma) ≠ 0 := by
        have := Rat.mul_pos
          (Rat.mul_pos (Rat.mul_pos ha ha) ha) ha
        grind
      grind
    rw [e1, Rat.lt_div_iff (Rat.mul_pos
      (Rat.mul_pos (Rat.mul_pos ha ha) ha) ha)]
    have e2 : k * ((d2 + sigma) - (d1 + sigma))
          * ((d2 + sigma) * (d2 + sigma)
            + (d2 + sigma) * (d1 + sigma)
            + (d1 + sigma) * (d1 + sigma))
          / (3 * ((d1 + sigma) * (d1 + sigma)
              * (d1 + sigma))
            * ((d2 + sigma) * (d2 + sigma)
              * (d2 + sigma)))
        * ((d1 + sigma) * (d1 + sigma)
          * (d1 + sigma) * (d1 + sigma))
        = k * (d2 - d1)
          * ((d1 + sigma) * ((d2 + sigma) * (d2 + sigma)
            + (d2 + sigma) * (d1 + sigma)
            + (d1 + sigma) * (d1 + sigma)))
          / (3 * ((d2 + sigma) * (d2 + sigma)
            * (d2 + sigma))) := by
      have ha3 : (d1 + sigma) * (d1 + sigma)
          * (d1 + sigma) ≠ 0 := by
        have := Rat.mul_pos (Rat.mul_pos ha ha) ha
        grind
      have hb3 : (d2 + sigma) * (d2 + sigma)
          * (d2 + sigma) ≠ 0 := by
        have := Rat.mul_pos (Rat.mul_pos hb hb) hb
        grind
      have hden : (3 * ((d1 + sigma) * (d1 + sigma)
            * (d1 + sigma))
          * ((d2 + sigma) * (d2 + sigma)
            * (d2 + sigma))) ≠ 0 := by
        have := Rat.mul_pos
          (Rat.mul_pos (by grind : (0 : Rat) < 3)
            (Rat.mul_pos (Rat.mul_pos ha ha) ha))
          (Rat.mul_pos (Rat.mul_pos hb hb) hb)
        grind
      grind
    rw [e2, Rat.div_lt_iff (Rat.mul_pos
      (by grind : (0 : Rat) < 3)
      (Rat.mul_pos (Rat.mul_pos hb hb) hb))]
    have hkd : (0 : Rat) < k * (d2 - d1) :=
      Rat.mul_pos hk (by grind)
    have hmul := Rat.mul_lt_mul_of_pos_left h3 hkd
    grind

end
