/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Gravitational-wave echo interface: bounce train and width

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known interface relations
and the specified dynamics. No values are assigned,
no data is invented, and no echo detection is claimed.

Known relations, stated plainly: a wave meeting an
impedance step reflects with coefficient
`(q - p) / (q + p)` at declared impedances `p, q`;
reflected plus transmitted energy fractions sum to
one; a cavity of declared width `L` traversed at
declared speed `c` returns an echo after the round
trip `2 * L / c`; successive echoes multiply by the
retention each round trip. Joe's candidate: a density
sector interface of width sigma is such a cavity, so
an echo train would read the width through its delay
and the impedance step through its amplitude ratio,
while energy alone cannot read the sign. Whether any
physical sector realizes this remains open; the
dynamics, attainment, identification, obstructions,
and kill criteria are what is proved.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.GravitationalWaveEchoInterface

public section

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


/-! ## Interface, echo train, delay readouts -/

/-- Reflection coefficient at declared impedances
`p` (incident side) and `q` (far side). -/
@[expose] def reflect (p q : Rat) : Rat := (q - p) / (q + p)

/-- Transmitted energy fraction at the same step. -/
@[expose] def transmit (p q : Rat) : Rat :=
  4 * p * q / ((p + q) * (p + q))

/-- Amplitude of echo number `n` from declared
starting amplitude `A` at retention `R` per round
trip. -/
@[expose] def echoAmp (A R : Rat) (n : Nat) : Rat :=
  A * powR R n

/-- Energy of echo number `n` from declared starting
energy `E`: retention squared per round trip. -/
@[expose] def echoEnergy (E R : Rat) (n : Nat) : Rat :=
  E * powR (R * R) n

/-- Round-trip echo delay across declared cavity
width `L` at declared speed `c`. -/
@[expose] def delay (L c : Rat) : Rat := 2 * L / c

/-- Arrival time of echo `n` after declared start
time `t`. -/
@[expose] def arrival (t L c : Rat) (n : Nat) : Rat :=
  t + n * delay L c

/-- Retention of a two-interface cavity: product of
the two reflection coefficients. -/
@[expose] def retention (r s : Rat) : Rat := r * s

/-- Width relaxation step toward declared target
width at declared gain `g`. -/
@[expose] def widthStep (g target w : Rat) : Rat :=
  w + g * (target - w)

/-- Cumulative echo energy over the first `n`
echoes. -/
@[expose] def cumEnergy (E R : Rat) (n : Nat) : Rat :=
  sumR (fun k => echoEnergy E R k) n

theorem reflect_eq (p q : Rat) :
    reflect p q = (q - p) / (q + p) := rfl

theorem reflect_self {p : Rat} (_hp : p ≠ 0) :
    reflect p p = 0 := by
  unfold reflect; grind

theorem reflect_swap (p q : Rat) :
    reflect q p = - reflect p q := by
  unfold reflect; grind

theorem reflect_lt_one {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) : reflect p q < 1 := by
  unfold reflect
  exact div_lt_one_of_lt_of_pos (by grind) (by grind)

theorem neg_one_lt_reflect {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) : -1 < reflect p q := by
  unfold reflect
  rw [Rat.lt_div_iff (by grind : (0:Rat) < q + p)]
  grind

theorem reflect_pos_iff {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    0 < reflect p q ↔ p < q := by
  unfold reflect
  constructor
  · intro h
    by_cases hlt : p < q
    · exact hlt
    · exfalso
      by_cases hz : q - p = 0
      · rw [hz] at h; grind
      · have hpos : 0 < (p - q) / (q + p) :=
          div_pos_of_pos_of_pos (by grind) (by grind)
        have e : (p - q) / (q + p)
            = -((q - p) / (q + p)) := by grind
        grind
  · intro h
    exact div_pos_of_pos_of_pos (by grind) (by grind)

theorem reflect_neg_iff {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    reflect p q < 0 ↔ q < p := by
  have h := reflect_pos_iff hq hp
  rw [reflect_swap] at h
  constructor <;> intro hc <;> grind

theorem reflect_eq_zero_iff {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    reflect p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_cases he : p = q
    · exact he
    · exfalso
      by_cases hlt : p < q
      · have := (reflect_pos_iff hp hq).mpr hlt; grind
      · have := (reflect_neg_iff hp hq).mpr (by grind); grind
  · intro h; rw [h]; exact reflect_self (by grind)

theorem absR_reflect_lt_one {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    absR (reflect p q) < 1 := by
  by_cases h : 0 ≤ reflect p q
  · rw [absR_of_nonneg h]; exact reflect_lt_one hp hq
  · rw [absR_of_nonpos (by grind)]
    have := neg_one_lt_reflect hp hq; grind

theorem reflect_sq_add_transmit {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    reflect p q * reflect p q + transmit p q = 1 := by
  unfold reflect transmit
  have h : q + p ≠ 0 := by grind
  have h2 : p + q ≠ 0 := by grind
  grind

theorem transmit_pos {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) : 0 < transmit p q := by
  unfold transmit
  apply div_pos_of_pos_of_pos _ (sq_pos_of_ne (by grind))
  have := Rat.mul_pos hp hq; grind

theorem transmit_le_one {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) : transmit p q ≤ 1 := by
  have h := reflect_sq_add_transmit hp hq
  have hs := sq_nonneg (reflect p q); grind

theorem transmit_eq_one_iff {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    transmit p q = 1 ↔ p = q := by
  have h := reflect_sq_add_transmit hp hq
  constructor
  · intro ht
    have hr : reflect p q * reflect p q = 0 := by grind
    cases Rat.mul_eq_zero.mp hr with
    | inl h1 => exact (reflect_eq_zero_iff hp hq).mp h1
    | inr h1 => exact (reflect_eq_zero_iff hp hq).mp h1
  · intro he
    rw [he] at h
    rw [reflect_self (by grind : q ≠ 0)] at h; grind

theorem reflect_ratio_inverts {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    (1 + reflect p q) / (1 - reflect p q) = q / p := by
  unfold reflect
  have h1 : q + p ≠ 0 := by grind
  have h2 : (1:Rat) - (q - p) / (q + p) ≠ 0 := by
    have := reflect_lt_one hp hq
    unfold reflect at this; grind
  grind

theorem echoAmp_zero (A R : Rat) : echoAmp A R 0 = A := by
  unfold echoAmp; grind [powR]

theorem echoAmp_succ (A R : Rat) (n : Nat) :
    echoAmp A R (n + 1) = R * echoAmp A R n := by
  unfold echoAmp; rw [powR_succ]; grind

theorem echoAmp_one (A R : Rat) : echoAmp A R 1 = A * R := by
  unfold echoAmp; grind [powR]

theorem echoEnergy_zero (E R : Rat) :
    echoEnergy E R 0 = E := by
  unfold echoEnergy; grind [powR]

theorem absR_powR (r : Rat) (t : Nat) :
    absR (powR r t) = powR (absR r) t := by
  induction t with
  | zero => grind [powR, absR]
  | succ k ih =>
    rw [powR_succ, powR_succ, absR_mul, ih]

theorem absR_echoAmp (A R : Rat) (n : Nat) :
    absR (echoAmp A R n)
      = absR A * powR (absR R) n := by
  unfold echoAmp; rw [absR_mul, absR_powR]

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < absR a := by
  have hnn := absR_nonneg a
  by_cases hz : absR a = 0
  · exact absurd (absR_eq_zero.mp hz) h
  · grind

theorem powR_ne_zero {a : Rat} (h : a ≠ 0) (n : Nat) :
    powR a n ≠ 0 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h1 => exact h h1
    | inr h1 => exact ih h1

theorem echoEnergy_succ (E R : Rat) (n : Nat) :
    echoEnergy E R (n + 1) = (R * R) * echoEnergy E R n := by
  unfold echoEnergy; rw [powR_succ]; grind

theorem echo_ratio {A R : Rat} (hA : A ≠ 0) (n : Nat)
    (hR : R ≠ 0 ∨ n = 0) :
    echoAmp A R (n + 1) / echoAmp A R n = R := by
  rw [echoAmp_succ]
  have hne : echoAmp A R n ≠ 0 := by
    unfold echoAmp
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h1 => exact hA h1
    | inr h1 =>
      cases hR with
      | inl hr => exact powR_ne_zero hr n h1
      | inr hn => rw [hn] at h1; simp [powR] at h1
  grind

theorem echoEnergy_ratio {E R : Rat} (hE : E ≠ 0)
    (n : Nat) (hR : R ≠ 0 ∨ n = 0) :
    echoEnergy E R (n + 1) / echoEnergy E R n = R * R := by
  rw [echoEnergy_succ]
  have hne : echoEnergy E R n ≠ 0 := by
    unfold echoEnergy
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h1 => exact hE h1
    | inr h1 =>
      cases hR with
      | inl hr =>
        have hrr : R * R ≠ 0 := by
          intro hc2
          cases Rat.mul_eq_zero.mp hc2 with
          | inl h2 => exact hr h2
          | inr h2 => exact hr h2
        exact powR_ne_zero hrr n h1
      | inr hn => rw [hn] at h1; simp [powR] at h1
  grind

theorem delay_pos {L c : Rat} (hL : 0 < L)
    (hc : 0 < c) : 0 < delay L c := by
  unfold delay
  exact div_pos_of_pos_of_pos (by grind) hc

theorem delay_identifies_width {L c : Rat}
    (hc : c ≠ 0) : delay L c * c / 2 = L := by
  unfold delay; grind

theorem delay_identifies_speed {L c : Rat}
    (hc : c ≠ 0) (hL : L ≠ 0) :
    2 * L / delay L c = c := by
  unfold delay; grind

theorem delay_mono_width {L1 L2 c : Rat}
    (hc : 0 < c) (h : L1 < L2) :
    delay L1 c < delay L2 c := by
  have hdiff : delay L2 c - delay L1 c
      = 2 * (L2 - L1) / c := by
    unfold delay; grind
  have hpos : 0 < 2 * (L2 - L1) / c :=
    div_pos_of_pos_of_pos (by grind) hc
  grind

theorem delay_antitone_speed {L c1 c2 : Rat}
    (hL : 0 < L) (h1 : 0 < c1) (h : c1 < c2) :
    delay L c2 < delay L c1 := by
  have hdiff : delay L c1 - delay L c2
      = 2 * L * (c2 - c1) / (c1 * c2) := by
    unfold delay
    have hc1 : c1 ≠ 0 := by grind
    have hc2 : c2 ≠ 0 := by grind
    grind
  have hpos : 0 < 2 * L * (c2 - c1) / (c1 * c2) :=
    div_pos_of_pos_of_pos (by
      have := Rat.mul_pos hL (show (0:Rat) < c2 - c1 by grind)
      grind) (Rat.mul_pos h1 (by grind))
  grind

theorem arrival_zero (t L c : Rat) :
    arrival t L c 0 = t := by
  unfold arrival; grind

theorem arrival_succ_sub (t L c : Rat) (n : Nat) :
    arrival t L c (n + 1) - arrival t L c n = delay L c := by
  unfold arrival
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp
  rw [hcast]; grind

theorem arrival_strict_mono {t L c : Rat}
    (hL : 0 < L) (hc : 0 < c) (n : Nat) :
    arrival t L c n < arrival t L c (n + 1) := by
  have h := arrival_succ_sub t L c n
  have hd := delay_pos hL hc; grind

theorem retention_abs_lt_one {r s : Rat}
    (hr : absR r < 1) (hs : absR s < 1)
    (hr0 : r ≠ 0) (_hs0 : s ≠ 0) :
    absR (retention r s) < 1 := by
  unfold retention; rw [absR_mul]
  have h1 : 0 < absR r := absR_pos_of_ne hr0
  have h2 : 0 ≤ absR s := absR_nonneg s
  have hm := (Rat.mul_lt_mul_left h1).mpr hs
  grind

theorem cumEnergy_formula {E R : Rat}
    (h : R * R ≠ 1) (n : Nat) :
    cumEnergy E R n
      = E * ((1 - powR (R * R) n) / (1 - R * R)) := by
  unfold cumEnergy echoEnergy
  induction n with
  | zero => grind [sumR, powR]
  | succ k ih =>
    rw [sumR_succ, ih, powR_succ]
    have hd : (1:Rat) - R * R ≠ 0 := by grind
    grind

theorem cumEnergy_nonneg {E R : Rat} (hE : 0 ≤ E)
    (n : Nat) : 0 ≤ cumEnergy E R n := by
  unfold cumEnergy
  apply sumR_nonneg
  intro k
  unfold echoEnergy
  exact Rat.mul_nonneg hE (powR_nonneg (sq_nonneg R) k)

theorem cumEnergy_mono {E R : Rat} (hE : 0 ≤ E)
    (n : Nat) :
    cumEnergy E R n ≤ cumEnergy E R (n + 1) := by
  unfold cumEnergy
  rw [sumR_succ]
  have h : 0 ≤ echoEnergy E R n := by
    unfold echoEnergy
    exact Rat.mul_nonneg hE (powR_nonneg (sq_nonneg R) n)
  grind

theorem cumEnergy_bound {E R : Rat} (hE : 0 ≤ E)
    (hR : absR R < 1) (n : Nat) :
    cumEnergy E R n ≤ E / (1 - R * R) := by
  have hrr : R * R < 1 := by
    by_cases hs : 0 ≤ R
    · rw [absR_of_nonneg hs] at hR
      have h := (Rat.mul_lt_mul_right (show (0:Rat) < 1 by grind)).mpr hR
      by_cases hz : R = 0
      · rw [hz]; grind
      · have h2 := (Rat.mul_lt_mul_left (show (0:Rat) < R by grind)).mpr hR
        grind
    · rw [absR_of_nonpos (by grind)] at hR
      by_cases hz : R = 0
      · rw [hz]; grind
      · have hpos : (0:Rat) < -R := by grind
        have h2 := (Rat.mul_lt_mul_left hpos).mpr hR
        grind
  rw [cumEnergy_formula (by grind) n]
  have hd : (0:Rat) < 1 - R * R := by grind
  have hpow : 0 ≤ powR (R * R) n :=
    powR_nonneg (sq_nonneg R) n
  have hfrac : (1 - powR (R * R) n) / (1 - R * R)
      ≤ 1 / (1 - R * R) := by
    by_cases hc : (1 - powR (R * R) n) / (1 - R * R)
        ≤ 1 / (1 - R * R)
    · exact hc
    · exfalso
      have hlt : 1 / (1 - R * R)
          < (1 - powR (R * R) n) / (1 - R * R) := by grind
      rw [Rat.lt_div_iff hd] at hlt
      have e : 1 / (1 - R * R) * (1 - R * R) = 1 := by grind
      rw [e] at hlt; grind
  have hm := Rat.mul_le_mul_of_nonneg_left hfrac hE
  have e2 : E * (1 / (1 - R * R)) = E / (1 - R * R) := by grind
  grind


/-! ## Main declarations -/

theorem reflection_bounds_sign {p q : Rat} (hp : 0 < p) (hq : 0 < q) :
    -1 < reflect p q ∧ reflect p q < 1 ∧ absR (reflect p q) < 1 ∧ (0 < reflect p q ↔ p < q) ∧ (reflect p q < 0 ↔ q < p) ∧ (reflect p q = 0 ↔ p = q) ∧ reflect q p = - reflect p q :=
  ⟨neg_one_lt_reflect hp hq, reflect_lt_one hp hq, absR_reflect_lt_one hp hq, reflect_pos_iff hp hq, reflect_neg_iff hp hq, reflect_eq_zero_iff hp hq, reflect_swap _ _⟩

theorem energy_partition_transmission {p q : Rat} (hp : 0 < p) (hq : 0 < q) :
    reflect p q * reflect p q + transmit p q = 1 ∧ 0 < transmit p q ∧ transmit p q ≤ 1 ∧ (transmit p q = 1 ↔ p = q) ∧ (1 + reflect p q) / (1 - reflect p q) = q / p :=
  ⟨reflect_sq_add_transmit hp hq, transmit_pos hp hq, transmit_le_one hp hq, transmit_eq_one_iff hp hq, reflect_ratio_inverts hp hq⟩

theorem echo_train_closed_form (A E R : Rat) (n : Nat) :
    echoAmp A R 0 = A ∧ echoAmp A R (n + 1) = R * echoAmp A R n ∧ echoEnergy E R (n + 1) = (R * R) * echoEnergy E R n ∧ absR (echoAmp A R n) = absR A * powR (absR R) n :=
  ⟨echoAmp_zero A R, echoAmp_succ A R n, echoEnergy_succ E R n, absR_echoAmp A R n⟩

theorem delay_arrival_identification {t L c : Rat} (hL : 0 < L) (hc : 0 < c) (n : Nat) :
    0 < delay L c ∧ delay L c * c / 2 = L ∧ 2 * L / delay L c = c ∧ arrival t L c (n + 1) - arrival t L c n = delay L c ∧ arrival t L c n < arrival t L c (n + 1) :=
  ⟨delay_pos hL hc, delay_identifies_width (by grind), delay_identifies_speed (by grind) (by grind), arrival_succ_sub _ _ _ n, arrival_strict_mono hL hc n⟩

theorem cavity_retention_bound {p q u v : Rat} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (h1 : reflect p q ≠ 0) (h2 : reflect u v ≠ 0) :
    absR (retention (reflect p q) (reflect u v)) < 1 ∧ retention (reflect p q) (reflect u v) = reflect p q * reflect u v :=
  ⟨retention_abs_lt_one (absR_reflect_lt_one hp hq) (absR_reflect_lt_one hu hv) h1 h2, rfl⟩

theorem cumulative_energy_bound {E R : Rat} (hE : 0 ≤ E) (hR : absR R < 1) (n : Nat) :
    0 ≤ cumEnergy E R n ∧ cumEnergy E R n ≤ cumEnergy E R (n + 1) ∧ cumEnergy E R n ≤ E / (1 - R * R) :=
  ⟨cumEnergy_nonneg hE n, cumEnergy_mono hE n, cumEnergy_bound hE hR n⟩

theorem identification_channels {A E R L c : Rat} (hA : A ≠ 0) (hE : E ≠ 0) (hc : c ≠ 0) (n : Nat) (hR : R ≠ 0 ∨ n = 0) :
    echoAmp A R (n + 1) / echoAmp A R n = R ∧ echoEnergy E R (n + 1) / echoEnergy E R n = R * R ∧ delay L c * c / 2 = L :=
  ⟨echo_ratio hA n hR, echoEnergy_ratio hE n hR, delay_identifies_width hc⟩
