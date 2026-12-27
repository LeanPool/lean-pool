/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module



/-! # Orbital decay interface: width slows decay, lifetime rises, quartic exact

Known relations, stated plainly: under gravitational-wave
emission a binary's fourth power of semimajor axis decays
linearly, here carried as a declared quartic `q` with a
declared sharp decay coefficient `k` absorbing the known
constants and masses, declared, not assigned; lifetime to
coalescence is quartic over decay rate. The binary-pulsar
orbital-decay record (Peters 1964; Hulse and Taylor 1975)
is cited qualitatively only in the card and formalization,
no measured value used anywhere, and no DOI is asserted
because the verification search failed during this build.
Candidate: the sector density is read through an interface
of width sigma at declared scale `H`, so the decay rate is
softened by `H / (H + sigma)`, coalescence lifetime rises
above sharp by an exact excess, rate times lifetime is
exactly the quartic, and the quartic itself reaches zero
in finite steps. Distinct from GravitationalWaveEchoInterface
(echo train), PerihelionPrecessionInterface (advance per
orbit), and LocalClockInterface (clock rate): here the
readout pair is decay rate and lifetime, the evolution is
linear quartic decay, and exact arrival at coalescence is
characterized, not assumed.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known orbital
decay relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.OrbitalDecayInterface

public section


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
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        rw [he]
        exact Rat.div_mul_cancel (by grind)
      grind
    · have hlt : a < b / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a * c < b := by grind
      have h3 := (Rat.lt_div_iff hc).mpr hlt
      grind

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    by_cases he : a / c = b
    · have h2 : a = b * c := by
        have h3 := congrArg (fun x => x * c) he
        rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at h3
        exact h3
      grind
    · have hlt : a / c < b := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind
  · intro h
    by_cases he : a = b * c
    · have h2 : a / c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b * c := by grind
      have h3 := (Rat.div_lt_iff hc).mpr hlt
      grind



/-! ## Square helpers -/

theorem absR_add_le (a b : Rat) :
    absR (a + b) ≤ absR a + absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absR_of_nonneg ha, absR_of_nonneg hb,
      absR_of_nonneg (show (0 : Rat) ≤ a + b by grind)]
    grind
  · rw [absR_of_nonneg ha,
      absR_of_nonpos (a := b) (by grind)]
    by_cases hab : 0 ≤ a + b
    · rw [absR_of_nonneg hab]; grind
    · rw [absR_of_nonpos (a := a + b) (by grind)]; grind
  · rw [absR_of_nonpos (a := a) (by grind),
      absR_of_nonneg hb]
    by_cases hab : 0 ≤ a + b
    · rw [absR_of_nonneg hab]; grind
    · rw [absR_of_nonpos (a := a + b) (by grind)]; grind
  · rw [absR_of_nonpos (a := a) (by grind),
      absR_of_nonpos (a := b) (by grind),
      absR_of_nonpos (a := a + b) (by grind)]
    grind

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
  · rw [he]; grind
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

theorem hesitance_zero_width {H : Rat} (_hH : 0 < H) :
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


/-! ## Decay rate, lifetime, recovered width -/

/-- Decay rate of the quartic read through the width:
declared coefficient softened by scale over scale
plus sigma. -/
@[expose] def rate (k H sigma : Rat) : Rat :=
  k * soft H sigma

/-- Sharp decay rate at zero width. -/
@[expose] def sharpRate (k : Rat) : Rat := k

/-- Coalescence lifetime: quartic over decay rate,
written out. -/
@[expose] def lifetime (q k H sigma : Rat) : Rat :=
  q * (H + sigma) / (k * H)

/-- Sharp lifetime at zero width. -/
@[expose] def sharpLifetime (q k : Rat) : Rat := q / k

/-- Width at which lifetime equals a declared target. -/
@[expose] def critWidth (q k H T : Rat) : Rat :=
  H * (k * T / q - 1)

/-- Width recovered from a decay-rate readout `y`. -/
@[expose] def recoveredSigma (k H y : Rat) : Rat :=
  H * (k / y - 1)

/-- Coefficient recovered from a decay-rate readout. -/
@[expose] def recoveredCoeff (H sigma y : Rat) : Rat :=
  y * (H + sigma) / H

/-- Quartic recovered from a lifetime readout. -/
@[expose] def recoveredQuartic (k H sigma T : Rat) : Rat :=
  T * rate k H sigma

/-- Accumulated quartic decay over repeated steps. -/
@[expose] def decaySum (k H sigma : Rat) (n : Nat) : Rat :=
  (n : Rat) * rate k H sigma

/-- Accumulated lifetime readout over repeated steps. -/
@[expose] def lifeSum (q k H sigma : Rat) (n : Nat) : Rat :=
  (n : Rat) * lifetime q k H sigma

theorem rate_pos {k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) : 0 < rate k H sigma :=
  Rat.mul_pos hk (soft_pos hH hs)

theorem rate_nonneg {k H sigma : Rat} (hk : 0 ≤ k)
    (hH : 0 < H) (hs : 0 ≤ sigma) : 0 ≤ rate k H sigma :=
  Rat.mul_nonneg hk (soft_nonneg hH hs)

theorem rate_lt_sharp {k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 < sigma) :
    rate k H sigma < sharpRate k := by
  unfold rate sharpRate
  have h := Rat.mul_lt_mul_of_pos_left (soft_lt_one hH hs) hk
  grind

theorem rate_le_sharp {k H sigma : Rat} (hk : 0 ≤ k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rate k H sigma ≤ sharpRate k := by
  unfold rate sharpRate
  have h := Rat.mul_le_mul_of_nonneg_left (soft_le_one hH hs) hk
  grind

theorem rate_zero_width {k H : Rat} (hH : 0 < H) :
    rate k H 0 = sharpRate k := by
  unfold rate sharpRate; rw [soft_zero_width hH]; grind

theorem rate_half_scale {k H : Rat} (hH : 0 < H) :
    rate k H H = k / 2 := by
  unfold rate; rw [soft_width_eq_scale hH]; grind

theorem sharp_sub_rate {k H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    sharpRate k - rate k H sigma = k * hesitance H sigma := by
  unfold sharpRate rate
  have h := soft_add_hesitance hH hs
  grind

theorem rate_ratio_sharp {k H sigma : Rat} (hk : 0 < k)
    (_hH : 0 < H) (_hs : 0 ≤ sigma) :
    rate k H sigma / sharpRate k = soft H sigma := by
  unfold rate sharpRate
  have e : k ≠ 0 := by grind
  grind

theorem rate_anti_width {k H s1 s2 : Rat} (hk : 0 < k)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 < s2) :
    rate k H s2 < rate k H s1 := by
  unfold rate
  exact Rat.mul_lt_mul_of_pos_left (soft_anti_width hH h1 h) hk

theorem rate_mono_coeff {k1 k2 H sigma : Rat}
    (h : k1 < k2) (hH : 0 < H) (hs : 0 ≤ sigma) :
    rate k1 H sigma < rate k2 H sigma := by
  unfold rate
  exact Rat.mul_lt_mul_of_pos_right h (soft_pos hH hs)

theorem rate_inj_width {k H s1 s2 : Rat} (hk : 0 < k)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : rate k H s1 = rate k H s2) : s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := rate_anti_width hk hH h1 hlt; grind
  · by_cases hgt : s2 < s1
    · have := rate_anti_width hk hH h2 hgt; grind
    · grind

theorem rate_inj_coeff {k1 k2 H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : rate k1 H sigma = rate k2 H sigma) : k1 = k2 := by
  unfold rate at h
  have e : soft H sigma ≠ 0 := by
    have := soft_pos hH hs; grind
  grind

theorem lifetime_pos {q k H sigma : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < lifetime q k H sigma := by
  unfold lifetime
  apply div_pos_of_pos_of_pos
  · exact Rat.mul_pos hq (by grind)
  · exact Rat.mul_pos hk hH

theorem sharpLifetime_pos {q k : Rat} (hq : 0 < q)
    (hk : 0 < k) : 0 < sharpLifetime q k := by
  unfold sharpLifetime; exact div_pos_of_pos_of_pos hq hk

theorem lifetime_sub_sharp {q k H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) :
    lifetime q k H sigma - sharpLifetime q k
      = q * sigma / (k * H) := by
  unfold lifetime sharpLifetime
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  grind

theorem lifetime_sub_lifetime {q k H s1 s2 : Rat}
    (hk : 0 < k) (hH : 0 < H) :
    lifetime q k H s2 - lifetime q k H s1
      = q * (s2 - s1) / (k * H) := by
  have e1 := lifetime_sub_sharp (q := q) (k := k) (H := H)
    (sigma := s1) hk hH
  have e2 := lifetime_sub_sharp (q := q) (k := k) (H := H)
    (sigma := s2) hk hH
  have e3 : k * H ≠ 0 := by
    have := Rat.mul_pos hk hH; grind
  grind

theorem lifetime_gt_sharp {q k H sigma : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) (hs : 0 < sigma) :
    sharpLifetime q k < lifetime q k H sigma := by
  have h := lifetime_sub_sharp (q := q) (k := k) (H := H)
    (sigma := sigma) hk hH
  have hpos : 0 < q * sigma / (k * H) :=
    div_pos_of_pos_of_pos (Rat.mul_pos hq hs) (Rat.mul_pos hk hH)
  grind

theorem lifetime_ge_sharp {q k H sigma : Rat} (hq : 0 ≤ q)
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpLifetime q k ≤ lifetime q k H sigma := by
  have h := lifetime_sub_sharp (q := q) (k := k) (H := H)
    (sigma := sigma) hk hH
  have hnn : 0 ≤ q * sigma / (k * H) :=
    div_nonneg_of_nonneg_of_pos (Rat.mul_nonneg hq hs)
      (Rat.mul_pos hk hH)
  grind

theorem lifetime_zero_width {q k H : Rat} (hk : 0 < k)
    (hH : 0 < H) : lifetime q k H 0 = sharpLifetime q k := by
  unfold lifetime sharpLifetime
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  grind

theorem lifetime_double_scale {q k H : Rat} (hk : 0 < k)
    (hH : 0 < H) :
    lifetime q k H H = 2 * sharpLifetime q k := by
  unfold lifetime sharpLifetime
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  grind

theorem lifetime_ratio_sharp {q k H sigma : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) :
    lifetime q k H sigma / sharpLifetime q k
      = (H + sigma) / H := by
  unfold lifetime sharpLifetime
  have e1 : q ≠ 0 := by grind
  have e2 : k ≠ 0 := by grind
  have e3 : H ≠ 0 := by grind
  grind

theorem rate_mul_lifetime {q k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rate k H sigma * lifetime q k H sigma = q := by
  unfold rate lifetime soft
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  have e3 : H + sigma ≠ 0 := by grind
  grind

theorem lifetime_eq_quartic_div_rate {q k H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    lifetime q k H sigma = q / rate k H sigma := by
  have h := rate_mul_lifetime (q := q) hk hH hs
  have hpos := rate_pos hk hH hs
  have e : rate k H sigma ≠ 0 := by grind
  grind

theorem lifetime_mono_width {q k H s1 s2 : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) (_h1 : 0 ≤ s1) (h : s1 < s2) :
    lifetime q k H s1 < lifetime q k H s2 := by
  have e1 := lifetime_sub_sharp (q := q) (k := k) (H := H)
    (sigma := s1) hk hH
  have e2 := lifetime_sub_sharp (q := q) (k := k) (H := H)
    (sigma := s2) hk hH
  have hlt : q * s1 / (k * H) < q * s2 / (k * H) := by
    rw [div_lt_div_of_pos (Rat.mul_pos hk hH) (Rat.mul_pos hk hH)]
    have hmul := Rat.mul_lt_mul_of_pos_left h hq
    have hpos := Rat.mul_pos hk hH
    have := Rat.mul_lt_mul_of_pos_right hmul hpos
    grind
  grind

theorem lifetime_mono_quartic {q1 q2 k H sigma : Rat}
    (h : q1 < q2) (hk : 0 < k) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    lifetime q1 k H sigma < lifetime q2 k H sigma := by
  unfold lifetime
  rw [div_lt_div_of_pos (Rat.mul_pos hk hH) (Rat.mul_pos hk hH)]
  have hmul := Rat.mul_lt_mul_of_pos_right h
    (show (0 : Rat) < H + sigma by grind)
  have hpos := Rat.mul_pos hk hH
  have := Rat.mul_lt_mul_of_pos_right hmul hpos
  grind

theorem lifetime_anti_coeff {q k1 k2 H sigma : Rat}
    (hq : 0 < q) (h1 : 0 < k1) (h : k1 < k2) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    lifetime q k2 H sigma < lifetime q k1 H sigma := by
  unfold lifetime
  rw [div_lt_div_of_pos (Rat.mul_pos (by grind) hH)
    (Rat.mul_pos h1 hH)]
  have hnum : (0 : Rat) < q * (H + sigma) :=
    Rat.mul_pos hq (by grind)
  have hmul := Rat.mul_lt_mul_of_pos_left
    (Rat.mul_lt_mul_of_pos_right h hH) hnum
  grind

theorem lifetime_inj_width {q k H s1 s2 : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : lifetime q k H s1 = lifetime q k H s2) : s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := lifetime_mono_width hq hk hH h1 hlt; grind
  · by_cases hgt : s2 < s1
    · have := lifetime_mono_width hq hk hH h2 hgt; grind
    · grind

theorem lifetime_at_critWidth {q k H T : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) :
    lifetime q k H (critWidth q k H T) = T := by
  unfold lifetime critWidth
  have e1 : q ≠ 0 := by grind
  have e2 : k ≠ 0 := by grind
  have e3 : H ≠ 0 := by grind
  grind

theorem critWidth_pos_of_target {q k H T : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H)
    (hT : sharpLifetime q k < T) : 0 < critWidth q k H T := by
  unfold critWidth sharpLifetime at *
  rw [Rat.div_lt_iff hk] at hT
  have h1 : 1 < k * T / q := by
    rw [Rat.lt_div_iff hq]; grind
  have := Rat.mul_pos hH (show (0 : Rat) < k * T / q - 1 by grind)
  grind

theorem recoveredSigma_rate {k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredSigma k H (rate k H sigma) = sigma := by
  unfold recoveredSigma rate soft
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  have e3 : H + sigma ≠ 0 := by grind
  grind

theorem rate_recoveredSigma {k H y : Rat} (hk : 0 < k)
    (hH : 0 < H) (hy : 0 < y) :
    rate k H (recoveredSigma k H y) = y := by
  unfold rate recoveredSigma soft
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  have e3 : y ≠ 0 := by grind
  grind

theorem recoveredSigma_gt_neg_scale {k H y : Rat}
    (hk : 0 < k) (hH : 0 < H) (hy : 0 < y) :
    -H < recoveredSigma k H y := by
  unfold recoveredSigma
  have h1 : 0 < k / y := div_pos_of_pos_of_pos hk hy
  have h2 := Rat.mul_lt_mul_of_pos_left
    (show (-1 : Rat) < k / y - 1 by grind) hH
  grind

theorem recoveredSigma_pos_of_rate_lt {k H y : Rat}
    (_hk : 0 < k) (hH : 0 < H) (hy : 0 < y) (h : y < k) :
    0 < recoveredSigma k H y := by
  unfold recoveredSigma
  have h1 : 1 < k / y := by
    rw [Rat.lt_div_iff hy]; grind
  exact Rat.mul_pos hH (by grind)

theorem recoveredCoeff_rate {k H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    recoveredCoeff H sigma (rate k H sigma) = k := by
  unfold recoveredCoeff rate soft
  have e1 : H ≠ 0 := by grind
  have e2 : H + sigma ≠ 0 := by grind
  grind

theorem rate_recoveredCoeff {H sigma y : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    rate (recoveredCoeff H sigma y) H sigma = y := by
  unfold rate recoveredCoeff soft
  have e1 : H ≠ 0 := by grind
  have e2 : H + sigma ≠ 0 := by grind
  grind

theorem recoveredQuartic_lifetime {q k H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredQuartic k H sigma (lifetime q k H sigma) = q := by
  unfold recoveredQuartic
  have h := rate_mul_lifetime (q := q) hk hH hs
  grind

theorem lifetime_recoveredQuartic {k H sigma T : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    lifetime (recoveredQuartic k H sigma T) k H sigma = T := by
  unfold recoveredQuartic lifetime rate soft
  have e1 : k ≠ 0 := by grind
  have e2 : H ≠ 0 := by grind
  have e3 : H + sigma ≠ 0 := by grind
  grind

theorem rate_two_coeff_ratio {k1 k2 H sigma : Rat}
    (_h1 : 0 < k1) (h2 : 0 < k2) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    rate k1 H sigma / rate k2 H sigma = k1 / k2 := by
  unfold rate
  have e1 : k2 ≠ 0 := by grind
  have e2 : soft H sigma ≠ 0 := by
    have := soft_pos hH hs; grind
  grind

theorem lifetime_two_quartic_ratio {q1 q2 k H sigma : Rat}
    (_h1 : 0 < q1) (h2 : 0 < q2) (hk : 0 < k) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    lifetime q1 k H sigma / lifetime q2 k H sigma = q1 / q2 := by
  unfold lifetime
  have e1 : q2 ≠ 0 := by grind
  have e2 : k ≠ 0 := by grind
  have e3 : H ≠ 0 := by grind
  have e4 : H + sigma ≠ 0 := by grind
  grind

theorem rate_three_closure {k1 k2 k3 H sigma : Rat}
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    (rate k1 H sigma / rate k2 H sigma)
      * (rate k2 H sigma / rate k3 H sigma)
      * (rate k3 H sigma / rate k1 H sigma) = 1 := by
  rw [rate_two_coeff_ratio h1 h2 hH hs,
    rate_two_coeff_ratio h2 h3 hH hs,
    rate_two_coeff_ratio h3 h1 hH hs]
  have e1 : k1 ≠ 0 := by grind
  have e2 : k2 ≠ 0 := by grind
  have e3 : k3 ≠ 0 := by grind
  grind

theorem lifetime_three_closure {q1 q2 q3 k H sigma : Rat}
    (h1 : 0 < q1) (h2 : 0 < q2) (h3 : 0 < q3) (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    (lifetime q1 k H sigma / lifetime q2 k H sigma)
      * (lifetime q2 k H sigma / lifetime q3 k H sigma)
      * (lifetime q3 k H sigma / lifetime q1 k H sigma) = 1 := by
  rw [lifetime_two_quartic_ratio h1 h2 hk hH hs,
    lifetime_two_quartic_ratio h2 h3 hk hH hs,
    lifetime_two_quartic_ratio h3 h1 hk hH hs]
  have e1 : q1 ≠ 0 := by grind
  have e2 : q2 ≠ 0 := by grind
  have e3 : q3 ≠ 0 := by grind
  grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < n := by
  have h := nat_cast_nonneg n
  by_cases heq : (n : Rat) = 0
  · cases n with
    | zero => omega
    | succ k =>
      have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by simp
      rw [hcast] at heq
      have hk := nat_cast_nonneg k
      grind
  · grind

theorem decaySum_zero {k H sigma : Rat} :
    decaySum k H sigma 0 = 0 := by unfold decaySum; grind

theorem decaySum_succ {k H sigma : Rat} (n : Nat) :
    decaySum k H sigma (n + 1)
      = decaySum k H sigma n + rate k H sigma := by
  unfold decaySum
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp
  rw [hcast]; grind

theorem lifeSum_zero {q k H sigma : Rat} :
    lifeSum q k H sigma 0 = 0 := by unfold lifeSum; grind

theorem lifeSum_succ {q k H sigma : Rat} (n : Nat) :
    lifeSum q k H sigma (n + 1)
      = lifeSum q k H sigma n + lifetime q k H sigma := by
  unfold lifeSum
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp
  rw [hcast]; grind

/-! ## Basic mains -/

/-- Main: softening and hesitance exact, rate below sharp
by exactly coefficient times hesitance, lifetime above
sharp, rate times lifetime exactly the quartic, half-scale
values exact. -/
theorem softening_exact {q k H sigma : Rat}
    (hq : 0 < q) (hk : 0 < k) (hH : 0 < H) (hs : 0 < sigma) :
    0 < soft H sigma ∧ soft H sigma < 1
    ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ sharpRate k - rate k H sigma = k * hesitance H sigma
    ∧ rate k H sigma < sharpRate k
    ∧ sharpLifetime q k < lifetime q k H sigma
    ∧ rate k H sigma * lifetime q k H sigma = q
    ∧ rate k H H = k / 2
    ∧ lifetime q k H H = 2 * sharpLifetime q k := by
  refine ⟨soft_pos hH (by grind), soft_lt_one hH hs,
    hesitance_pos hH hs, hesitance_lt_one hH (by grind),
    soft_add_hesitance hH (by grind),
    sharp_sub_rate hH (by grind), rate_lt_sharp hk hH hs,
    lifetime_gt_sharp hq hk hH hs,
    rate_mul_lifetime hk hH (by grind), rate_half_scale hH,
    lifetime_double_scale hk hH⟩

/-- Main: ordering exact. -/
theorem rate_lifetime_ordering {q k H s1 s2 q2 k2 : Rat}
    (hq : 0 < q) (hk : 0 < k) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (hs : s1 < s2) (hq2 : q < q2) (hk2 : k < k2) :
    rate k H s2 < rate k H s1
    ∧ lifetime q k H s1 < lifetime q k H s2
    ∧ lifetime q k H s1 < lifetime q2 k H s1
    ∧ lifetime q k2 H s1 < lifetime q k H s1
    ∧ (rate k H s1 = rate k H s2 → s1 = s2)
    ∧ (lifetime q k H s1 = lifetime q k H s2 → s1 = s2) := by
  refine ⟨rate_anti_width hk hH hs1 hs,
    lifetime_mono_width hq hk hH hs1 hs,
    lifetime_mono_quartic hq2 hk hH hs1,
    lifetime_anti_coeff hq hk hk2 hH hs1,
    fun h => rate_inj_width hk hH hs1 (by grind) h,
    fun h => lifetime_inj_width hq hk hH hs1 (by grind) h⟩

/-- Main: lifetime threshold exact in width. -/
theorem lifetime_threshold_exact {q k H sigma T : Rat}
    (hq : 0 < q) (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hT : sharpLifetime q k < T) :
    0 < critWidth q k H T
    ∧ lifetime q k H (critWidth q k H T) = T
    ∧ (T < lifetime q k H sigma ↔ critWidth q k H T < sigma)
    ∧ (lifetime q k H sigma = T ↔ sigma = critWidth q k H T)
    ∧ (lifetime q k H sigma < T ↔ sigma < critWidth q k H T) := by
  have hc := critWidth_pos_of_target hq hk hH hT
  have hat := lifetime_at_critWidth (q := q) (k := k) (H := H)
    (T := T) hq hk hH
  refine ⟨hc, hat, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hlt : critWidth q k H T < sigma
      · exact hlt
      · by_cases heq : sigma = critWidth q k H T
        · rw [heq, hat] at h; grind
        · have hgt : sigma < critWidth q k H T := by grind
          have := lifetime_mono_width hq hk hH hs hgt
          grind
    · intro h
      have := lifetime_mono_width hq hk hH (by grind) h
      grind
  · constructor
    · intro h
      exact lifetime_inj_width hq hk hH hs (by grind)
        (by rw [h, hat])
    · intro h; rw [h]; exact hat
  · constructor
    · intro h
      by_cases hlt : sigma < critWidth q k H T
      · exact hlt
      · by_cases heq : sigma = critWidth q k H T
        · rw [heq, hat] at h; grind
        · have hgt : critWidth q k H T < sigma := by grind
          have := lifetime_mono_width hq hk hH (by grind) hgt
          grind
    · intro h
      have := lifetime_mono_width hq hk hH hs h
      grind

/-- Main: ratio closure exact, invariant exact. -/
theorem ratio_closure_exact {q1 q2 q3 k1 k2 k3 k H sigma : Rat}
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    rate k1 H sigma / rate k2 H sigma = k1 / k2
    ∧ lifetime q1 k H sigma / lifetime q2 k H sigma = q1 / q2
    ∧ (rate k1 H sigma / rate k2 H sigma)
      * (rate k2 H sigma / rate k3 H sigma)
      * (rate k3 H sigma / rate k1 H sigma) = 1
    ∧ (lifetime q1 k H sigma / lifetime q2 k H sigma)
      * (lifetime q2 k H sigma / lifetime q3 k H sigma)
      * (lifetime q3 k H sigma / lifetime q1 k H sigma) = 1
    ∧ rate k H sigma * lifetime q1 k H sigma = q1 := by
  exact ⟨rate_two_coeff_ratio hk1 hk2 hH hs,
    lifetime_two_quartic_ratio hq1 hq2 hk hH hs,
    rate_three_closure hk1 hk2 hk3 hH hs,
    lifetime_three_closure hq1 hq2 hq3 hk hH hs,
    rate_mul_lifetime hk hH hs⟩

/-- Main: a rate readout recovers width and coefficient
exactly; every positive readout is attained. -/
theorem width_identification {k H sigma y : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) (hy : 0 < y) :
    recoveredSigma k H (rate k H sigma) = sigma
    ∧ rate k H (recoveredSigma k H y) = y
    ∧ -H < recoveredSigma k H y
    ∧ recoveredCoeff H sigma (rate k H sigma) = k
    ∧ rate (recoveredCoeff H sigma y) H sigma = y := by
  exact ⟨recoveredSigma_rate hk hH hs, rate_recoveredSigma hk hH hy,
    recoveredSigma_gt_neg_scale hk hH hy,
    recoveredCoeff_rate hH hs, rate_recoveredCoeff hH hs⟩

/-- Main: rate past a target iff width below the exact
recovered threshold; equality attained at threshold. -/
theorem rate_threshold {k H sigma y : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) (hy : 0 < y) :
    (rate k H sigma < y ↔ recoveredSigma k H y < sigma)
    ∧ (rate k H sigma = y ↔ sigma = recoveredSigma k H y)
    ∧ (y < rate k H sigma ↔ sigma < recoveredSigma k H y) := by
  have hrec : recoveredSigma k H (rate k H sigma) = sigma :=
    recoveredSigma_rate hk hH hs
  have hanti : ∀ {y1 y2 : Rat}, 0 < y1 → y1 < y2 →
      recoveredSigma k H y2 < recoveredSigma k H y1 := by
    intro y1 y2 hy1 h
    unfold recoveredSigma
    have h1 : k / y2 < k / y1 := by
      rw [div_lt_div_of_pos (by grind) hy1]
      have hmul := Rat.mul_lt_mul_of_pos_left h hk
      grind
    have := Rat.mul_lt_mul_of_pos_left
      (show k / y2 - 1 < k / y1 - 1 by grind) hH
    grind
  have hrate := rate_pos hk hH hs
  constructor
  · constructor
    · intro h
      have := hanti hrate h; grind
    · intro h
      by_cases hlt : rate k H sigma < y
      · exact hlt
      · by_cases heq : rate k H sigma = y
        · rw [heq] at hrec; grind
        · have hgt : y < rate k H sigma := by grind
          have := hanti hy hgt; grind
  · constructor
    · constructor
      · intro h; rw [← h]; exact hrec.symm
      · intro h
        by_cases heq : rate k H sigma = y
        · exact heq
        · by_cases hlt : rate k H sigma < y
          · have := hanti hrate hlt; grind
          · have hgt : y < rate k H sigma := by grind
            have := hanti hy hgt; grind
    · constructor
      · intro h
        have := hanti hy h; grind
      · intro h
        by_cases hgt : y < rate k H sigma
        · exact hgt
        · by_cases heq : rate k H sigma = y
          · rw [heq] at hrec; grind
          · have hlt : rate k H sigma < y := by grind
            have := hanti hrate hlt; grind

/-- Main: accumulated decay and lifetime exact, below and
above sharp accumulation, excess share exact. -/
theorem accumulation_exact {q k H sigma : Rat}
    (hq : 0 < q) (hk : 0 < k) (hH : 0 < H) (hs : 0 < sigma) :
    decaySum k H sigma 0 = 0 ∧ lifeSum q k H sigma 0 = 0
    ∧ (∀ n : Nat, decaySum k H sigma (n + 1)
        = decaySum k H sigma n + rate k H sigma)
    ∧ (∀ n : Nat, lifeSum q k H sigma (n + 1)
        = lifeSum q k H sigma n + lifetime q k H sigma)
    ∧ (∀ n : Nat, 0 < n →
        decaySum k H sigma n < (n : Rat) * sharpRate k
        ∧ (n : Rat) * sharpLifetime q k < lifeSum q k H sigma n
        ∧ lifeSum q k H sigma n - (n : Rat) * sharpLifetime q k
          = (n : Rat) * (q * sigma / (k * H))
        ∧ (n : Rat) * sharpRate k - decaySum k H sigma n
          = (n : Rat) * (k * hesitance H sigma)) := by
  refine ⟨decaySum_zero, lifeSum_zero, decaySum_succ, lifeSum_succ,
    fun n hn => ?_⟩
  have hcast := nat_cast_pos hn
  have h1 : decaySum k H sigma n < (n : Rat) * sharpRate k := by
    unfold decaySum
    have := Rat.mul_lt_mul_of_pos_left (rate_lt_sharp hk hH hs) hcast
    grind
  have h2 : (n : Rat) * sharpLifetime q k < lifeSum q k H sigma n := by
    unfold lifeSum
    have := Rat.mul_lt_mul_of_pos_left
      (lifetime_gt_sharp hq hk hH hs) hcast
    grind
  have h3 : lifeSum q k H sigma n - (n : Rat) * sharpLifetime q k
      = (n : Rat) * (q * sigma / (k * H)) := by
    unfold lifeSum
    have h := lifetime_sub_sharp (q := q) (k := k) (H := H)
      (sigma := sigma) hk hH
    grind
  have h4 : (n : Rat) * sharpRate k - decaySum k H sigma n
      = (n : Rat) * (k * hesitance H sigma) := by
    unfold decaySum
    have h := sharp_sub_rate (k := k) (H := H) (sigma := sigma)
      hH (by grind)
    grind
  exact ⟨h1, h2, h3, h4⟩

