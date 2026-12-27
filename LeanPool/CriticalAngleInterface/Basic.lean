/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Critical angle interface: width moves the feasibility threshold

Known relation, stated plainly: Snell's law at a
boundary between two media, carried here in sine
form. With declared index ratio `r` (incident index
over transmitted index) and declared incident sine
`s`, the sharp transmitted sine is `r * s`, and
transmission is feasible exactly when that does not
exceed one; past the critical sine there is no
transmitted ray and reflection is total. The
refraction record (Snell 1621; Descartes 1637,
La Dioptrique) is cited qualitatively only; no
measured value is used anywhere.
Candidate: the sector density is read through an
interface of width sigma at declared scale `H`, so
the effective index ratio is softened by
`H / (H + sigma)`, the transmitted sine falls below
sharp, the critical sine rises above sharp, and at
width past the exact elimination threshold every
incident sine transmits: total internal reflection
is removed by width alone. Distinct from
BounceInterface (reflection amplitude),
CasimirInterfaceGap (boundary force), and
LocalClockInterface (clock rate): here the readout
is a feasibility threshold, and whether a
transmitted ray exists at all is the discriminator.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Snell
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
sines are carried as declared rational inputs, no
trigonometry, root, or floating point.
-/

namespace LeanPool.CriticalAngleInterface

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

/-- Softening factor at declared scale and width. -/
@[expose] def soft (H sigma : Rat) : Rat := H / (H + sigma)

/-- Hesitance share held back by the width. -/
@[expose] def hes (H sigma : Rat) : Rat := sigma / (H + sigma)

/-- Effective index ratio through the interface. -/
@[expose] def effRatio (r H sigma : Rat) : Rat :=
  r * soft H sigma

/-- Sharp transmitted sine: index ratio times incident
sine, the known Snell relation. -/
@[expose] def sharpSine (r s : Rat) : Rat := r * s

/-- Candidate transmitted sine through the width. -/
@[expose] def transSine (r H sigma s : Rat) : Rat :=
  effRatio r H sigma * s

/-- Feasibility margin: one minus transmitted sine.
Nonnegative exactly when transmission is feasible. -/
@[expose] def margin (r H sigma s : Rat) : Rat :=
  1 - transSine r H sigma s

/-- Sharp feasibility margin. -/
@[expose] def sharpMargin (r s : Rat) : Rat := 1 - r * s

/-- Critical incident sine: transmission feasible at
and below it, total internal reflection above it. -/
@[expose] def critSine (r H sigma : Rat) : Rat :=
  (H + sigma) / (r * H)

/-- Sharp critical sine. -/
@[expose] def sharpCrit (r : Rat) : Rat := 1 / r

/-- Elimination width: at and past it every incident
sine transmits. -/
@[expose] def elimWidth (H r : Rat) : Rat := H * (r - 1)

/-- Width recovered from a transmitted-sine readout. -/
@[expose] def recoveredWidth (r H s t : Rat) : Rat :=
  H * (r * s / t - 1)

/-- Index ratio recovered from a readout. -/
@[expose] def recoveredRatio (H sigma s t : Rat) : Rat :=
  t * (H + sigma) / (H * s)

/-- Incident sine recovered from a readout. -/
@[expose] def recoveredSine (r H sigma t : Rat) : Rat :=
  t * (H + sigma) / (r * H)

/-- Incident-sine ramp: declared start plus one
declared increment per step. -/
@[expose] def ramp (s0 delta : Rat) : Nat → Rat
  | 0 => s0
  | n + 1 => ramp s0 delta n + delta

/-- Accumulated transmitted sine over ramp steps. -/
@[expose] def rampSum (r H sigma s0 delta : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => rampSum r H sigma s0 delta n
      + transSine r H sigma (ramp s0 delta n)

/-! ## Softening and transmitted sine -/

theorem soft_def (H sigma : Rat) :
    soft H sigma = H / (H + sigma) := rfl

theorem hes_def (H sigma : Rat) :
    hes H sigma = sigma / (H + sigma) := rfl

theorem transSine_def (r H sigma s : Rat) :
    transSine r H sigma s
      = effRatio r H sigma * s := rfl

theorem transSine_eq (r H sigma s : Rat) :
    transSine r H sigma s = r * H * s / (H + sigma) := by
  simp only [transSine, effRatio, soft]
  grind

theorem soft_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < soft H sigma := by
  rw [soft_def]
  exact div_pos_of_pos_of_pos hH (by grind)

theorem soft_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soft H sigma ≤ 1 := by
  rw [soft_def, div_le_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soft H sigma < 1 := by
  rw [soft_def, div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_add_hes {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soft H sigma + hes H sigma = 1 := by
  simp only [soft, hes]
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem hes_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < hes H sigma := by
  rw [hes_def]
  exact div_pos_of_pos_of_pos hs (by grind)

theorem hes_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : hes H sigma < 1 := by
  rw [hes_def, div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_half {H : Rat} (hH : 0 < H) :
    soft H H = 1 / 2 := by
  simp only [soft]
  have hne : H ≠ 0 := by grind
  grind

theorem soft_zero_width {H : Rat} (hH : 0 < H) :
    soft H 0 = 1 := by
  simp only [soft]
  have hne : H ≠ 0 := by grind
  grind

theorem effRatio_pos {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effRatio r H sigma :=
  Rat.mul_pos hr (soft_pos hH hs)

theorem effRatio_lt {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) :
    effRatio r H sigma < r := by
  have h := soft_lt_one hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h hr
  simp only [effRatio]
  grind

theorem effRatio_le {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effRatio r H sigma ≤ r := by
  have h := soft_le_one hH hs
  have h2 := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ r)
  simp only [effRatio]
  grind

theorem transSine_pos {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s) :
    0 < transSine r H sigma s :=
  Rat.mul_pos (effRatio_pos hr hH hs) hsin

theorem transSine_nonneg {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 ≤ s) :
    0 ≤ transSine r H sigma s :=
  Rat.mul_nonneg (by grind [effRatio_pos hr hH hs]) hsin

theorem transSine_lt_sharp {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (hsin : 0 < s) :
    transSine r H sigma s < sharpSine r s := by
  have h := effRatio_lt hr hH hs
  have h2 := Rat.mul_lt_mul_of_pos_right h hsin
  simp only [transSine, sharpSine]
  grind

theorem transSine_le_sharp {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 ≤ s) :
    transSine r H sigma s ≤ sharpSine r s := by
  have h := effRatio_le hr hH hs
  have h2 := Rat.mul_le_mul_of_nonneg_right h hsin
  simp only [transSine, sharpSine]
  grind

theorem transSine_zero_width {r H s : Rat} (hH : 0 < H) :
    transSine r H 0 s = sharpSine r s := by
  simp only [transSine, effRatio, sharpSine, soft_zero_width hH]
  grind

theorem transSine_zero_sine (r H sigma : Rat) :
    transSine r H sigma 0 = 0 := by
  simp only [transSine]
  grind

theorem margin_gt_sharp {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) (hsin : 0 < s) :
    sharpMargin r s < margin r H sigma s := by
  have h := transSine_lt_sharp hr hH hs hsin
  simp only [margin, sharpMargin, sharpSine] at *
  grind

theorem margin_exact {r H sigma s : Rat} (_hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    margin r H sigma s
      = sharpMargin r s + r * s * hes H sigma := by
  have hne : H + sigma ≠ 0 := by grind
  simp only [margin, sharpMargin, hes, transSine_eq]
  grind

theorem transSine_mono_sine {r H sigma s1 s2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : s1 < s2) :
    transSine r H sigma s1 < transSine r H sigma s2 := by
  have hpos := effRatio_pos hr hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h hpos
  simp only [transSine]
  grind

theorem transSine_mono_ratio {r1 r2 H sigma s : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s)
    (h : r1 < r2) :
    transSine r1 H sigma s < transSine r2 H sigma s := by
  have hsoft := soft_pos hH hs
  simp only [transSine, effRatio]
  have h2 : r1 * soft H sigma < r2 * soft H sigma :=
    Rat.mul_lt_mul_of_pos_right h hsoft
  have h3 := Rat.mul_lt_mul_of_pos_right h2 hsin
  grind

theorem transSine_anti_width {r H s1 s2 s : Rat}
    (hr : 0 < r) (hH : 0 < H) (h1 : 0 ≤ s1)
    (h : s1 < s2) (hsin : 0 < s) :
    transSine r H s2 s < transSine r H s1 s := by
  rw [transSine_eq, transSine_eq,
    div_lt_div_of_pos (by grind) (by grind)]
  have hnum : 0 < r * H * s := by
    apply Rat.mul_pos (Rat.mul_pos hr hH) hsin
  have h2 := Rat.mul_lt_mul_of_pos_left
    (show H + s1 < H + s2 by grind) hnum
  grind

theorem transSine_eq_width {r H s1 s2 s : Rat}
    (hr : 0 < r) (hH : 0 < H) (h1 : 0 ≤ s1)
    (h2 : 0 ≤ s2) (hsin : 0 < s)
    (h : transSine r H s1 s = transSine r H s2 s) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := transSine_anti_width hr hH h1 hlt hsin
    grind
  · by_cases hgt : s2 < s1
    · have := transSine_anti_width hr hH h2 hgt hsin
      grind
    · grind

theorem transSine_eq_sine {r H sigma s1 s2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : transSine r H sigma s1
      = transSine r H sigma s2) : s1 = s2 := by
  have hpos := effRatio_pos hr hH hs
  simp only [transSine] at h
  have hne : effRatio r H sigma ≠ 0 := by grind
  grind

theorem transSine_eq_ratio {r1 r2 H sigma s : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s)
    (h : transSine r1 H sigma s
      = transSine r2 H sigma s) : r1 = r2 := by
  by_cases hlt : r1 < r2
  · have := transSine_mono_ratio hH hs hsin hlt
    grind
  · by_cases hgt : r2 < r1
    · have := transSine_mono_ratio hH hs hsin hgt
      grind
    · grind

/-! ## Feasibility threshold -/

theorem critSine_pos {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < critSine r H sigma := by
  simp only [critSine]
  exact div_pos_of_pos_of_pos (by grind)
    (Rat.mul_pos hr hH)

theorem transSine_at_crit {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma (critSine r H sigma) = 1 := by
  rw [transSine_eq]
  simp only [critSine]
  have h1 : H + sigma ≠ 0 := by grind
  have hpos : 0 < r * H := Rat.mul_pos hr hH
  have h2 : r * H ≠ 0 := by grind
  grind

theorem feasible_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma s ≤ 1 ↔ s ≤ critSine r H sigma := by
  rw [transSine_eq, div_le_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  simp only [critSine]
  rw [le_div_iff_of_pos (Rat.mul_pos hr hH)]
  constructor <;> intro h <;> grind

theorem feasible_lt_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma s < 1 ↔ s < critSine r H sigma := by
  rw [transSine_eq, div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  simp only [critSine]
  rw [Rat.lt_div_iff (Rat.mul_pos hr hH)]
  constructor <;> intro h <;> grind

theorem feasible_eq_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma s = 1 ↔ s = critSine r H sigma := by
  constructor
  · intro h
    by_cases hlt : s < critSine r H sigma
    · have := (feasible_lt_iff hr hH hs).mpr hlt
      grind
    · by_cases hgt : critSine r H sigma < s
      · have hle : transSine r H sigma s ≤ 1 := by grind
        have := (feasible_iff hr hH hs).mp hle
        grind
      · grind
  · intro h
    rw [h]
    exact transSine_at_crit hr hH hs

theorem margin_nonneg_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ margin r H sigma s ↔ s ≤ critSine r H sigma := by
  have h := feasible_iff hr hH hs (s := s)
  simp only [margin]
  constructor <;> intro hh <;> grind

theorem critSine_gt_sharp {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) :
    sharpCrit r < critSine r H sigma := by
  simp only [sharpCrit, critSine]
  rw [div_lt_div_of_pos hr (Rat.mul_pos hr hH)]
  have h2 : 0 < r * sigma := Rat.mul_pos hr hs
  grind

theorem critSine_ge_sharp {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpCrit r ≤ critSine r H sigma := by
  by_cases h : sigma = 0
  · rw [h]
    simp only [sharpCrit, critSine]
    have h1 : r ≠ 0 := by grind
    have h2 : H ≠ 0 := by grind
    grind
  · have := critSine_gt_sharp hr hH (by grind : (0:Rat) < sigma)
    grind

theorem critSine_mono_width {r H s1 s2 : Rat} (hr : 0 < r)
    (hH : 0 < H) (h : s1 < s2) :
    critSine r H s1 < critSine r H s2 := by
  simp only [critSine]
  rw [div_lt_div_of_pos (Rat.mul_pos hr hH)
    (Rat.mul_pos hr hH)]
  have hpos : 0 < r * H := Rat.mul_pos hr hH
  have h2 := Rat.mul_lt_mul_of_pos_right
    (show H + s1 < H + s2 by grind) hpos
  grind

theorem critSine_anti_ratio {r1 r2 H sigma : Rat}
    (h1 : 0 < r1) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : r1 < r2) :
    critSine r2 H sigma < critSine r1 H sigma := by
  simp only [critSine]
  rw [div_lt_div_of_pos (Rat.mul_pos (by grind : (0:Rat) < r2) hH)
    (Rat.mul_pos h1 hH)]
  have hnum : 0 < H + sigma := by grind
  have h2 : r1 * H < r2 * H :=
    Rat.mul_lt_mul_of_pos_right h hH
  have h3 := Rat.mul_lt_mul_of_pos_left h2 hnum
  grind

theorem critSine_eq_width {r H s1 s2 : Rat} (hr : 0 < r)
    (hH : 0 < H) (h : critSine r H s1 = critSine r H s2) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := critSine_mono_width hr hH hlt
    grind
  · by_cases hgt : s2 < s1
    · have := critSine_mono_width hr hH hgt
      grind
    · grind

theorem critSine_ratio_sharp {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) :
    critSine r H sigma / sharpCrit r = (H + sigma) / H := by
  simp only [critSine, sharpCrit]
  have h1 : r ≠ 0 := by grind
  have h2 : H ≠ 0 := by grind
  grind

/-! ## Elimination threshold -/

theorem elim_iff {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (_hs : 0 ≤ sigma) :
    1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma := by
  simp only [critSine, elimWidth]
  rw [le_div_iff_of_pos (Rat.mul_pos hr hH)]
  constructor <;> intro h <;> grind

theorem elim_lt_iff {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    critSine r H sigma < 1 ↔ sigma < elimWidth H r := by
  have h := elim_iff hr hH hs
  constructor <;> intro hh <;> grind

theorem all_transmit_of_elim {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (helim : elimWidth H r ≤ sigma) (hsin : s ≤ 1) :
    transSine r H sigma s ≤ 1 := by
  have hcrit : (1:Rat) ≤ critSine r H sigma :=
    (elim_iff hr hH hs).mpr helim
  exact (feasible_iff hr hH hs).mpr (by grind)

theorem exists_reflect_of_below_elim {r H sigma : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hbelow : sigma < elimWidth H r) :
    1 < transSine r H sigma 1 := by
  have hcrit : critSine r H sigma < 1 :=
    (elim_lt_iff hr hH hs).mpr hbelow
  by_cases hle : transSine r H sigma 1 ≤ 1
  · have h2 := (feasible_iff hr hH hs).mp hle
    grind
  · grind

theorem elimWidth_pos {H r : Rat} (hH : 0 < H)
    (hr : 1 < r) : 0 < elimWidth H r := by
  simp only [elimWidth]
  exact Rat.mul_pos hH (by grind)

theorem elimWidth_nonpos {H r : Rat} (hH : 0 < H)
    (hr : r ≤ 1) : elimWidth H r ≤ 0 := by
  simp only [elimWidth]
  exact mul_nonpos_of_nonneg_of_nonpos (by grind) (by grind)

/-! ## Ratios and closure -/

theorem transSine_ratio {r H sigma s1 s2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < s1) :
    transSine r H sigma s2 / transSine r H sigma s1
      = s2 / s1 := by
  rw [transSine_eq, transSine_eq]
  have h1' : r * H * s1 ≠ 0 := by
    have hpos := Rat.mul_pos (Rat.mul_pos hr hH) h1
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem transSine_closure {r H sigma s1 s2 s3 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) :
    (transSine r H sigma s2 / transSine r H sigma s1)
      * (transSine r H sigma s3 / transSine r H sigma s2)
      * (transSine r H sigma s1 / transSine r H sigma s3)
      = 1 := by
  rw [transSine_ratio hr hH hs h1,
    transSine_ratio hr hH hs h2,
    transSine_ratio hr hH hs h3]
  have e1 : s1 ≠ 0 := by grind
  have e2 : s2 ≠ 0 := by grind
  have e3 : s3 ≠ 0 := by grind
  grind

theorem margin_diff_exact (r H sigma s1 s2 : Rat) :
    margin r H sigma s2 - margin r H sigma s1
      = -(effRatio r H sigma * (s2 - s1)) := by
  simp only [margin, transSine]
  grind

theorem transSine_diff_exact (r H sigma s1 s2 : Rat) :
    transSine r H sigma s2 - transSine r H sigma s1
      = effRatio r H sigma * (s2 - s1) := by
  simp only [transSine]
  grind

/-! ## Identification -/

theorem recoveredWidth_at {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s) :
    recoveredWidth r H s (transSine r H sigma s) = sigma := by
  rw [transSine_eq]
  simp only [recoveredWidth]
  have h1 : r * H * s ≠ 0 := by
    have hpos := Rat.mul_pos (Rat.mul_pos hr hH) hsin
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem recoveredRatio_at {r H sigma s : Rat} (_hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s) :
    recoveredRatio H sigma s (transSine r H sigma s) = r := by
  rw [transSine_eq]
  simp only [recoveredRatio]
  have h1 : H * s ≠ 0 := by
    have hpos := Rat.mul_pos hH hsin
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem recoveredSine_at {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredSine r H sigma (transSine r H sigma s) = s := by
  rw [transSine_eq]
  simp only [recoveredSine]
  have h1 : r * H ≠ 0 := by
    have hpos := Rat.mul_pos hr hH
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem width_unique_of_readout {r H s1 s2 s : Rat}
    (hr : 0 < r) (hH : 0 < H) (h1 : 0 ≤ s1)
    (h2 : 0 ≤ s2) (hsin : 0 < s)
    (h : transSine r H s1 s = transSine r H s2 s) :
    s1 = s2 :=
  transSine_eq_width hr hH h1 h2 hsin h

/-! ## Readout threshold in width -/

theorem transSine_lt_iff_width {r H sigma s Y : Rat}
    (_hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (_hsin : 0 < s) (hY : 0 < Y) :
    transSine r H sigma s < Y
      ↔ H * (r * s / Y - 1) < sigma := by
  rw [transSine_eq,
    div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  constructor
  · intro h
    have h2 : r * H * s / Y < H + sigma := by
      rw [div_lt_iff_of_pos hY]
      grind
    have h3 : H * (r * s / Y) = r * H * s / Y := by
      have hY' : Y ≠ 0 := by grind
      grind
    grind
  · intro h
    have h3 : H * (r * s / Y) = r * H * s / Y := by
      have hY' : Y ≠ 0 := by grind
      grind
    have h2 : r * H * s / Y < H + sigma := by grind
    rw [div_lt_iff_of_pos hY] at h2
    grind

theorem transSine_eq_iff_width {r H sigma s Y : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hY : 0 < Y) :
    transSine r H sigma s = Y
      ↔ sigma = H * (r * s / Y - 1) := by
  constructor
  · intro h
    have h2 := recoveredWidth_at hr hH hs hsin
    rw [h] at h2
    simp only [recoveredWidth] at h2
    grind
  · intro h
    have h2 : transSine r H sigma s
        = transSine r H (H * (r * s / Y - 1)) s := by
      rw [h]
    rw [h2, transSine_eq]
    have hY' : Y ≠ 0 := by grind
    have hH' : H ≠ 0 := by grind
    have h3 : H + H * (r * s / Y - 1) = H * (r * s) / Y := by
      grind
    rw [h3]
    have h4 : H * (r * s) ≠ 0 := by
      have hpos := Rat.mul_pos hH (Rat.mul_pos hr hsin)
      grind
    grind

/-! ## Main declarations -/

theorem softening_exact {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) (hsin : 0 < s) :
    0 < soft H sigma ∧ soft H sigma < 1
      ∧ 0 < hes H sigma ∧ hes H sigma < 1
      ∧ soft H sigma + hes H sigma = 1
      ∧ soft H H = 1 / 2
      ∧ effRatio r H sigma < r
      ∧ transSine r H sigma s < sharpSine r s
      ∧ sharpMargin r s < margin r H sigma s
      ∧ margin r H sigma s
          = sharpMargin r s + r * s * hes H sigma := by
  refine ⟨soft_pos hH (by grind), soft_lt_one hH hs,
    hes_pos hH hs, hes_lt_one hH (by grind),
    soft_add_hes hH (by grind), soft_half hH,
    effRatio_lt hr hH hs,
    transSine_lt_sharp hr hH hs hsin,
    margin_gt_sharp hr hH hs hsin,
    margin_exact hr hH (by grind)⟩

theorem feasibility_threshold {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma (critSine r H sigma) = 1
      ∧ (transSine r H sigma s ≤ 1
          ↔ s ≤ critSine r H sigma)
      ∧ (transSine r H sigma s < 1
          ↔ s < critSine r H sigma)
      ∧ (transSine r H sigma s = 1
          ↔ s = critSine r H sigma)
      ∧ (0 ≤ margin r H sigma s
          ↔ s ≤ critSine r H sigma)
      ∧ 0 < critSine r H sigma := by
  refine ⟨transSine_at_crit hr hH hs,
    feasible_iff hr hH hs, feasible_lt_iff hr hH hs,
    feasible_eq_iff hr hH hs, margin_nonneg_iff hr hH hs,
    critSine_pos hr hH hs⟩

theorem critical_sine_ordering {r H sigma s1 s2 r2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (h12 : s1 < s2) (hr2 : r < r2) :
    sharpCrit r < critSine r H sigma
      ∧ critSine r H s1 < critSine r H s2
      ∧ critSine r2 H sigma < critSine r H sigma
      ∧ (critSine r H s1 = critSine r H s2 → s1 = s2)
      ∧ critSine r H sigma / sharpCrit r
          = (H + sigma) / H := by
  refine ⟨critSine_gt_sharp hr hH hs,
    critSine_mono_width hr hH h12,
    critSine_anti_ratio hr hH (by grind) hr2,
    critSine_eq_width hr hH,
    critSine_ratio_sharp hr hH⟩

theorem elimination_threshold {r H sigma s : Rat}
    (hr : 1 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : s ≤ 1) :
    (1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma)
      ∧ (critSine r H sigma < 1 ↔ sigma < elimWidth H r)
      ∧ 0 < elimWidth H r
      ∧ (elimWidth H r ≤ sigma
          → transSine r H sigma s ≤ 1)
      ∧ (sigma < elimWidth H r
          → 1 < transSine r H sigma 1) := by
  refine ⟨elim_iff (by grind) hH hs,
    elim_lt_iff (by grind) hH hs, elimWidth_pos hH hr,
    fun h => all_transmit_of_elim (by grind) hH hs h hsin,
    fun h => exists_reflect_of_below_elim (by grind) hH hs h⟩

theorem ratio_closure_exact {r H sigma s1 s2 s3 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) :
    transSine r H sigma s2 / transSine r H sigma s1
        = s2 / s1
      ∧ (transSine r H sigma s2 / transSine r H sigma s1)
          * (transSine r H sigma s3
              / transSine r H sigma s2)
          * (transSine r H sigma s1
              / transSine r H sigma s3) = 1
      ∧ transSine r H sigma s2 - transSine r H sigma s1
          = effRatio r H sigma * (s2 - s1)
      ∧ margin r H sigma s2 - margin r H sigma s1
          = -(effRatio r H sigma * (s2 - s1)) := by
  refine ⟨transSine_ratio hr hH hs h1,
    transSine_closure hr hH hs h1 h2 h3,
    transSine_diff_exact r H sigma s1 s2,
    margin_diff_exact r H sigma s1 s2⟩

theorem width_identification {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) :
    recoveredWidth r H s (transSine r H sigma s) = sigma
      ∧ recoveredRatio H sigma s
          (transSine r H sigma s) = r
      ∧ recoveredSine r H sigma
          (transSine r H sigma s) = s
      ∧ (∀ x y : Rat, 0 ≤ x → 0 ≤ y
          → transSine r H x s = transSine r H y s
          → x = y) := by
  refine ⟨recoveredWidth_at hr hH hs hsin,
    recoveredRatio_at hr hH hs hsin,
    recoveredSine_at hr hH hs,
    fun x y hx hy h =>
      width_unique_of_readout hr hH hx hy hsin h⟩

theorem readout_threshold {r H sigma s Y : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hY : 0 < Y) :
    (transSine r H sigma s < Y
        ↔ H * (r * s / Y - 1) < sigma)
      ∧ (transSine r H sigma s = Y
          ↔ sigma = H * (r * s / Y - 1))
      ∧ (transSine r H sigma s ≤ 1
          ↔ s ≤ critSine r H sigma) := by
  refine ⟨transSine_lt_iff_width hr hH hs hsin hY,
    transSine_eq_iff_width hr hH hs hsin hY,
    feasible_iff hr hH hs⟩
