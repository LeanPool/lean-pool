/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Logistic fixed-point interface: width stabilizes, then extinguishes

Known relation, stated plainly: the logistic map
`f(x) = r * x * (1 - x)` has fixed points `0` and
`x* = 1 - 1 / r`, multiplier `2 - r` at `x*`, a
stable window `1 < r < 3`, an extinction side
`r < 1`, a period-doubling side `r > 3`, and an
invariant unit interval when `r <= 4`, with maximum
`r / 4` at `x = 1 / 2`. The logistic record is
cited qualitatively only; no measured value is used
anywhere, and no DOI is asserted for it in this
package. Candidate: an interface of width sigma
against scale H softens the sharp parameter R to
the effective parameter `R * H / (H + sigma)`.

Discriminator: for R above three, width first
stabilizes and then extinguishes. The effective
parameter crosses three at the critical width
`H * (R - 3) / 3` and crosses one at the wider
critical width `H * (R - 1)`: below the first the
multiplier is below minus one, between them the
fixed point sits in the stable window, and past
the second the system is on the extinction side
with the nonzero fixed point below zero. For R in
the stable range width only extinguishes, and for
R at or below one no width is ever stable; both
cases are characterized honestly.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known logistic
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; no root and no floating point.
-/

namespace LeanPool.LogisticFixedPointInterface

public section
/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff hc (a := b) (b := a)
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff hc (a := b) (b := c) (c := a)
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
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by simp
    rw [h]; grind

theorem nat_cast_succ (k : Nat) :
    (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by simp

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
    have h3 : (((Rat.ceil x).toNat : Rat)) = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]; grind

theorem sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  by_cases ha : 0 ≤ a
  · have e : a ^ 2 = a * a := by grind
    rw [e]; exact Rat.mul_nonneg ha ha
  · have e : a ^ 2 = (-a) * (-a) := by grind
    rw [e]; exact Rat.mul_nonneg (by grind) (by grind)

theorem sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a ^ 2 := by
  have h := sq_nonneg a
  by_cases he : a ^ 2 = 0
  · have e : a ^ 2 = a * a := by grind
    rw [e] at he
    grind [Rat.mul_eq_zero.mp he]
  · grind

theorem mul_le_mul_of_nonneg {a b c d : Rat} (ha : 0 ≤ a)
    (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

theorem mul_lt_mul_of_pos {a b c d : Rat} (ha : 0 < a)
    (hab : a < b) (hc : 0 < c) (hcd : c ≤ d) :
    a * c < b * d := by
  have h1 : a * c < b * c :=
    Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-! ## Absolute value on rationals -/

/-- Absolute value of a rational, as max of `a` and `-a`. -/
@[expose] def absRat (a : Rat) : Rat := max a (-a)

theorem absRat_nonneg (a : Rat) : 0 ≤ absRat a := by
  unfold absRat; grind

theorem le_absRat (a : Rat) : a ≤ absRat a := by
  unfold absRat; grind

theorem neg_le_absRat (a : Rat) : -a ≤ absRat a := by
  unfold absRat; grind

theorem absRat_le_iff {a b : Rat} :
    absRat a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold absRat
  constructor <;> intro h <;> grind

theorem absRat_lt_iff {a b : Rat} :
    absRat a < b ↔ -b < a ∧ a < b := by
  unfold absRat
  constructor <;> intro h <;> grind

theorem absRat_of_nonneg {a : Rat} (ha : 0 ≤ a) :
    absRat a = a := by
  unfold absRat; grind

theorem absRat_of_nonpos {a : Rat} (ha : a ≤ 0) :
    absRat a = -a := by
  unfold absRat; grind

theorem absRat_pos_of_ne {a : Rat} (ha : a ≠ 0) :
    0 < absRat a := by
  have h := absRat_nonneg a
  by_cases he : absRat a = 0
  · have h1 := le_absRat a
    have h2 := neg_le_absRat a
    grind
  · grind

theorem absRat_mul (a b : Rat) :
    absRat (a * b) = absRat a * absRat b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absRat_of_nonneg (Rat.mul_nonneg ha hb),
      absRat_of_nonneg ha, absRat_of_nonneg hb]
  · have h : a * b ≤ 0 := by
      have hh := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absRat_of_nonpos h, absRat_of_nonneg ha,
      absRat_of_nonpos (by grind : b ≤ 0)]
    grind
  · have h : a * b ≤ 0 := by
      have hh := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind) hb
      grind
    rw [absRat_of_nonpos h, absRat_of_nonpos (by grind : a ≤ 0),
      absRat_of_nonneg hb]
    grind
  · have h : (0 : Rat) ≤ a * b := by
      have hh := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absRat_of_nonneg h, absRat_of_nonpos (by grind : a ≤ 0),
      absRat_of_nonpos (by grind : b ≤ 0)]
    grind

theorem absRat_add_le (a b : Rat) :
    absRat (a + b) ≤ absRat a + absRat b := by
  rw [absRat_le_iff]
  have h1 := le_absRat a
  have h2 := le_absRat b
  have h3 := neg_le_absRat a
  have h4 := neg_le_absRat b
  constructor <;> grind

theorem absRat_sub_le (a b : Rat) :
    absRat (a - b) ≤ absRat a + absRat b := by
  have e : a - b = a + (-b) := by grind
  rw [e]
  have h := absRat_add_le a (-b)
  have h2 : absRat (-b) = absRat b := by
    unfold absRat; grind
  grind

/-! ## Powers -/

theorem pow_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) :
    0 ≤ q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : q ^ (k + 1) = q ^ k * q := by grind
    rw [e]; exact Rat.mul_nonneg ih hq

theorem pow_pos {q : Rat} (hq : 0 < q) (n : Nat) :
    0 < q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : q ^ (k + 1) = q ^ k * q := by grind
    rw [e]; exact Rat.mul_pos ih hq

theorem pow_le_one {q : Rat} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n : Nat) : q ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : q ^ (k + 1) = q ^ k * q := by grind
    rw [e]
    have h1 : q ^ k * q ≤ 1 * q :=
      Rat.mul_le_mul_of_nonneg_right ih hq
    grind

theorem pow_succ (q : Rat) (k : Nat) :
    q ^ (k + 1) = q ^ k * q := by grind

theorem bernoulli {d : Rat} (hd : 0 ≤ d) (n : Nat) :
    1 + n * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hcast := nat_cast_succ k
    have hpow := pow_succ (1 + d) k
    have hnn : (0 : Rat) ≤ 1 + k * d := by
      have h := Rat.mul_nonneg (nat_cast_nonneg k) hd
      grind
    have hmul : (1 + k * d) * (1 + d)
        ≤ (1 + d) ^ k * (1 + d) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    have hsq : (0 : Rat) ≤ k * d ^ 2 :=
      Rat.mul_nonneg (nat_cast_nonneg k) (sq_nonneg d)
    rw [hcast, hpow]
    grind

theorem pow_mul_le_one {q : Rat} (hq : 0 ≤ q) (_hq1 : q ≤ 1)
    (n : Nat) : (1 + n * (1 - q)) * q ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hcast := nat_cast_succ k
    have hpow := pow_succ q k
    have hqpow := pow_nonneg hq k
    have hfactor : (1 + ((k : Rat) + 1) * (1 - q)) * q
        ≤ 1 + k * (1 - q) := by
      have h1 : (0 : Rat) ≤ k * (1 - q) ^ 2 :=
        Rat.mul_nonneg (nat_cast_nonneg k) (sq_nonneg (1 - q))
      have h2 := sq_nonneg (1 - q)
      grind
    have h3 : (1 + ((k : Rat) + 1) * (1 - q)) * (q ^ k * q)
        = q ^ k * ((1 + ((k : Rat) + 1) * (1 - q)) * q) := by
      grind
    rw [hcast, hpow, h3]
    have h4 : q ^ k * ((1 + ((k : Rat) + 1) * (1 - q)) * q)
        ≤ q ^ k * (1 + k * (1 - q)) :=
      Rat.mul_le_mul_of_nonneg_left hfactor hqpow
    grind

theorem pow_lt_eps {q eps : Rat} (hq : 0 ≤ q) (hq1 : q < 1)
    (he : 0 < eps) : ∃ n : Nat, q ^ n < eps := by
  by_cases hq0 : q = 0
  · exact ⟨1, by rw [hq0]; grind⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (eps * (1 - q)))
    refine ⟨n, ?_⟩
    by_cases h : q ^ n < eps
    · exact h
    · exfalso
      have hprod : (0 : Rat) < eps * (1 - q) :=
        Rat.mul_pos he (by grind)
      have hn2 : (1 : Rat) < n * (eps * (1 - q)) :=
        (Rat.div_lt_iff hprod).mp hn
      have hclaim := pow_mul_le_one hq (by grind) n
      have hpos : (0 : Rat) ≤ 1 + n * (1 - q) := by
        have hh := Rat.mul_nonneg (nat_cast_nonneg n)
          (show (0 : Rat) ≤ 1 - q by grind)
        grind
      have hmul : (1 + n * (1 - q)) * eps
          ≤ (1 + n * (1 - q)) * q ^ n :=
        Rat.mul_le_mul_of_nonneg_left (by grind) hpos
      grind

theorem pow_gt_bound {g bound : Rat} (hg : 1 < g) :
    ∃ n : Nat, bound < g ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (bound / (g - 1))
  refine ⟨n, ?_⟩
  have hbern := bernoulli (show (0 : Rat) ≤ g - 1 by grind) n
  have he : (1 : Rat) + (g - 1) = g := by grind
  rw [he] at hbern
  have hn2 : bound < n * (g - 1) :=
    (Rat.div_lt_iff (show (0 : Rat) < g - 1 by grind)).mp hn
  grind

/-! ## Candidate definitions -/

/-- Effective parameter: sharp parameter `R` softened
by width `sigma` against scale `H`. -/
@[expose] def effR (R H sigma : Rat) : Rat :=
  R * H / (H + sigma)
/-- The logistic map at parameter `r`. -/
@[expose] def logistic (r x : Rat) : Rat := r * x * (1 - x)
/-- Nonzero fixed point of the logistic map. -/
@[expose] def fixedPt (r : Rat) : Rat := 1 - 1 / r
/-- Nonzero fixed point readout of the candidate. -/
@[expose] def xStar (R H sigma : Rat) : Rat :=
  fixedPt (effR R H sigma)
/-- Multiplier at the nonzero fixed point. -/
@[expose] def multOf (R H sigma : Rat) : Rat :=
  2 - effR R H sigma
/-- Sharp nonzero fixed point at zero width. -/
@[expose] def sharpFixed (R : Rat) : Rat := 1 - 1 / R
/-- Sharp multiplier at zero width. -/
@[expose] def sharpMult (R : Rat) : Rat := 2 - R
/-- First critical width: effective parameter three,
multiplier minus one, period-doubling boundary. -/
@[expose] def sigma3 (R H : Rat) : Rat := H * (R - 3) / 3
/-- Second critical width: effective parameter one,
nonzero fixed point at zero, extinction boundary. -/
@[expose] def sigma1 (R H : Rat) : Rat := H * (R - 1)
/-- Width recovered from an effective-parameter readout. -/
@[expose] def recSigmaR (R H t : Rat) : Rat :=
  H * (R / t - 1)
/-- Width recovered from a fixed-point readout. -/
@[expose] def recSigmaX (R H x : Rat) : Rat :=
  H * (R * (1 - x) - 1)
/-- Width recovered from a multiplier readout. -/
@[expose] def recSigmaMult (R H m : Rat) : Rat :=
  H * (R / (2 - m) - 1)
/-- Parameter recovered from a fixed-point readout. -/
@[expose] def rOfX (x : Rat) : Rat := 1 / (1 - x)
/-- Parameter recovered from a multiplier readout. -/
@[expose] def rOfMult (m : Rat) : Rat := 2 - m

/-! ## Effective parameter -/

theorem effR_pos {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) : 0 < effR R H sigma := by
  unfold effR
  exact div_pos_of_pos (Rat.mul_pos hR hH) (by grind)

theorem effR_zero {R H : Rat} (hH : 0 < H) :
    effR R H 0 = R := by
  unfold effR
  have e : H ≠ 0 := by grind
  grind

theorem effR_le {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) : effR R H sigma ≤ R := by
  unfold effR
  rw [div_le_iff_of_pos (by grind : (0 : Rat) < H + sigma)]
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ R by grind) hs
  grind

theorem effR_lt {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 < sigma) : effR R H sigma < R := by
  unfold effR
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < H + sigma)]
  have h := Rat.mul_pos hR hs
  grind

theorem effR_strictAnti {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    effR R H b < effR R H a := by
  unfold effR
  rw [div_lt_div_of_pos (by grind : (0 : Rat) < H + b)
    (by grind : (0 : Rat) < H + a)]
  have h1 := Rat.mul_pos hR hH
  have h2 : R * H * (H + a) < R * H * (H + b) := by
    have h3 := Rat.mul_pos h1 (show (0 : Rat) < b - a by grind)
    grind
  grind

theorem effR_anti {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    effR R H b ≤ effR R H a := by
  by_cases he : a = b
  · subst he; grind
  · have hlt := effR_strictAnti hR hH ha (show a < b by grind)
    grind

theorem effR_inj {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : effR R H a = effR R H b) : a = b := by
  by_cases he : a = b
  · exact he
  · by_cases hlt : a < b
    · have h2 := effR_strictAnti hR hH ha hlt
      grind
    · have h2 := effR_strictAnti hR hH hb (show b < a by grind)
      grind

theorem effR_lt_iff {R H sigma c : Rat} (_hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hc : 0 < c) :
    effR R H sigma < c ↔ H * (R - c) / c < sigma := by
  unfold effR
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < H + sigma),
    Rat.div_lt_iff hc]
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ c by grind) hs
  constructor <;> intro hh <;> grind

theorem effR_gt_iff {R H sigma c : Rat} (_hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hc : 0 < c) :
    c < effR R H sigma ↔ sigma < H * (R - c) / c := by
  unfold effR
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < H + sigma),
    Rat.lt_div_iff hc]
  constructor <;> intro hh <;> grind

theorem effR_eq_iff {R H sigma c : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hc : 0 < c) :
    effR R H sigma = c ↔ sigma = H * (R - c) / c := by
  have hlt := effR_lt_iff hR hH hs hc
  have hgt := effR_gt_iff hR hH hs hc
  constructor <;> intro hh <;> grind

theorem effR_le_iff {R H sigma c : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hc : 0 < c) :
    effR R H sigma ≤ c ↔ H * (R - c) / c ≤ sigma := by
  have hlt := effR_lt_iff hR hH hs hc
  have hgt := effR_gt_iff hR hH hs hc
  constructor <;> intro hh <;> grind

theorem effR_ge_iff {R H sigma c : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hc : 0 < c) :
    c ≤ effR R H sigma ↔ sigma ≤ H * (R - c) / c := by
  have hlt := effR_lt_iff hR hH hs hc
  have hgt := effR_gt_iff hR hH hs hc
  constructor <;> intro hh <;> grind

/-! ## Critical widths and regimes -/

theorem sigma3_eq {R H : Rat} :
    sigma3 R H = H * (R - 3) / 3 := rfl

theorem sigma1_eq {R H : Rat} :
    sigma1 R H = H * (R - 1) / 1 := by
  unfold sigma1; grind

theorem overstable_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    3 < effR R H sigma ↔ sigma < sigma3 R H := by
  have h := effR_gt_iff hR hH hs (show (0 : Rat) < 3 by grind)
  unfold sigma3
  exact h

theorem effR_lt_three_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma < 3 ↔ sigma3 R H < sigma := by
  have h := effR_lt_iff hR hH hs (show (0 : Rat) < 3 by grind)
  unfold sigma3
  exact h

theorem effR_eq_three_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma = 3 ↔ sigma = sigma3 R H := by
  have h := effR_eq_iff hR hH hs (show (0 : Rat) < 3 by grind)
  unfold sigma3
  exact h

theorem extinction_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma < 1 ↔ sigma1 R H < sigma := by
  have h := effR_lt_iff hR hH hs (show (0 : Rat) < 1 by grind)
  unfold sigma1
  constructor <;> intro hh
  · have := h.mp hh; grind
  · apply h.mpr; grind

theorem effR_gt_one_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 < effR R H sigma ↔ sigma < sigma1 R H := by
  have h := effR_gt_iff hR hH hs (show (0 : Rat) < 1 by grind)
  unfold sigma1
  constructor <;> intro hh
  · have := h.mp hh; grind
  · apply h.mpr; grind

theorem effR_eq_one_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma = 1 ↔ sigma = sigma1 R H := by
  have h := effR_eq_iff hR hH hs (show (0 : Rat) < 1 by grind)
  unfold sigma1
  constructor <;> intro hh
  · have := h.mp hh; grind
  · apply h.mpr; grind

theorem stable_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    (1 < effR R H sigma ∧ effR R H sigma < 3)
      ↔ sigma3 R H < sigma ∧ sigma < sigma1 R H := by
  rw [effR_gt_one_iff hR hH hs, effR_lt_three_iff hR hH hs]
  constructor <;> intro hh <;> grind

theorem sigma3_pos {R H : Rat} (hH : 0 < H) (hR : 3 < R) :
    0 < sigma3 R H := by
  unfold sigma3
  exact div_pos_of_pos (Rat.mul_pos hH (by grind)) (by grind)

theorem sigma1_pos {R H : Rat} (hH : 0 < H) (hR : 1 < R) :
    0 < sigma1 R H := by
  unfold sigma1
  exact Rat.mul_pos hH (by grind)

theorem sigma3_nonpos {R H : Rat} (hH : 0 < H) (hR : R ≤ 3) :
    sigma3 R H ≤ 0 := by
  unfold sigma3
  rw [div_le_iff_of_pos (show (0 : Rat) < 3 by grind)]
  have h : H * (R - 3) ≤ 0 := by
    have hh := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
      (show (0 : Rat) ≤ 3 - R by grind)
    grind
  grind

theorem sigma1_nonpos {R H : Rat} (hH : 0 < H) (hR : R ≤ 1) :
    sigma1 R H ≤ 0 := by
  unfold sigma1
  have hh := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
    (show (0 : Rat) ≤ 1 - R by grind)
  grind

theorem sigma3_lt_sigma1 {R H : Rat} (hH : 0 < H)
    (hR : 3 < R) : sigma3 R H < sigma1 R H := by
  unfold sigma3 sigma1
  rw [Rat.div_lt_iff (show (0 : Rat) < 3 by grind)]
  have h := Rat.mul_pos hH (show (0 : Rat) < R - 3 by grind)
  grind

theorem effR_sigma3 {R H : Rat} (hR : 0 < R) (hH : 0 < H)
    (h3 : 3 < R) : effR R H (sigma3 R H) = 3 := by
  have hs : (0 : Rat) ≤ sigma3 R H := by
    have := sigma3_pos hH h3; grind
  exact (effR_eq_three_iff hR hH hs).mpr rfl

theorem effR_sigma1 {R H : Rat} (hR : 0 < R) (hH : 0 < H)
    (h1 : 1 < R) : effR R H (sigma1 R H) = 1 := by
  have hs : (0 : Rat) ≤ sigma1 R H := by
    have := sigma1_pos hH h1; grind
  exact (effR_eq_one_iff hR hH hs).mpr rfl

/-! ## Fixed point readout -/

theorem xStar_eq {R H sigma : Rat} :
    xStar R H sigma = 1 - 1 / effR R H sigma := rfl

theorem xStar_affine {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    xStar R H sigma = sharpFixed R - sigma / (R * H) := by
  unfold xStar fixedPt effR sharpFixed
  have e1 : H + sigma ≠ 0 := by grind
  have hp := Rat.mul_pos hR hH
  have e2 : R * H ≠ 0 := by grind
  have e3 : R ≠ 0 := by grind
  grind

theorem xStar_zero {R H : Rat} (hH : 0 < H) :
    xStar R H 0 = sharpFixed R := by
  unfold xStar fixedPt sharpFixed
  rw [effR_zero hH]

theorem xStar_le_sharp {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    xStar R H sigma ≤ sharpFixed R := by
  rw [xStar_affine hR hH hs]
  have h : (0 : Rat) ≤ sigma / (R * H) := by
    rw [le_div_iff_of_pos (Rat.mul_pos hR hH)]
    grind
  grind

theorem xStar_lt_sharp {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 < sigma) :
    xStar R H sigma < sharpFixed R := by
  rw [xStar_affine hR hH (by grind)]
  have h : (0 : Rat) < sigma / (R * H) :=
    div_pos_of_pos hs (Rat.mul_pos hR hH)
  grind

theorem xStar_lt_one {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    xStar R H sigma < 1 := by
  rw [xStar_eq]
  have hpos := effR_pos hR hH hs
  have h : (0 : Rat) < 1 / effR R H sigma :=
    div_pos_of_pos (by grind) hpos
  grind

theorem xStar_strictAnti {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    xStar R H b < xStar R H a := by
  rw [xStar_affine hR hH (by grind), xStar_affine hR hH ha]
  have hdiv : a / (R * H) < b / (R * H) := by
    rw [div_lt_div_of_pos (Rat.mul_pos hR hH)
      (Rat.mul_pos hR hH)]
    have hp := Rat.mul_pos hR hH
    have hh := Rat.mul_pos hp (show (0 : Rat) < b - a by grind)
    grind
  grind

theorem xStar_anti {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    xStar R H b ≤ xStar R H a := by
  by_cases he : a = b
  · subst he; grind
  · have hlt := xStar_strictAnti hR hH ha (show a < b by grind)
    grind

theorem xStar_inj {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : xStar R H a = xStar R H b) : a = b := by
  by_cases he : a = b
  · exact he
  · by_cases hlt : a < b
    · have h2 := xStar_strictAnti hR hH ha hlt; grind
    · have h2 := xStar_strictAnti hR hH hb (show b < a by grind); grind

theorem xStar_pos_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < xStar R H sigma ↔ sigma < sigma1 R H := by
  rw [xStar_eq]
  have hpos := effR_pos hR hH hs
  have h1 : (0 : Rat) < 1 - 1 / effR R H sigma
      ↔ 1 < effR R H sigma := by
    constructor <;> intro hh
    · by_cases hc : effR R H sigma ≤ 1
      · have hdiv : (1 : Rat) ≤ 1 / effR R H sigma := by
          rw [le_div_iff_of_pos hpos]; grind
        grind
      · grind
    · have hdiv : 1 / effR R H sigma < 1 := by
        rw [Rat.div_lt_iff hpos]; grind
      grind
  rw [h1]
  exact effR_gt_one_iff hR hH hs

theorem xStar_eq_zero_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    xStar R H sigma = 0 ↔ sigma = sigma1 R H := by
  have hpos := xStar_pos_iff hR hH hs
  have hneg : xStar R H sigma < 0 ↔ sigma1 R H < sigma := by
    rw [xStar_eq]
    have hpos2 := effR_pos hR hH hs
    have h1 : 1 - 1 / effR R H sigma < 0
        ↔ effR R H sigma < 1 := by
      constructor <;> intro hh
      · by_cases hc : 1 ≤ effR R H sigma
        · have hdiv : 1 / effR R H sigma ≤ 1 := by
            rw [div_le_iff_of_pos hpos2]; grind
          grind
        · grind
      · have hdiv : (1 : Rat) < 1 / effR R H sigma := by
          rw [Rat.lt_div_iff hpos2]; grind
        grind
    rw [h1]
    exact extinction_iff hR hH hs
  constructor <;> intro hh <;> grind

theorem xStar_neg_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    xStar R H sigma < 0 ↔ sigma1 R H < sigma := by
  have hpos := xStar_pos_iff hR hH hs
  have hzero := xStar_eq_zero_iff hR hH hs
  constructor <;> intro hh <;> grind

theorem xStar_sigma3 {R H : Rat} (hR : 0 < R) (hH : 0 < H)
    (h3 : 3 < R) : xStar R H (sigma3 R H) = 2 / 3 := by
  rw [xStar_eq, effR_sigma3 hR hH h3]; grind

theorem xStar_sigma1 {R H : Rat} (hR : 0 < R) (hH : 0 < H)
    (h1 : 1 < R) : xStar R H (sigma1 R H) = 0 := by
  rw [xStar_eq, effR_sigma1 hR hH h1]; grind

theorem sharpFixed_lt_one {R : Rat} (hR : 0 < R) :
    sharpFixed R < 1 := by
  unfold sharpFixed
  have h : (0 : Rat) < 1 / R := div_pos_of_pos (by grind) hR
  grind

theorem sharpFixed_pos_iff {R : Rat} (hR : 0 < R) :
    0 < sharpFixed R ↔ 1 < R := by
  unfold sharpFixed
  constructor <;> intro hh
  · by_cases hc : R ≤ 1
    · have hdiv : (1 : Rat) ≤ 1 / R := by
        rw [le_div_iff_of_pos hR]; grind
      grind
    · grind
  · have hdiv : 1 / R < 1 := by
      rw [Rat.div_lt_iff hR]; grind
    grind

/-! ## Multiplier readout -/

theorem multOf_eq {R H sigma : Rat} :
    multOf R H sigma = 2 - effR R H sigma := rfl

theorem multOf_zero {R H : Rat} (hH : 0 < H) :
    multOf R H 0 = sharpMult R := by
  unfold multOf sharpMult
  rw [effR_zero hH]

theorem multOf_ge_sharp {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpMult R ≤ multOf R H sigma := by
  unfold multOf sharpMult
  have h := effR_le hR hH hs
  grind

theorem multOf_gt_sharp {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 < sigma) :
    sharpMult R < multOf R H sigma := by
  unfold multOf sharpMult
  have h := effR_lt hR hH hs
  grind

theorem multOf_lt_two {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    multOf R H sigma < 2 := by
  unfold multOf
  have h := effR_pos hR hH hs
  grind

theorem multOf_strictMono {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    multOf R H a < multOf R H b := by
  unfold multOf
  have h2 := effR_strictAnti hR hH ha h
  grind

theorem multOf_mono {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    multOf R H a ≤ multOf R H b := by
  unfold multOf
  have h2 := effR_anti hR hH ha h
  grind

theorem multOf_inj {R H a b : Rat} (hR : 0 < R)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : multOf R H a = multOf R H b) : a = b := by
  unfold multOf at h
  have he : effR R H a = effR R H b := by grind
  exact effR_inj hR hH ha hb he

theorem multOf_lt_neg_one_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    multOf R H sigma < -1 ↔ sigma < sigma3 R H := by
  unfold multOf
  have h := overstable_iff hR hH hs
  constructor <;> intro hh <;> grind

theorem multOf_eq_neg_one_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    multOf R H sigma = -1 ↔ sigma = sigma3 R H := by
  unfold multOf
  have h := effR_eq_three_iff hR hH hs
  constructor <;> intro hh <;> grind

theorem multOf_gt_one_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 < multOf R H sigma ↔ sigma1 R H < sigma := by
  unfold multOf
  have h := extinction_iff hR hH hs
  constructor <;> intro hh <;> grind

theorem absMult_lt_one_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    absRat (multOf R H sigma) < 1
      ↔ sigma3 R H < sigma ∧ sigma < sigma1 R H := by
  rw [absRat_lt_iff]
  have h1 := effR_lt_three_iff hR hH hs
  have h2 := effR_gt_one_iff hR hH hs
  unfold multOf
  constructor <;> intro hh <;> grind

theorem multOf_sigma3 {R H : Rat} (hR : 0 < R) (hH : 0 < H)
    (h3 : 3 < R) : multOf R H (sigma3 R H) = -1 := by
  unfold multOf
  rw [effR_sigma3 hR hH h3]; grind

theorem multOf_sigma1 {R H : Rat} (hR : 0 < R) (hH : 0 < H)
    (h1 : 1 < R) : multOf R H (sigma1 R H) = 1 := by
  unfold multOf
  rw [effR_sigma1 hR hH h1]; grind

/-! ## Logistic map facts -/

theorem logistic_zero (r : Rat) : logistic r 0 = 0 := by
  unfold logistic; grind

theorem logistic_fixedPt {r : Rat} (hr : r ≠ 0) :
    logistic r (fixedPt r) = fixedPt r := by
  unfold logistic fixedPt
  grind

theorem logistic_xStar {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    logistic (effR R H sigma) (xStar R H sigma)
      = xStar R H sigma := by
  unfold xStar
  have hpos := effR_pos hR hH hs
  exact logistic_fixedPt (by grind)

theorem error_recurrence {r x : Rat} (hr : r ≠ 0) :
    logistic r x - fixedPt r
      = (2 - r) * (x - fixedPt r) - r * (x - fixedPt r) ^ 2 := by
  unfold logistic fixedPt
  grind

theorem error_factor {r x : Rat} (hr : r ≠ 0) :
    logistic r x - fixedPt r
      = (x - fixedPt r) * ((2 - r) - r * (x - fixedPt r)) := by
  rw [error_recurrence hr]; grind

theorem logistic_le_quarter {r x : Rat} (hr : 0 ≤ r) :
    logistic r x ≤ r / 4 := by
  unfold logistic
  have hsq := sq_nonneg (x - 1 / 2)
  have h := Rat.mul_nonneg hr hsq
  have e : (x - 1 / 2) ^ 2 = x ^ 2 - x + 1 / 4 := by grind
  rw [e] at h
  grind

theorem logistic_half (r : Rat) :
    logistic r (1 / 2) = r / 4 := by
  unfold logistic; grind

theorem logistic_nonneg_on_unit {r x : Rat} (hr : 0 ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ logistic r x := by
  unfold logistic
  have h1 := Rat.mul_nonneg hr hx0
  exact Rat.mul_nonneg h1 (by grind)

theorem logistic_le_one_of_le_four {r x : Rat} (hr0 : 0 ≤ r)
    (hr4 : r ≤ 4) (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    logistic r x ≤ 1 := by
  have h := logistic_le_quarter (r := r) (x := x) hr0
  grind

/-! ## Width recovery -/

theorem recSigmaR_effR {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recSigmaR R H (effR R H sigma) = sigma := by
  unfold recSigmaR effR
  have e1 : H + sigma ≠ 0 := by grind
  have hp := Rat.mul_pos hR hH
  have e2 : R * H ≠ 0 := by grind
  grind

theorem effR_recSigmaR {R H t : Rat} (hR : 0 < R)
    (hH : 0 < H) (ht : t ≠ 0) :
    effR R H (recSigmaR R H t) = t := by
  unfold effR recSigmaR
  have e1 : H + H * (R / t - 1) = H * R / t := by
    have e2 : t ≠ 0 := ht
    have e3 : H ≠ 0 := by grind
    grind
  rw [e1]
  have e4 : H * R / t ≠ 0 := by
    have hp := Rat.mul_pos hR hH
    grind
  grind

theorem recSigmaR_nonneg_iff {R H t : Rat} (_hR : 0 < R)
    (hH : 0 < H) (ht : 0 < t) :
    0 ≤ recSigmaR R H t ↔ t ≤ R := by
  unfold recSigmaR
  constructor <;> intro hh
  · by_cases hc : R < t
    · have hdiv : R / t < 1 := by
        rw [Rat.div_lt_iff ht]; grind
      have hneg : H * (R / t - 1) < 0 := by
        have hh2 := Rat.mul_pos hH
          (show (0 : Rat) < 1 - R / t by grind)
        grind
      grind
    · grind
  · have hdiv : (1 : Rat) ≤ R / t := by
      rw [le_div_iff_of_pos ht]; grind
    have hnn := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
      (show (0 : Rat) ≤ R / t - 1 by grind)
    grind

theorem recSigmaR_strictAnti {R H t u : Rat} (hR : 0 < R)
    (hH : 0 < H) (ht : 0 < t) (htu : t < u) :
    recSigmaR R H u < recSigmaR R H t := by
  unfold recSigmaR
  have hdiv : R / u < R / t := by
    rw [div_lt_div_of_pos (by grind) ht]
    have hh := Rat.mul_pos hR (show (0 : Rat) < u - t by grind)
    grind
  have hmul := Rat.mul_pos hH
    (show (0 : Rat) < R / t - R / u by grind)
  grind

theorem recSigmaX_xStar {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recSigmaX R H (xStar R H sigma) = sigma := by
  unfold recSigmaX
  rw [xStar_affine hR hH hs]
  unfold sharpFixed
  have hp := Rat.mul_pos hR hH
  have e1 : R * H ≠ 0 := by grind
  have e2 : R ≠ 0 := by grind
  grind

theorem xStar_recSigmaX {R H x : Rat} (hR : 0 < R)
    (hH : 0 < H) (hx : x < 1) :
    xStar R H (recSigmaX R H x) = x := by
  unfold xStar fixedPt effR recSigmaX
  have e1 : H + H * (R * (1 - x) - 1) = H * R * (1 - x) := by
    grind
  rw [e1]
  have hp := Rat.mul_pos hR hH
  have e2 : (1 : Rat) - x ≠ 0 := by grind
  grind

theorem recSigmaX_eq_mul {R H x : Rat} (hR : 0 < R) :
    recSigmaX R H x = H * R * (sharpFixed R - x) := by
  unfold recSigmaX sharpFixed
  have e : R ≠ 0 := by grind
  grind

theorem recSigmaX_nonneg_iff {R H x : Rat} (hR : 0 < R)
    (hH : 0 < H) :
    0 ≤ recSigmaX R H x ↔ x ≤ sharpFixed R := by
  rw [recSigmaX_eq_mul hR]
  have hp : (0 : Rat) < H * R := Rat.mul_pos hH hR
  constructor <;> intro hh
  · by_cases hc : sharpFixed R < x
    · have hneg : H * R * (sharpFixed R - x) < 0 := by
        have hh2 := Rat.mul_pos hp
          (show (0 : Rat) < x - sharpFixed R by grind)
        grind
      grind
    · grind
  · exact Rat.mul_nonneg (by grind) (by grind)

theorem recSigmaX_strictAnti {R H x y : Rat} (hR : 0 < R)
    (hH : 0 < H) (h : x < y) :
    recSigmaX R H y < recSigmaX R H x := by
  unfold recSigmaX
  have h1 := Rat.mul_pos hR (show (0 : Rat) < y - x by grind)
  have h2 := Rat.mul_pos hH
    (show (0 : Rat) < R * (1 - x) - R * (1 - y) by grind)
  grind

theorem recSigmaX_anti {R H x y : Rat} (hR : 0 < R)
    (hH : 0 < H) (h : x ≤ y) :
    recSigmaX R H y ≤ recSigmaX R H x := by
  by_cases he : x = y
  · subst he; grind
  · have hlt := recSigmaX_strictAnti hR hH (show x < y by grind)
    grind

theorem recSigmaMult_multOf {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recSigmaMult R H (multOf R H sigma) = sigma := by
  unfold recSigmaMult multOf
  have e : (2 : Rat) - (2 - effR R H sigma)
      = effR R H sigma := by grind
  rw [e]
  exact recSigmaR_effR hR hH hs

theorem multOf_recSigmaMult {R H m : Rat} (hR : 0 < R)
    (hH : 0 < H) (hm : m < 2) :
    multOf R H (recSigmaMult R H m) = m := by
  unfold multOf recSigmaMult
  have h := effR_recSigmaR hR hH
    (t := 2 - m) (by grind)
  unfold recSigmaR at h
  rw [h]; grind

theorem recSigmaMult_nonneg_iff {R H m : Rat} (hR : 0 < R)
    (hH : 0 < H) (hm : m < 2) :
    0 ≤ recSigmaMult R H m ↔ sharpMult R ≤ m := by
  unfold recSigmaMult sharpMult
  have h := recSigmaR_nonneg_iff hR hH
    (t := 2 - m) (by grind)
  unfold recSigmaR at h
  constructor <;> intro hh
  · have := h.mp hh; grind
  · apply h.mpr; grind

theorem recSigmaMult_strictMono {R H m n : Rat} (hR : 0 < R)
    (hH : 0 < H) (hm : m < n) (hn : n < 2) :
    recSigmaMult R H m < recSigmaMult R H n := by
  unfold recSigmaMult
  have h := recSigmaR_strictAnti hR hH
    (t := 2 - n) (u := 2 - m) (by grind) (by grind)
  unfold recSigmaR at h
  exact h

theorem xStar_ge_iff_rec {R H w lo : Rat} (hR : 0 < R)
    (hH : 0 < H) (hw : 0 ≤ w) :
    lo ≤ xStar R H w ↔ w ≤ recSigmaX R H lo := by
  rw [xStar_affine hR hH hw]
  unfold sharpFixed recSigmaX
  have hp := Rat.mul_pos hR hH
  have e1 : R * H ≠ 0 := by grind
  have e2 : R ≠ 0 := by grind
  constructor <;> intro hh
  · have hdiv : w / (R * H) ≤ 1 - 1 / R - lo := by grind
    rw [div_le_iff_of_pos hp] at hdiv
    grind
  · have hdiv : w / (R * H) ≤ 1 - 1 / R - lo := by
      rw [div_le_iff_of_pos hp]
      grind
    grind

theorem xStar_le_iff_rec {R H w hi : Rat} (hR : 0 < R)
    (hH : 0 < H) (hw : 0 ≤ w) :
    xStar R H w ≤ hi ↔ recSigmaX R H hi ≤ w := by
  rw [xStar_affine hR hH hw]
  unfold sharpFixed recSigmaX
  have hp := Rat.mul_pos hR hH
  have e1 : R * H ≠ 0 := by grind
  have e2 : R ≠ 0 := by grind
  constructor <;> intro hh
  · have hdiv : 1 - 1 / R - hi ≤ w / (R * H) := by grind
    rw [le_div_iff_of_pos hp] at hdiv
    grind
  · have hdiv : 1 - 1 / R - hi ≤ w / (R * H) := by
      rw [le_div_iff_of_pos hp]
      grind
    grind

/-! ## Cross-readout consistency -/

theorem one_sub_xStar_mul_effR {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (1 - xStar R H sigma) * effR R H sigma = 1 := by
  rw [xStar_eq]
  have hpos := effR_pos hR hH hs
  have e : effR R H sigma ≠ 0 := by grind
  grind

theorem xStar_mult_relation {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (1 - xStar R H sigma) * (2 - multOf R H sigma) = 1 := by
  unfold multOf
  have e : (2 : Rat) - (2 - effR R H sigma)
      = effR R H sigma := by grind
  rw [e]
  exact one_sub_xStar_mul_effR hR hH hs

theorem rOfX_xStar {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    rOfX (xStar R H sigma) = effR R H sigma := by
  unfold rOfX
  rw [xStar_eq]
  have hpos := effR_pos hR hH hs
  have e : effR R H sigma ≠ 0 := by grind
  grind

theorem rOfMult_multOf {R H sigma : Rat} :
    rOfMult (multOf R H sigma) = effR R H sigma := by
  unfold rOfMult multOf; grind

theorem xStar_of_mult {R H sigma : Rat} (_hR : 0 < R)
    (_hH : 0 < H) (_hs : 0 ≤ sigma) :
    xStar R H sigma = 1 - 1 / (2 - multOf R H sigma) := by
  unfold multOf
  have e : (2 : Rat) - (2 - effR R H sigma)
      = effR R H sigma := by grind
  rw [e, xStar_eq]

theorem mult_of_xStar {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    multOf R H sigma = 2 - 1 / (1 - xStar R H sigma) := by
  have h := rOfX_xStar hR hH hs
  unfold rOfX at h
  unfold multOf
  grind

/-! ## Main results: profile and regimes -/

theorem logistic_profile_exact {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effR R H sigma
      ∧ effR R H sigma ≤ R
      ∧ xStar R H sigma = 1 - 1 / effR R H sigma
      ∧ xStar R H sigma = sharpFixed R - sigma / (R * H)
      ∧ logistic (effR R H sigma) (xStar R H sigma)
        = xStar R H sigma
      ∧ logistic (effR R H sigma) 0 = 0
      ∧ multOf R H sigma = 2 - effR R H sigma
      ∧ recSigmaR R H (effR R H sigma) = sigma
      ∧ recSigmaX R H (xStar R H sigma) = sigma
      ∧ recSigmaMult R H (multOf R H sigma) = sigma
      ∧ xStar R H sigma ≤ sharpFixed R
      ∧ xStar R H sigma < 1
      ∧ sharpMult R ≤ multOf R H sigma
      ∧ multOf R H sigma < 2
      ∧ (1 - xStar R H sigma) * (2 - multOf R H sigma) = 1 := by
  exact ⟨effR_pos hR hH hs, effR_le hR hH hs, xStar_eq,
    xStar_affine hR hH hs, logistic_xStar hR hH hs,
    logistic_zero _, multOf_eq, recSigmaR_effR hR hH hs,
    recSigmaX_xStar hR hH hs, recSigmaMult_multOf hR hH hs,
    xStar_le_sharp hR hH hs, xStar_lt_one hR hH hs,
    multOf_ge_sharp hR hH hs, multOf_lt_two hR hH hs,
    xStar_mult_relation hR hH hs⟩

theorem regime_exact {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    ((1 < effR R H sigma ∧ effR R H sigma < 3)
      ↔ sigma3 R H < sigma ∧ sigma < sigma1 R H)
      ∧ (effR R H sigma < 1 ↔ sigma1 R H < sigma)
      ∧ (3 < effR R H sigma ↔ sigma < sigma3 R H)
      ∧ (effR R H sigma = 3 ↔ sigma = sigma3 R H)
      ∧ (effR R H sigma = 1 ↔ sigma = sigma1 R H)
      ∧ (absRat (multOf R H sigma) < 1
        ↔ sigma3 R H < sigma ∧ sigma < sigma1 R H)
      ∧ (multOf R H sigma < -1 ↔ sigma < sigma3 R H)
      ∧ (1 < multOf R H sigma ↔ sigma1 R H < sigma)
      ∧ (0 < xStar R H sigma ↔ sigma < sigma1 R H)
      ∧ (xStar R H sigma = 0 ↔ sigma = sigma1 R H)
      ∧ (xStar R H sigma < 0 ↔ sigma1 R H < sigma)
      ∧ (R ≤ 1 → ¬ (1 < effR R H sigma
          ∧ effR R H sigma < 3) ∧ xStar R H sigma ≤ 0)
      ∧ (R ≤ 3 → ¬ 3 < effR R H sigma)
      ∧ (3 < R → 0 < sigma3 R H ∧ sigma3 R H < sigma1 R H) := by
  refine ⟨stable_iff hR hH hs, extinction_iff hR hH hs,
    overstable_iff hR hH hs, effR_eq_three_iff hR hH hs,
    effR_eq_one_iff hR hH hs, absMult_lt_one_iff hR hH hs,
    multOf_lt_neg_one_iff hR hH hs,
    multOf_gt_one_iff hR hH hs, xStar_pos_iff hR hH hs,
    xStar_eq_zero_iff hR hH hs, xStar_neg_iff hR hH hs,
    fun hR1 => ⟨?_, ?_⟩, fun hR3 => ?_,
    fun hR3 => ⟨sigma3_pos hH hR3,
      sigma3_lt_sigma1 hH hR3⟩⟩
  · intro hstable
    have h := (stable_iff hR hH hs).mp hstable
    have h1 := sigma1_nonpos hH hR1
    grind
  · have hpos := xStar_pos_iff hR hH hs
    have h1 := sigma1_nonpos hH hR1
    grind
  · intro hover
    have h := (overstable_iff hR hH hs).mp hover
    have h3 := sigma3_nonpos hH hR3
    grind

theorem width_stabilizes_then_extinguishes {R H : Rat}
    (hR : 0 < R) (hH : 0 < H) :
    (3 < R → 0 < sigma3 R H ∧ sigma3 R H < sigma1 R H
      ∧ (∀ sigma : Rat, 0 ≤ sigma → sigma < sigma3 R H →
          3 < effR R H sigma ∧ multOf R H sigma < -1)
      ∧ effR R H (sigma3 R H) = 3
      ∧ xStar R H (sigma3 R H) = 2 / 3
      ∧ multOf R H (sigma3 R H) = -1
      ∧ (∀ sigma : Rat, sigma3 R H < sigma →
          sigma < sigma1 R H →
          1 < effR R H sigma ∧ effR R H sigma < 3
            ∧ absRat (multOf R H sigma) < 1
            ∧ 0 < xStar R H sigma ∧ xStar R H sigma < 2 / 3)
      ∧ effR R H (sigma1 R H) = 1
      ∧ xStar R H (sigma1 R H) = 0
      ∧ multOf R H (sigma1 R H) = 1
      ∧ (∀ sigma : Rat, sigma1 R H < sigma →
          effR R H sigma < 1 ∧ xStar R H sigma < 0
            ∧ 1 < multOf R H sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ sigma < sigma3 R H)
      ∧ (∃ sigma : Rat, sigma3 R H < sigma
          ∧ sigma < sigma1 R H)
      ∧ (∃ sigma : Rat, sigma1 R H < sigma))
      ∧ (1 < R → R ≤ 3 → sigma3 R H ≤ 0 ∧ 0 < sigma1 R H
        ∧ (∀ sigma : Rat, 0 ≤ sigma →
            ¬ 3 < effR R H sigma)
        ∧ (1 < R → R < 3 → 1 < effR R H 0
            ∧ effR R H 0 < 3)
        ∧ (R = 3 → effR R H 0 = 3 ∧ multOf R H 0 = -1)
        ∧ (∀ sigma : Rat, sigma1 R H < sigma →
            effR R H sigma < 1 ∧ xStar R H sigma < 0))
      ∧ (R ≤ 1 → sigma1 R H ≤ 0
        ∧ (∀ sigma : Rat, 0 ≤ sigma →
            effR R H sigma ≤ 1 ∧ xStar R H sigma ≤ 0
              ∧ ¬ (1 < effR R H sigma
                ∧ effR R H sigma < 3))) := by
  refine ⟨fun hR3 => ?_, fun hR1 hR3 => ?_, fun hR1 => ?_⟩
  · have hs3 := sigma3_pos hH hR3
    have hlt := sigma3_lt_sigma1 hH hR3
    have hs1 := sigma1_pos hH (show (1 : Rat) < R by grind)
    refine ⟨hs3, hlt, fun sigma hs hlt3 => ⟨?_, ?_⟩,
      effR_sigma3 hR hH hR3, xStar_sigma3 hR hH hR3,
      multOf_sigma3 hR hH hR3,
      fun sigma hgt3 hlt1 => ?_,
      effR_sigma1 hR hH (show (1 : Rat) < R by grind),
      xStar_sigma1 hR hH (show (1 : Rat) < R by grind),
      multOf_sigma1 hR hH (show (1 : Rat) < R by grind),
      fun sigma hgt1 => ?_,
      ⟨sigma3 R H / 2, by grind, by grind⟩,
      ⟨(sigma3 R H + sigma1 R H) / 2, by grind, by grind⟩,
      ⟨sigma1 R H + H, by grind⟩⟩
    · exact (overstable_iff hR hH hs).mpr hlt3
    · exact (multOf_lt_neg_one_iff hR hH hs).mpr hlt3
    · have hs : (0 : Rat) ≤ sigma := by grind
      have hstable := (stable_iff hR hH hs).mpr ⟨hgt3, hlt1⟩
      have habs := (absMult_lt_one_iff hR hH hs).mpr
        ⟨hgt3, hlt1⟩
      have hxpos := (xStar_pos_iff hR hH hs).mpr hlt1
      have hxlt : xStar R H sigma < 2 / 3 := by
        have hanti := xStar_strictAnti hR hH
          (show (0 : Rat) ≤ sigma3 R H by grind) hgt3
        rw [xStar_sigma3 hR hH hR3] at hanti
        exact hanti
      exact ⟨hstable.1, hstable.2, habs, hxpos, hxlt⟩
    · have hs : (0 : Rat) ≤ sigma := by grind
      exact ⟨(extinction_iff hR hH hs).mpr hgt1,
        (xStar_neg_iff hR hH hs).mpr hgt1,
        (multOf_gt_one_iff hR hH hs).mpr hgt1⟩
  · refine ⟨sigma3_nonpos hH hR3, sigma1_pos hH hR1,
      fun sigma hs hover => ?_, fun _ hlt => ?_,
      fun he => ?_, fun sigma hgt1 => ?_⟩
    · have h := (overstable_iff hR hH hs).mp hover
      have h3 := sigma3_nonpos hH hR3
      grind
    · rw [effR_zero hH]; exact ⟨by grind, hlt⟩
    · rw [effR_zero hH, multOf_zero hH]
      unfold sharpMult
      exact ⟨he, by grind⟩
    · have hs : (0 : Rat) ≤ sigma := by
        have := sigma1_pos hH hR1; grind
      exact ⟨(extinction_iff hR hH hs).mpr hgt1,
        (xStar_neg_iff hR hH hs).mpr hgt1⟩
  · refine ⟨sigma1_nonpos hH hR1, fun sigma hs => ?_⟩
    have hle : effR R H sigma ≤ 1 := by
      have h1 := effR_le hR hH hs
      grind
    have hx : xStar R H sigma ≤ 0 := by
      have hpos := xStar_pos_iff hR hH hs
      have h1 := sigma1_nonpos hH hR1
      grind
    exact ⟨hle, hx, by grind⟩

theorem cross_readout_consistency {R1 H1 R2 H2 sigma : Rat}
    (hR1 : 0 < R1) (hH1 : 0 < H1) (hR2 : 0 < R2)
    (hH2 : 0 < H2) (hs : 0 ≤ sigma) :
    recSigmaX R1 H1 (xStar R1 H1 sigma)
      = recSigmaX R2 H2 (xStar R2 H2 sigma)
      ∧ recSigmaMult R1 H1 (multOf R1 H1 sigma)
        = recSigmaMult R2 H2 (multOf R2 H2 sigma)
      ∧ recSigmaR R1 H1 (effR R1 H1 sigma)
        = recSigmaR R2 H2 (effR R2 H2 sigma)
      ∧ (1 - xStar R1 H1 sigma) * (2 - multOf R1 H1 sigma)
        = (1 - xStar R2 H2 sigma) * (2 - multOf R2 H2 sigma)
      ∧ (1 - xStar R1 H1 sigma) * (2 - multOf R1 H1 sigma)
        = 1
      ∧ rOfX (xStar R1 H1 sigma) = effR R1 H1 sigma
      ∧ rOfMult (multOf R1 H1 sigma) = effR R1 H1 sigma
      ∧ xStar R1 H1 sigma
        = 1 - 1 / (2 - multOf R1 H1 sigma)
      ∧ multOf R1 H1 sigma
        = 2 - 1 / (1 - xStar R1 H1 sigma) := by
  rw [recSigmaX_xStar hR1 hH1 hs, recSigmaX_xStar hR2 hH2 hs,
    recSigmaMult_multOf hR1 hH1 hs,
    recSigmaMult_multOf hR2 hH2 hs,
    recSigmaR_effR hR1 hH1 hs, recSigmaR_effR hR2 hH2 hs,
    xStar_mult_relation hR1 hH1 hs,
    xStar_mult_relation hR2 hH2 hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rOfX_xStar hR1 hH1 hs,
    rOfMult_multOf, xStar_of_mult hR1 hH1 hs,
    mult_of_xStar hR1 hH1 hs⟩

theorem width_identification {R H sigma x t m : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hx : x < 1) (ht : 0 < t) (hm : m < 2) :
    recSigmaX R H (xStar R H sigma) = sigma
      ∧ xStar R H (recSigmaX R H x) = x
      ∧ recSigmaR R H (effR R H sigma) = sigma
      ∧ effR R H (recSigmaR R H t) = t
      ∧ recSigmaMult R H (multOf R H sigma) = sigma
      ∧ multOf R H (recSigmaMult R H m) = m
      ∧ (0 ≤ recSigmaX R H x ↔ x ≤ sharpFixed R)
      ∧ (0 ≤ recSigmaR R H t ↔ t ≤ R)
      ∧ (0 ≤ recSigmaMult R H m ↔ sharpMult R ≤ m)
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (xStar R H a = xStar R H b ↔ a = b))
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (multOf R H a = multOf R H b ↔ a = b))
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (effR R H a = effR R H b ↔ a = b)) := by
  refine ⟨recSigmaX_xStar hR hH hs, xStar_recSigmaX hR hH hx,
    recSigmaR_effR hR hH hs,
    effR_recSigmaR hR hH (by grind),
    recSigmaMult_multOf hR hH hs,
    multOf_recSigmaMult hR hH hm,
    recSigmaX_nonneg_iff hR hH, recSigmaR_nonneg_iff hR hH ht,
    recSigmaMult_nonneg_iff hR hH hm,
    fun a b ha hb => ⟨fun h => xStar_inj hR hH ha hb h,
      fun h => by rw [h]⟩,
    fun a b ha hb => ⟨fun h => multOf_inj hR hH ha hb h,
      fun h => by rw [h]⟩,
    fun a b ha hb => ⟨fun h => effR_inj hR hH ha hb h,
      fun h => by rw [h]⟩⟩

theorem monotonicity_exact {R H sigma x y t u m n : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hxy : x < y) (ht : 0 < t) (htu : t < u)
    (hmn : m < n) (hn : n < 2) :
    (∀ a b : Rat, 0 ≤ a → a < b →
        effR R H b < effR R H a)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          xStar R H b < xStar R H a)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          multOf R H a < multOf R H b)
      ∧ recSigmaX R H y < recSigmaX R H x
      ∧ recSigmaR R H u < recSigmaR R H t
      ∧ recSigmaMult R H m < recSigmaMult R H n
      ∧ effR R H sigma ≤ R
      ∧ xStar R H sigma ≤ sharpFixed R
      ∧ sharpMult R ≤ multOf R H sigma := by
  exact ⟨fun a b ha hab => effR_strictAnti hR hH ha hab,
    fun a b ha hab => xStar_strictAnti hR hH ha hab,
    fun a b ha hab => multOf_strictMono hR hH ha hab,
    recSigmaX_strictAnti hR hH hxy,
    recSigmaR_strictAnti hR hH ht htu,
    recSigmaMult_strictMono hR hH hmn hn,
    effR_le hR hH hs, xStar_le_sharp hR hH hs,
    multOf_ge_sharp hR hH hs⟩

end

end LeanPool.LogisticFixedPointInterface
