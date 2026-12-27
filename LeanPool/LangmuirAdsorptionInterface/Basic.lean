/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Langmuir adsorption interface: coverage profile

Known relation, stated plainly: in competitive
Langmuir adsorption two species with dimensionless
loads `a` and `b` (affinity times pressure each)
cover fractions `a / (1 + a + b)` and
`b / (1 + a + b)` of a surface, leaving the empty
share `1 / (1 + a + b)`. The adsorption record is
cited qualitatively only; no measured value is used
anywhere, and no DOI is asserted for it in this
package. Candidate: an interface of width `sigma`
against a scale `H` softens both affinities by the
share `H / (H + sigma)`, so coverage reads
`H * a / ((H + sigma) + H * (a + b))` and likewise
for the second species, with empty share
`(H + sigma) / ((H + sigma) + H * (a + b))`. Then
total coverage is suppressed below sharp and the
empty share rises, but the selectivity ratio of the
two coverages is exactly `a / b` at every width:
width hides from the ratio and shows in the total.
Half coverage sits exactly at width
`H * (a + b - 1)`, and raising one load displaces
the other species off the surface. That preserved
ratio with suppressed total, plus displacement, is
the discriminator. Distinct from TwoCarrierMixing
(coupled carrier eigenvalues), InterfaceWidthEvolution
(scalar filter relaxation), and
ConcatenationThresholdInterface (iterated squaring
of an error rate): here width is read from surface
coverage shares that must sum to one. Interval
feasibility built in from the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Langmuir
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; no root and no floating point.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section
/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have hpos := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff hc]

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

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        rw [← he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a * c < b := by grind
      have h3 := (Rat.lt_div_iff hc).mpr hlt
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
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  induction n with
  | zero => omega
  | succ k _ =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    have hnn := nat_cast_nonneg k
    grind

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

theorem mul_ne_zero_of_ne {x y : Rat}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

theorem mul_le_mul_of_nonneg_rat {a b c d : Rat}
    (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : a * c ≤ b * d := by
  have e1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right h1 hc
  have e2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left h2 (by grind)
  grind

theorem mul_lt_mul_of_pos_rat {a b c d : Rat}
    (h1 : a < b) (h2 : c ≤ d) (ha : 0 ≤ a)
    (hc : 0 < c) : a * c < b * d := by
  have e1 : a * c < b * c :=
    Rat.mul_lt_mul_of_pos_right h1 hc
  have e2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left h2 (by grind)
  grind

theorem pow_pos_rat {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < a ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h := Rat.mul_pos ih ha
    grind

theorem pow_nonneg_rat {a : Rat} (ha : 0 ≤ a)
    (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h := Rat.mul_nonneg ih ha
    grind

theorem pow_succ_rat (a : Rat) (n : Nat) :
    a ^ (n + 1) = a ^ n * a := by grind

theorem pow_one_rat (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => grind
  | succ k ih => grind


/-! ## Candidate definitions -/

/-- Dimensionless adsorption load: affinity times
pressure, the known Langmuir combination. -/
@[expose] def load (K P : Rat) : Rat :=
  K * P

/-- Softening share scale over scale plus width:
the factor by which the candidate interface
softens both affinities. -/
@[expose] def soft (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Hesitance share width over scale plus width. -/
@[expose] def hes (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Common coverage denominator: scale plus width
plus scale times total load. -/
@[expose] def denom (H sigma a b : Rat) : Rat :=
  (H + sigma) + H * (a + b)

/-- Coverage share of species one at loads `a` and
`b` through an interface of width `sigma` against
scale `H`. -/
@[expose] def cover1 (H sigma a b : Rat) : Rat :=
  H * a / denom H sigma a b

/-- Coverage share of species two. -/
@[expose] def cover2 (H sigma a b : Rat) : Rat :=
  H * b / denom H sigma a b

/-- Empty share of the surface. -/
@[expose] def emptyShare (H sigma a b : Rat) :
    Rat :=
  (H + sigma) / denom H sigma a b

/-- Total covered share of the surface. -/
@[expose] def totalCover (H sigma a b : Rat) :
    Rat :=
  H * (a + b) / denom H sigma a b

/-- Sharp species-one coverage, no interface: the
known competitive Langmuir share. -/
@[expose] def sharp1 (a b : Rat) : Rat :=
  a / (1 + a + b)

/-- Sharp species-two coverage. -/
@[expose] def sharp2 (a b : Rat) : Rat :=
  b / (1 + a + b)

/-- Sharp empty share. -/
@[expose] def sharpEmpty (a b : Rat) : Rat :=
  1 / (1 + a + b)

/-- Sharp total coverage. -/
@[expose] def sharpTotal (a b : Rat) : Rat :=
  (a + b) / (1 + a + b)

/-- Selectivity: ratio of the two loads. -/
@[expose] def selectivity (a b : Rat) : Rat :=
  a / b

/-- Width recovered from an empty-share readout
`e` at total load `L`. -/
@[expose] def recWidth (H L e : Rat) : Rat :=
  H * (e * L / (1 - e) - 1)

/-- Softening recovered from an empty-share
readout `e` at total load `L`. -/
@[expose] def recSoft (L e : Rat) : Rat :=
  (1 - e) / (e * L)

/-- Total load recovered from an empty-share
readout `e` at scale `H` and width `sigma`. -/
@[expose] def recLoad (H sigma e : Rat) : Rat :=
  (1 - e) * (H + sigma) / (e * H)

/-- Width ramp: start plus one declared increment
per step. -/
@[expose] def widthRamp (s0 d : Rat) (n : Nat) :
    Rat :=
  s0 + n * d

/-- Load ramp: start plus one declared increment
per step. -/
@[expose] def loadRamp (a0 d : Rat) (n : Nat) :
    Rat :=
  a0 + n * d

/-- Accumulated total coverage over the first `n`
steps of a species-one load ramp. -/
@[expose] def accumTotal (H sigma a b d : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => accumTotal H sigma a b d n
      + totalCover H sigma (loadRamp a d n) b

theorem load_def (K P : Rat) :
    load K P = K * P := rfl

theorem soft_def (H sigma : Rat) :
    soft H sigma = H / (H + sigma) := rfl

theorem hes_def (H sigma : Rat) :
    hes H sigma = sigma / (H + sigma) := rfl

theorem denom_def (H sigma a b : Rat) :
    denom H sigma a b
      = (H + sigma) + H * (a + b) := rfl

theorem cover1_def (H sigma a b : Rat) :
    cover1 H sigma a b
      = H * a / denom H sigma a b := rfl

theorem cover2_def (H sigma a b : Rat) :
    cover2 H sigma a b
      = H * b / denom H sigma a b := rfl

theorem emptyShare_def (H sigma a b : Rat) :
    emptyShare H sigma a b
      = (H + sigma) / denom H sigma a b := rfl

theorem totalCover_def (H sigma a b : Rat) :
    totalCover H sigma a b
      = H * (a + b) / denom H sigma a b := rfl

theorem sharp1_def (a b : Rat) :
    sharp1 a b = a / (1 + a + b) := rfl

theorem sharp2_def (a b : Rat) :
    sharp2 a b = b / (1 + a + b) := rfl

theorem sharpEmpty_def (a b : Rat) :
    sharpEmpty a b = 1 / (1 + a + b) := rfl

theorem sharpTotal_def (a b : Rat) :
    sharpTotal a b = (a + b) / (1 + a + b) := rfl

theorem selectivity_def (a b : Rat) :
    selectivity a b = a / b := rfl

theorem recWidth_def (H L e : Rat) :
    recWidth H L e = H * (e * L / (1 - e) - 1) :=
  rfl

theorem recSoft_def (L e : Rat) :
    recSoft L e = (1 - e) / (e * L) := rfl

theorem recLoad_def (H sigma e : Rat) :
    recLoad H sigma e
      = (1 - e) * (H + sigma) / (e * H) := rfl

theorem widthRamp_def (s0 d : Rat) (n : Nat) :
    widthRamp s0 d n = s0 + n * d := rfl

theorem loadRamp_def (a0 d : Rat) (n : Nat) :
    loadRamp a0 d n = a0 + n * d := rfl

theorem accumTotal_zero (H sigma a b d : Rat) :
    accumTotal H sigma a b d 0 = 0 := rfl

theorem accumTotal_succ (H sigma a b d : Rat)
    (n : Nat) :
    accumTotal H sigma a b d (n + 1)
      = accumTotal H sigma a b d n
        + totalCover H sigma (loadRamp a d n) b :=
  rfl

/-! ## Coverage profile -/

theorem denom_pos {H sigma a b : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b) :
    0 < denom H sigma a b := by
  unfold denom
  have h1 := Rat.mul_pos hH
    (show (0 : Rat) < a + b by grind)
  grind

theorem denom_pos_of_nonneg {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    0 < denom H sigma a b := by
  unfold denom
  have h1 := Rat.mul_nonneg (by grind : (0:Rat) ≤ H)
    (show (0 : Rat) ≤ a + b by grind)
  grind

theorem soft_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < soft H sigma := by
  unfold soft
  exact div_pos_of_pos_of_pos hH (by grind)

theorem soft_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soft H sigma < 1 := by
  unfold soft
  rw [div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem hes_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < hes H sigma := by
  unfold hes
  exact div_pos_of_pos_of_pos hs (by grind)

theorem hes_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : hes H sigma < 1 := by
  unfold hes
  rw [div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_add_hes {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) :
    soft H sigma + hes H sigma = 1 := by
  unfold soft hes
  have h1 : H + sigma ≠ 0 := by grind
  grind

theorem cover1_pos {H sigma a b : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b) :
    0 < cover1 H sigma a b := by
  unfold cover1
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hH ha) (denom_pos hH hs ha hb)

theorem cover1_lt_one {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) : cover1 H sigma a b < 1 := by
  unfold cover1 denom
  rw [div_lt_iff_of_pos (show (0:Rat) < (H + sigma) + H * (a + b) from denom_pos hH hs ha hb)]
  have h1 : 0 < H * b := Rat.mul_pos hH hb
  grind

theorem cover2_pos {H sigma a b : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b) :
    0 < cover2 H sigma a b := by
  unfold cover2
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hH hb) (denom_pos hH hs ha hb)

theorem cover2_lt_one {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) : cover2 H sigma a b < 1 := by
  unfold cover2 denom
  rw [div_lt_iff_of_pos (show (0:Rat) < (H + sigma) + H * (a + b) from denom_pos hH hs ha hb)]
  have h1 : 0 < H * a := Rat.mul_pos hH ha
  grind

theorem emptyShare_pos {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) : 0 < emptyShare H sigma a b := by
  unfold emptyShare
  exact div_pos_of_pos_of_pos (by grind)
    (denom_pos hH hs ha hb)

theorem emptyShare_lt_one {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) : emptyShare H sigma a b < 1 := by
  unfold emptyShare denom
  rw [div_lt_iff_of_pos (show (0:Rat) < (H + sigma) + H * (a + b) from denom_pos hH hs ha hb)]
  have h1 := Rat.mul_pos hH
    (show (0 : Rat) < a + b by grind)
  grind

theorem totalCover_pos {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) : 0 < totalCover H sigma a b := by
  unfold totalCover
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hH (by grind))
    (denom_pos hH hs ha hb)

theorem totalCover_lt_one {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) : totalCover H sigma a b < 1 := by
  unfold totalCover denom
  rw [div_lt_iff_of_pos (show (0:Rat) < (H + sigma) + H * (a + b) from denom_pos hH hs ha hb)]
  grind

theorem cover_sum_eq_one {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b + cover2 H sigma a b
      + emptyShare H sigma a b = 1 := by
  unfold cover1 cover2 emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem total_eq_cover_add {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    totalCover H sigma a b
      = cover1 H sigma a b + cover2 H sigma a b := by
  unfold totalCover cover1 cover2 denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem total_add_empty_eq_one {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    totalCover H sigma a b
      + emptyShare H sigma a b = 1 := by
  have h1 := cover_sum_eq_one hH hs ha hb
  have h2 := total_eq_cover_add hH hs ha hb
  grind

theorem cover1_lt_sharp1 {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b < sharp1 a b := by
  unfold cover1 sharp1 denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [div_lt_div_of_pos hd (by grind)]
  have h1 : 0 < a * sigma := Rat.mul_pos ha hs
  grind

theorem cover2_lt_sharp2 {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover2 H sigma a b < sharp2 a b := by
  unfold cover2 sharp2 denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [div_lt_div_of_pos hd (by grind)]
  have h1 : 0 < b * sigma := Rat.mul_pos hb hs
  grind

theorem total_lt_sharpTotal {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    totalCover H sigma a b < sharpTotal a b := by
  unfold totalCover sharpTotal denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [div_lt_div_of_pos hd (by grind)]
  have h1 : 0 < (a + b) * sigma :=
    Rat.mul_pos (by grind) hs
  grind

theorem empty_gt_sharpEmpty {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    sharpEmpty a b < emptyShare H sigma a b := by
  unfold sharpEmpty emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [div_lt_div_of_pos (by grind) hd]
  have h1 : 0 < sigma * (a + b) :=
    Rat.mul_pos hs (by grind)
  grind

theorem coverage_profile_exact {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    0 < cover1 H sigma a b
      ∧ cover1 H sigma a b < 1
      ∧ 0 < cover2 H sigma a b
      ∧ cover2 H sigma a b < 1
      ∧ 0 < emptyShare H sigma a b
      ∧ emptyShare H sigma a b < 1
      ∧ 0 < totalCover H sigma a b
      ∧ totalCover H sigma a b < 1
      ∧ cover1 H sigma a b + cover2 H sigma a b
          + emptyShare H sigma a b = 1
      ∧ totalCover H sigma a b
          = cover1 H sigma a b
            + cover2 H sigma a b
      ∧ cover1 H sigma a b < sharp1 a b
      ∧ totalCover H sigma a b < sharpTotal a b
      ∧ sharpEmpty a b < emptyShare H sigma a b := by
  exact ⟨cover1_pos hH hs ha hb,
    cover1_lt_one hH hs ha hb,
    cover2_pos hH hs ha hb,
    cover2_lt_one hH hs ha hb,
    emptyShare_pos hH hs ha hb,
    emptyShare_lt_one hH hs ha hb,
    totalCover_pos hH hs ha hb,
    totalCover_lt_one hH hs ha hb,
    cover_sum_eq_one hH hs ha hb,
    total_eq_cover_add hH hs ha hb,
    cover1_lt_sharp1 hH hs ha hb,
    total_lt_sharpTotal hH hs ha hb,
    empty_gt_sharpEmpty hH hs ha hb⟩

/-! ## Half coverage and selectivity -/

theorem total_eq_half_iff {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    totalCover H sigma a b = 1 / 2
      ↔ sigma = H * (a + b - 1) := by
  unfold totalCover denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  constructor <;> intro h <;> grind

theorem total_lt_half_iff {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    totalCover H sigma a b < 1 / 2
      ↔ H * (a + b - 1) < sigma := by
  unfold totalCover denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [div_lt_iff_of_pos hd]
  constructor <;> intro h <;> grind

theorem half_lt_total_iff {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    1 / 2 < totalCover H sigma a b
      ↔ sigma < H * (a + b - 1) := by
  unfold totalCover denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [lt_div_iff_of_pos hd]
  constructor <;> intro h <;> grind

theorem empty_eq_half_iff {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    emptyShare H sigma a b = 1 / 2
      ↔ sigma = H * (a + b - 1) := by
  have h1 := total_add_empty_eq_one hH hs ha hb
  have h2 := total_eq_half_iff hH hs ha hb
  constructor <;> intro h <;> grind

theorem cover1_eq_cover2_iff {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b = cover2 H sigma a b
      ↔ a = b := by
  unfold cover1 cover2 denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  constructor <;> intro h <;> grind

theorem cover1_lt_cover2_iff {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b < cover2 H sigma a b
      ↔ a < b := by
  unfold cover1 cover2 denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  rw [div_lt_div_of_pos hd hd]
  constructor <;> intro h
  · by_cases hc : a < b
    · exact hc
    · exfalso
      have h1 : H * b * ((H + sigma) + H * (a + b))
          ≤ H * a * ((H + sigma) + H * (a + b)) := by
        apply Rat.mul_le_mul_of_nonneg_right _ (by grind)
        have h2 : H * b ≤ H * a :=
          Rat.mul_le_mul_of_nonneg_left (by grind)
            (by grind)
        grind
      grind
  · have h1 : H * a < H * b :=
      Rat.mul_lt_mul_of_pos_left h hH
    have h2 := Rat.mul_lt_mul_of_pos_right h1 hd
    grind

theorem half_coverage_threshold {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    (totalCover H sigma a b = 1 / 2
      ↔ sigma = H * (a + b - 1))
      ∧ (totalCover H sigma a b < 1 / 2
        ↔ H * (a + b - 1) < sigma)
      ∧ (1 / 2 < totalCover H sigma a b
        ↔ sigma < H * (a + b - 1))
      ∧ (emptyShare H sigma a b = 1 / 2
        ↔ sigma = H * (a + b - 1))
      ∧ (cover1 H sigma a b = cover2 H sigma a b
        ↔ a = b)
      ∧ (cover1 H sigma a b < cover2 H sigma a b
        ↔ a < b) := by
  exact ⟨total_eq_half_iff hH hs ha hb,
    total_lt_half_iff hH hs ha hb,
    half_lt_total_iff hH hs ha hb,
    empty_eq_half_iff hH hs ha hb,
    cover1_eq_cover2_iff hH hs ha hb,
    cover1_lt_cover2_iff hH hs ha hb⟩

theorem cover_ratio_eq_selectivity
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    cover1 H sigma a b / cover2 H sigma a b
      = selectivity a b := by
  unfold cover1 cover2 selectivity denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem cover_ratio_width_independent
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (hs2 : 0 < s2) (ha : 0 < a) (hb : 0 < b) :
    cover1 H s1 a b / cover2 H s1 a b
      = cover1 H s2 a b / cover2 H s2 a b := by
  rw [cover_ratio_eq_selectivity hH hs1 ha hb,
    cover_ratio_eq_selectivity hH hs2 ha hb]

theorem cover1_div_total {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b / totalCover H sigma a b
      = a / (a + b) := by
  unfold cover1 totalCover denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem cover2_div_total {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover2 H sigma a b / totalCover H sigma a b
      = b / (a + b) := by
  unfold cover2 totalCover denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem selectivity_exact {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b / cover2 H sigma a b
        = selectivity a b
      ∧ (∀ s2 : Rat, 0 < s2 →
          cover1 H sigma a b / cover2 H sigma a b
            = cover1 H s2 a b / cover2 H s2 a b)
      ∧ cover1 H sigma a b / totalCover H sigma a b
          = a / (a + b)
      ∧ cover2 H sigma a b / totalCover H sigma a b
          = b / (a + b)
      ∧ (cover1 H sigma a b < cover2 H sigma a b
          ↔ a < b) := by
  exact ⟨cover_ratio_eq_selectivity hH hs ha hb,
    fun s2 hs2 =>
      cover_ratio_width_independent hH hs hs2 ha hb,
    cover1_div_total hH hs ha hb,
    cover2_div_total hH hs ha hb,
    cover1_lt_cover2_iff hH hs ha hb⟩

/-! ## Cross-readout consistency -/

theorem recWidth_emptyShare {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    recWidth H (a + b) (emptyShare H sigma a b)
      = sigma := by
  unfold recWidth emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  have hpos : 0 < H * (a + b) :=
    Rat.mul_pos hH (by grind)
  grind

theorem recSoft_emptyShare {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    recSoft (a + b) (emptyShare H sigma a b)
      = soft H sigma := by
  unfold recSoft emptyShare soft denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  have hpos : 0 < H * (a + b) :=
    Rat.mul_pos hH (by grind)
  grind

theorem recLoad_emptyShare {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    recLoad H sigma (emptyShare H sigma a b)
      = a + b := by
  unfold recLoad emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  have hpos : 0 < H * (a + b) :=
    Rat.mul_pos hH (by grind)
  have hne1 : (H + sigma) ≠ 0 := by grind
  have hne2 : H ≠ 0 := by grind
  have hne3 : (H + sigma) + H * (a + b) ≠ 0 := by
    grind
  grind

theorem total_div_empty {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    totalCover H sigma a b / emptyShare H sigma a b
      = H * (a + b) / (H + sigma) := by
  unfold totalCover emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem cover1_div_empty {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover1 H sigma a b / emptyShare H sigma a b
      = H * a / (H + sigma) := by
  unfold cover1 emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem cover2_div_empty {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    cover2 H sigma a b / emptyShare H sigma a b
      = H * b / (H + sigma) := by
  unfold cover2 emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem cross_readout_consistency
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    recWidth H (a + b) (emptyShare H sigma a b)
        = sigma
      ∧ recSoft (a + b) (emptyShare H sigma a b)
          = soft H sigma
      ∧ recLoad H sigma (emptyShare H sigma a b)
          = a + b
      ∧ totalCover H sigma a b
          / emptyShare H sigma a b
          = H * (a + b) / (H + sigma)
      ∧ cover1 H sigma a b / emptyShare H sigma a b
          = H * a / (H + sigma)
      ∧ cover2 H sigma a b / emptyShare H sigma a b
          = H * b / (H + sigma) := by
  exact ⟨recWidth_emptyShare hH hs ha hb,
    recSoft_emptyShare hH hs ha hb,
    recLoad_emptyShare hH hs ha hb,
    total_div_empty hH hs ha hb,
    cover1_div_empty hH hs ha hb,
    cover2_div_empty hH hs ha hb⟩

/-! ## Width identification and monotonicity -/

theorem emptyShare_inj_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (ha : 0 < a) (hb : 0 < b)
    (h : emptyShare H s1 a b
      = emptyShare H s2 a b) : s1 = s2 := by
  have h1 := recWidth_emptyShare hH hs1 ha hb
  have h2 := recWidth_emptyShare hH hs2 ha hb
  rw [h] at h1
  grind

theorem totalCover_inj_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (ha : 0 < a) (hb : 0 < b)
    (h : totalCover H s1 a b
      = totalCover H s2 a b) : s1 = s2 := by
  have e1 := total_add_empty_eq_one hH hs1 ha hb
  have e2 := total_add_empty_eq_one hH hs2 ha hb
  have hempty : emptyShare H s1 a b
      = emptyShare H s2 a b := by grind
  exact emptyShare_inj_width hH hs1 hs2 ha hb hempty

theorem cover1_inj_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (ha : 0 < a) (hb : 0 < b)
    (h : cover1 H s1 a b = cover1 H s2 a b) :
    s1 = s2 := by
  unfold cover1 denom at h
  have hd1 := denom_pos hH hs1 ha hb
  have hd2 := denom_pos hH hs2 ha hb
  unfold denom at hd1 hd2
  have hpos : 0 < H * a := Rat.mul_pos hH ha
  grind

theorem cover1_antitone_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (ha : 0 < a)
    (hb : 0 < b) (h : s1 < s2) :
    cover1 H s2 a b < cover1 H s1 a b := by
  unfold cover1 denom
  have hd1 := denom_pos hH hs1 ha hb
  have hd2 := denom_pos hH (show (0:Rat) < s2 by grind) ha hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd2 hd1]
  have hpos : 0 < H * a := Rat.mul_pos hH ha
  have h1 : H * a * ((H + s1) + H * (a + b))
      < H * a * ((H + s2) + H * (a + b)) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hpos
  grind

theorem cover2_antitone_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (ha : 0 < a)
    (hb : 0 < b) (h : s1 < s2) :
    cover2 H s2 a b < cover2 H s1 a b := by
  unfold cover2 denom
  have hd1 := denom_pos hH hs1 ha hb
  have hd2 := denom_pos hH (show (0:Rat) < s2 by grind) ha hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd2 hd1]
  have hpos : 0 < H * b := Rat.mul_pos hH hb
  have h1 : H * b * ((H + s1) + H * (a + b))
      < H * b * ((H + s2) + H * (a + b)) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hpos
  grind

theorem totalCover_antitone_width
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (h : s1 < s2) :
    totalCover H s2 a b < totalCover H s1 a b := by
  unfold totalCover denom
  have hd1 := denom_pos hH hs1 ha hb
  have hd2 := denom_pos hH (show (0:Rat) < s2 by grind) ha hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd2 hd1]
  have hpos : 0 < H * (a + b) :=
    Rat.mul_pos hH (by grind)
  have h1 : H * (a + b) * ((H + s1) + H * (a + b))
      < H * (a + b) * ((H + s2) + H * (a + b)) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hpos
  grind

theorem emptyShare_mono_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (ha : 0 < a)
    (hb : 0 < b) (h : s1 < s2) :
    emptyShare H s1 a b < emptyShare H s2 a b := by
  have e1 := total_add_empty_eq_one hH hs1 ha hb
  have e2 := total_add_empty_eq_one hH (show (0:Rat) < s2 by grind)
    ha hb
  have htot := totalCover_antitone_width hH hs1
    ha hb h
  grind

theorem width_identification {H a b : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) :
    (∀ s1 s2 : Rat, 0 < s1 → 0 < s2 →
      emptyShare H s1 a b = emptyShare H s2 a b
        → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → 0 < s2 →
          totalCover H s1 a b = totalCover H s2 a b
            → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → 0 < s2 →
          cover1 H s1 a b = cover1 H s2 a b
            → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 →
          cover1 H s2 a b < cover1 H s1 a b)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 →
          totalCover H s2 a b
            < totalCover H s1 a b)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 →
          emptyShare H s1 a b
            < emptyShare H s2 a b) := by
  exact ⟨fun s1 s2 hs1 hs2 h =>
      emptyShare_inj_width hH hs1 hs2 ha hb h,
    fun s1 s2 hs1 hs2 h =>
      totalCover_inj_width hH hs1 hs2 ha hb h,
    fun s1 s2 hs1 hs2 h =>
      cover1_inj_width hH hs1 hs2 ha hb h,
    fun s1 s2 hs1 h =>
      cover1_antitone_width hH hs1 ha hb h,
    fun s1 s2 hs1 h =>
      totalCover_antitone_width hH hs1 ha hb h,
    fun s1 s2 hs1 h =>
      emptyShare_mono_width hH hs1 ha hb h⟩

theorem totalCover_mono_scale {H1 H2 sigma a b : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (h : H1 < H2) :
    totalCover H1 sigma a b
      < totalCover H2 sigma a b := by
  unfold totalCover denom
  have hd1 := denom_pos hH1 hs ha hb
  have hd2 := denom_pos (show (0:Rat) < H2 by grind) hs ha hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd1 hd2]
  have h1 : 0 < sigma * (a + b) * (H2 - H1) :=
    Rat.mul_pos (Rat.mul_pos hs (by grind))
      (by grind)
  grind

theorem emptyShare_antitone_scale
    {H1 H2 sigma a b : Rat} (hH1 : 0 < H1)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (h : H1 < H2) :
    emptyShare H2 sigma a b
      < emptyShare H1 sigma a b := by
  have e1 := total_add_empty_eq_one hH1 hs ha hb
  have e2 := total_add_empty_eq_one (show (0:Rat) < H2 by grind) hs
    ha hb
  have htot := totalCover_mono_scale hH1 hs ha hb h
  grind

theorem cover1_mono_load {H sigma a1 a2 b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha1 : 0 < a1)
    (hb : 0 < b) (h : a1 < a2) :
    cover1 H sigma a1 b < cover1 H sigma a2 b := by
  unfold cover1 denom
  have hd1 := denom_pos hH hs ha1 hb
  have hd2 := denom_pos hH hs (show (0:Rat) < a2 by grind) hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd1 hd2]
  have h1 : 0 < H * (H + sigma) :=
    Rat.mul_pos hH (by grind)
  have h2 : 0 < H * (a2 - a1) * (H + sigma + H * b) :=
    Rat.mul_pos (Rat.mul_pos hH (by grind)) (by
      have h3 : 0 < H * b := Rat.mul_pos hH hb
      grind)
  grind

theorem cover2_antitone_load {H sigma a1 a2 b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha1 : 0 < a1)
    (hb : 0 < b) (h : a1 < a2) :
    cover2 H sigma a2 b < cover2 H sigma a1 b := by
  unfold cover2 denom
  have hd1 := denom_pos hH hs ha1 hb
  have hd2 := denom_pos hH hs (show (0:Rat) < a2 by grind) hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd2 hd1]
  have hpos : 0 < H * b := Rat.mul_pos hH hb
  have h1 : H * b * ((H + sigma) + H * (a1 + b))
      < H * b * ((H + sigma) + H * (a2 + b)) :=
    Rat.mul_lt_mul_of_pos_left (by
      have h2 : H * (a1 + b) < H * (a2 + b) :=
        Rat.mul_lt_mul_of_pos_left (by grind) hH
      grind) hpos
  grind

theorem totalCover_mono_load {H sigma a1 a2 b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha1 : 0 < a1)
    (hb : 0 < b) (h : a1 < a2) :
    totalCover H sigma a1 b
      < totalCover H sigma a2 b := by
  unfold totalCover denom
  have hd1 := denom_pos hH hs ha1 hb
  have hd2 := denom_pos hH hs (show (0:Rat) < a2 by grind) hb
  unfold denom at hd1 hd2
  rw [div_lt_div_of_pos hd1 hd2]
  have h1 : 0 < H * (a2 - a1) * (H + sigma) :=
    Rat.mul_pos (Rat.mul_pos hH (by grind))
      (by grind)
  grind

theorem emptyShare_antitone_load
    {H sigma a1 a2 b : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha1 : 0 < a1) (hb : 0 < b)
    (h : a1 < a2) :
    emptyShare H sigma a2 b
      < emptyShare H sigma a1 b := by
  have e1 := total_add_empty_eq_one hH hs ha1 hb
  have e2 := total_add_empty_eq_one hH hs (show (0:Rat) < a2 by grind)
    hb
  have htot := totalCover_mono_load hH hs ha1 hb h
  grind

theorem recWidth_mono_readout {H L e1 e2 : Rat}
    (hH : 0 < H) (hL : 0 < L) (_he1 : 0 < e1)
    (h : e1 < e2) (he2 : e2 < 1) :
    recWidth H L e1 < recWidth H L e2 := by
  unfold recWidth
  have h1 : e1 * L / (1 - e1) < e2 * L / (1 - e2) := by
    rw [div_lt_div_of_pos (by grind) (by grind)]
    have h2 : 0 < L * (e2 - e1) :=
      Rat.mul_pos hL (by grind)
    grind
  have h3 : H * (e1 * L / (1 - e1) - 1)
      < H * (e2 * L / (1 - e2) - 1) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hH
  grind

theorem monotonicity_exact {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    (∀ H2 : Rat, H < H2 →
      totalCover H sigma a b
        < totalCover H2 sigma a b)
      ∧ (∀ H2 : Rat, H < H2 →
          emptyShare H2 sigma a b
            < emptyShare H sigma a b)
      ∧ (∀ a2 : Rat, a < a2 →
          cover1 H sigma a b
            < cover1 H sigma a2 b)
      ∧ (∀ a2 : Rat, a < a2 →
          cover2 H sigma a2 b
            < cover2 H sigma a b)
      ∧ (∀ a2 : Rat, a < a2 →
          totalCover H sigma a b
            < totalCover H sigma a2 b)
      ∧ (∀ a2 : Rat, a < a2 →
          emptyShare H sigma a2 b
            < emptyShare H sigma a b) := by
  exact ⟨fun H2 h =>
      totalCover_mono_scale hH hs ha hb h,
    fun H2 h =>
      emptyShare_antitone_scale hH hs ha hb h,
    fun a2 h => cover1_mono_load hH hs ha hb h,
    fun a2 h => cover2_antitone_load hH hs ha hb h,
    fun a2 h => totalCover_mono_load hH hs ha hb h,
    fun a2 h =>
      emptyShare_antitone_load hH hs ha hb h⟩
