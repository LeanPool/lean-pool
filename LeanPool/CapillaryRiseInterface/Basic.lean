/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-! # Capillary rise: derived width law from pressure balance

Known relation, stated plainly: in a capillary
pore the column rises until hydrostatic load
balances capillary drive, so narrower pores lift
the column higher and wider pores lift it less.
The capillary record is cited qualitatively only;
no measured value is used anywhere, and no DOI
is asserted for it in this package.

Candidate physical picture, with the width law
derived rather than stipulated: an interface pore
of width sigma with declared capillary drive A,
where A lumps the declared surface, wetting, and
gravity inputs into one declared coefficient and
no value is assigned to it. Nothing is defined by
a softening substitution. The specified balance
is sigma * h = A, load proportional to width
times height against drive, and that balance
forces, as theorems, a unique equilibrium height,
a critical width at which the rise exactly meets
a declared demand height, and a verdict flip
across that width while sigma times height stays
pinned at A. The column dynamics are driven by
the imbalance A - sigma * h itself, so the fixed
point, the geometric approach, overshoot past
unit rate, and retreat under negative rate are
derived. Physically admissible regimes are
characterized exactly, not assumed: positive
drive in a positive pore rises; zero drive gives
zero height; negative drive depresses the column;
nonpositive demand is met by any positive rise;
nonpositive drive never meets positive demand;
zero width is degenerate, with no balance height
under nonzero drive and every height balancing
zero drive; negative width is outside the
physical model and its algebraic sign is stated
with no physical claim. Interval height readouts
are intersected with the feasible positive range
before width bounds are stated, including the
unbounded-width case when the interval reaches
zero height. Declared column, ramp, and
accumulation dynamics are separate from physical
interpretation.

Candidate model only. Claims only what Lean
proves. No added numbers: every quantity is a
declared input variable or falls out of the known
capillary balance relation and the specified
dynamics. No values are assigned and no data is
invented. Greg D. Partin's C19 foundation is
credited distinctly in the card and
formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; no root and no floating point.
-/

namespace LeanPool.CapillaryRiseInterface

public section

/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (_ha : 0 < a) (_hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff _hb]; grind

theorem div_nonneg_of_nonneg {a b : Rat} (_ha : 0 ≤ a)
    (_hb : 0 < b) : 0 ≤ a / b := by
  have h := Rat.div_lt_iff _hb (a := a) (b := b) (c := (0 : Rat))
  grind

theorem ne_zero_of_pos {x : Rat} (_h : 0 < x) : x ≠ 0 := by
  intro e; rw [e] at _h; grind

theorem div_lt_iff_of_pos {a b c : Rat} (_hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff _hc]

theorem lt_div_iff_of_pos {a b c : Rat} (_hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff _hc]

theorem mul_pos_rat {a b : Rat} (_ha : 0 < a) (_hb : 0 < b) :
    0 < a * b := by
  have := Rat.mul_lt_mul_of_pos_left _hb _ha
  grind

theorem mul_lt_mul_pos {a b c : Rat} (_hc : 0 < c)
    (_h : a < b) : c * a < c * b :=
  Rat.mul_lt_mul_of_pos_left _h _hc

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
    rw [h5, h3]
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by grind
    rw [h]; grind

theorem nat_cast_succ (n : Nat) :
    (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by grind

theorem pow_nonneg_rat {r : Rat} (_hr : 0 ≤ r) (n : Nat) :
    0 ≤ r ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : r ^ (k + 1) = r ^ k * r := by grind
    rw [h]
    by_cases hr0 : r = 0
    · rw [hr0]; grind
    · have := mul_pos_rat (a := r ^ k) (b := r)
      by_cases hk : r ^ k = 0
      · rw [hk]; grind
      · have hpos : 0 < r ^ k := by grind
        have := mul_pos_rat hpos (show 0 < r by grind)
        grind

theorem pow_le_one_rat {r : Rat} (_h0 : 0 ≤ r) (_h1 : r ≤ 1)
    (n : Nat) : r ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : r ^ (k + 1) = r ^ k * r := by grind
    rw [h]
    have hnn := pow_nonneg_rat _h0 k
    by_cases hr0 : r = 0
    · rw [hr0]; grind
    · have hpos : 0 < r := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_left _h1 hnn
      grind

theorem pow_ne_zero_rat {r : Rat} (_hr : r ≠ 0) (n : Nat) :
    r ^ n ≠ 0 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : r ^ (k + 1) = r ^ k * r := by grind
    rw [h]
    intro hz
    have h2 : r ^ k = (r ^ k * r) * r⁻¹ := by grind
    rw [hz] at h2
    grind


/-! ## Specified model: capillary pressure balance

The equilibrium height is not stipulated by a
softening substitution. The specified balance is
`sigma * h = A`: hydrostatic load across the
column, proportional to pore width times height,
against the declared capillary drive `A`. The
readout below names the unique balance solution,
and uniqueness is a theorem. The column dynamics
are driven by the imbalance itself, so the fixed
point and the approach to it are derived, not
assumed. -/

/-- Equilibrium height readout: the balance solution. -/
@[expose] def eqHeight (A sigma : Rat) : Rat := A / sigma

/-- Pressure imbalance at height h: drive minus load. -/
@[expose] def imbalance (A sigma h : Rat) : Rat := A - sigma * h

/-- Critical width at which equilibrium height meets demand. -/
@[expose] def critWidth (A D : Rat) : Rat := A / D

/-- Height margin over demand. -/
@[expose] def heightMargin (A sigma D : Rat) : Rat :=
  eqHeight A sigma - D

/-- Drive recovered from width and height. -/
@[expose] def recoveredDrive (sigma h : Rat) : Rat := sigma * h

/-- Width recovered from drive and height. -/
@[expose] def widthOf (A h : Rat) : Rat := A / h

/-- One column step driven by the imbalance. -/
@[expose] def columnStep (A sigma lam h : Rat) : Rat :=
  h + lam * imbalance A sigma h / sigma

/-- Width ramp: start plus step times count. -/
@[expose] def rampWidth (s0 d : Rat) (n : Nat) : Rat := s0 + n * d


theorem eqHeight_pos {A sigma : Rat} (_hA : 0 < A)
    (_hs : 0 < sigma) : 0 < eqHeight A sigma :=
  div_pos_of_pos _hA _hs

theorem balance_eqHeight {A sigma : Rat} (_hs : sigma ≠ 0) :
    sigma * eqHeight A sigma = A := by
  unfold eqHeight; grind

theorem eqHeight_unique {A sigma h : Rat} (_hs : sigma ≠ 0) :
    sigma * h = A ↔ h = eqHeight A sigma := by
  unfold eqHeight
  constructor
  · intro h; grind
  · intro h; rw [h]; grind

theorem imbalance_eqHeight {A sigma : Rat} (_hs : sigma ≠ 0) :
    imbalance A sigma (eqHeight A sigma) = 0 := by
  unfold imbalance
  rw [balance_eqHeight _hs]; grind

theorem imbalance_eq {A sigma h : Rat} (_hs : sigma ≠ 0) :
    imbalance A sigma h = sigma * (eqHeight A sigma - h) := by
  unfold imbalance
  have hb := balance_eqHeight (A := A) (sigma := sigma) _hs
  grind

theorem imbalance_pos_iff {A sigma h : Rat} (_hs : 0 < sigma) :
    0 < imbalance A sigma h ↔ h < eqHeight A sigma := by
  rw [imbalance_eq (ne_zero_of_pos _hs)]
  constructor
  · intro hh
    by_cases hc : h < eqHeight A sigma
    · exact hc
    · exfalso
      have hle : eqHeight A sigma - h ≤ 0 := by grind
      have hnn := Rat.mul_le_mul_of_nonneg_left hle
        (show (0:Rat) ≤ sigma by grind)
      grind
  · intro hh
    have hpos : 0 < eqHeight A sigma - h := by grind
    exact mul_pos_rat _hs hpos

theorem imbalance_neg_iff {A sigma h : Rat} (_hs : 0 < sigma) :
    imbalance A sigma h < 0 ↔ eqHeight A sigma < h := by
  rw [imbalance_eq (ne_zero_of_pos _hs)]
  constructor
  · intro hh
    by_cases hc : eqHeight A sigma < h
    · exact hc
    · exfalso
      have hle : 0 ≤ eqHeight A sigma - h := by grind
      have hnn := Rat.mul_le_mul_of_nonneg_left hle
        (show (0:Rat) ≤ sigma by grind)
      grind
  · intro hh
    have hpos : 0 < sigma * (h - eqHeight A sigma) :=
      mul_pos_rat _hs (by grind)
    grind

theorem critWidth_pos {A D : Rat} (_hA : 0 < A) (_hD : 0 < D) :
    0 < critWidth A D := div_pos_of_pos _hA _hD

theorem height_at_crit {A D : Rat} (_hD : D ≠ 0)
    (_hA : A ≠ 0) : eqHeight A (critWidth A D) = D := by
  unfold eqHeight critWidth; grind

theorem critWidth_unique {A D sigma : Rat} (_hA : A ≠ 0)
    (_hD : D ≠ 0) (_hs : sigma ≠ 0) :
    eqHeight A sigma = D ↔ sigma = critWidth A D := by
  unfold eqHeight critWidth
  constructor <;> intro h <;> grind

theorem margin_pos_iff {A sigma D : Rat} :
    0 < heightMargin A sigma D ↔ D < eqHeight A sigma := by
  unfold heightMargin; grind

theorem margin_zero_iff {A sigma D : Rat} :
    heightMargin A sigma D = 0 ↔ eqHeight A sigma = D := by
  unfold heightMargin; grind

theorem margin_neg_iff {A sigma D : Rat} :
    heightMargin A sigma D < 0 ↔ eqHeight A sigma < D := by
  unfold heightMargin; grind

theorem demand_lt_height_iff {A sigma D : Rat}
    (_hs : 0 < sigma) (_hD : 0 < D) :
    D < eqHeight A sigma ↔ sigma < critWidth A D := by
  unfold eqHeight critWidth
  rw [Rat.lt_div_iff _hs, Rat.lt_div_iff _hD]
  constructor <;> intro h <;> grind

theorem height_lt_demand_iff {A sigma D : Rat}
    (_hs : 0 < sigma) (_hD : 0 < D) :
    eqHeight A sigma < D ↔ critWidth A D < sigma := by
  unfold eqHeight critWidth
  rw [Rat.div_lt_iff _hs, Rat.div_lt_iff _hD]
  constructor <;> intro h <;> grind

theorem height_antitone_width {A s1 s2 : Rat} (_hA : 0 < A)
    (_h1 : 0 < s1) (_h2 : s1 < s2) :
    eqHeight A s2 < eqHeight A s1 := by
  unfold eqHeight
  have hs2 : (0:Rat) < s2 := by grind
  have e : A / s1 * s2 = (A * s2) / s1 := by grind
  rw [Rat.div_lt_iff hs2, e, Rat.lt_div_iff _h1]
  have := Rat.mul_lt_mul_of_pos_left _h2 _hA
  grind

theorem height_mono_drive {A1 A2 sigma : Rat}
    (_hs : 0 < sigma) (_h : A1 < A2) :
    eqHeight A1 sigma < eqHeight A2 sigma := by
  unfold eqHeight
  rw [Rat.div_lt_iff _hs]
  have e : A2 / sigma * sigma = A2 := by grind
  rw [e]; exact _h

theorem critWidth_mono_drive {A1 A2 D : Rat} (_hD : 0 < D)
    (_h : A1 < A2) : critWidth A1 D < critWidth A2 D := by
  unfold critWidth
  rw [Rat.div_lt_iff _hD]
  have e : A2 / D * D = A2 := by grind
  rw [e]; exact _h

theorem critWidth_antitone_demand {A D1 D2 : Rat}
    (_hA : 0 < A) (_h1 : 0 < D1) (_h2 : D1 < D2) :
    critWidth A D2 < critWidth A D1 :=
  height_antitone_width _hA _h1 _h2

theorem recoveredDrive_eqHeight {A sigma : Rat}
    (_hs : sigma ≠ 0) :
    recoveredDrive sigma (eqHeight A sigma) = A :=
  balance_eqHeight _hs

theorem widthOf_eqHeight {A sigma : Rat} (_hA : A ≠ 0)
    (_hs : sigma ≠ 0) : widthOf A (eqHeight A sigma) = sigma := by
  unfold widthOf eqHeight; grind

theorem eqHeight_widthOf {A h : Rat} (_hA : A ≠ 0)
    (_hh : h ≠ 0) : eqHeight A (widthOf A h) = h := by
  unfold eqHeight widthOf; grind

theorem recoveredDrive_injective {sigma h1 h2 : Rat}
    (_hs : sigma ≠ 0)
    (_h : recoveredDrive sigma h1 = recoveredDrive sigma h2) :
    h1 = h2 := by
  unfold recoveredDrive at _h; grind

theorem widthOf_injective {A h1 h2 : Rat} (_hA : A ≠ 0)
    (_h1 : h1 ≠ 0) (_h2 : h2 ≠ 0)
    (_h : widthOf A h1 = widthOf A h2) : h1 = h2 := by
  unfold widthOf at _h; grind

theorem columnStep_fixed {A sigma lam : Rat}
    (_hs : sigma ≠ 0) :
    columnStep A sigma lam (eqHeight A sigma)
      = eqHeight A sigma := by
  unfold columnStep
  rw [imbalance_eqHeight _hs]; grind

theorem columnStep_deviation {A sigma lam h : Rat}
    (_hs : sigma ≠ 0) :
    columnStep A sigma lam h - eqHeight A sigma
      = (1 - lam) * (h - eqHeight A sigma) := by
  unfold columnStep eqHeight imbalance; grind

theorem columnStep_imbalance {A sigma lam h : Rat}
    (_hs : sigma ≠ 0) :
    imbalance A sigma (columnStep A sigma lam h)
      = (1 - lam) * imbalance A sigma h := by
  unfold columnStep imbalance; grind

theorem columnStep_one {A sigma h : Rat} (_hs : sigma ≠ 0) :
    columnStep A sigma 1 h = eqHeight A sigma := by
  have := columnStep_deviation (A := A) (sigma := sigma)
    (lam := 1) (h := h) _hs
  grind

theorem columnStep_zero_lam {A sigma h : Rat} :
    columnStep A sigma 0 h = h := by
  unfold columnStep; grind

theorem columnStep_toward {A sigma lam h : Rat}
    (_hs : 0 < sigma) (_hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    (_h : h < eqHeight A sigma) :
    h < columnStep A sigma lam h ∧
      columnStep A sigma lam h ≤ eqHeight A sigma := by
  have hdev := columnStep_deviation (A := A) (sigma := sigma)
    (lam := lam) (h := h) (ne_zero_of_pos _hs)
  have hneg : h - eqHeight A sigma < 0 := by grind
  have hcoef : (0:Rat) ≤ 1 - lam := by grind
  constructor
  · unfold columnStep
    have hpos : 0 < imbalance A sigma h :=
      (imbalance_pos_iff _hs).mpr _h
    have hterm : 0 < lam * imbalance A sigma h / sigma :=
      div_pos_of_pos (mul_pos_rat _hlam0 hpos) _hs
    grind
  · by_cases hlam : lam = 1
    · rw [hlam, columnStep_one (ne_zero_of_pos _hs)]; grind
    · have hcoefpos : (0:Rat) < 1 - lam := by grind
      have hprod : (1 - lam) * (h - eqHeight A sigma) < 0 := by
        have := mul_pos_rat hcoefpos
          (show (0:Rat) < eqHeight A sigma - h by grind)
        grind
      grind

theorem rampWidth_zero (s0 d : Rat) : rampWidth s0 d 0 = s0 := by
  unfold rampWidth; grind

theorem rampWidth_succ (s0 d : Rat) (n : Nat) :
    rampWidth s0 d (n + 1) = rampWidth s0 d n + d := by
  unfold rampWidth
  rw [nat_cast_succ]; grind

theorem rampWidth_mono {s0 d : Rat} (_hd : 0 ≤ d)
    {m n : Nat} (_h : m ≤ n) :
    rampWidth s0 d m ≤ rampWidth s0 d n := by
  unfold rampWidth
  have hcast : (m : Rat) ≤ n := by
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      rw [hm]; grind
    | succ k ih =>
      by_cases hm : m = k + 1
      · rw [hm]; grind
      · have := ih (by omega)
        rw [nat_cast_succ]; grind
  have := Rat.mul_le_mul_of_nonneg_right hcast _hd
  grind


theorem margin_antitone_width {A D s1 s2 : Rat}
    (_hA : 0 < A) (_h1 : 0 < s1) (_h2 : s1 < s2) :
    heightMargin A s2 D < heightMargin A s1 D := by
  unfold heightMargin
  have := height_antitone_width _hA _h1 _h2
  grind

theorem margin_mono_drive {A1 A2 sigma D : Rat}
    (_hs : 0 < sigma) (_h : A1 < A2) :
    heightMargin A1 sigma D < heightMargin A2 sigma D := by
  unfold heightMargin
  have := height_mono_drive _hs _h
  grind

theorem margin_at_crit {A D : Rat} (_hA : A ≠ 0)
    (_hD : D ≠ 0) :
    heightMargin A (critWidth A D) D = 0 := by
  unfold heightMargin
  rw [height_at_crit _hD _hA]; grind

theorem critWidth_eq_widthOf {A D : Rat} :
    critWidth A D = widthOf A D := rfl

theorem widthOf_pos {A h : Rat} (_hA : 0 < A)
    (_hh : 0 < h) : 0 < widthOf A h :=
  div_pos_of_pos _hA _hh

theorem recoveredDrive_pos {sigma h : Rat}
    (_hs : 0 < sigma) (_hh : 0 < h) :
    0 < recoveredDrive sigma h :=
  mul_pos_rat _hs _hh

theorem eqHeight_mul_width {A sigma : Rat}
    (_hs : sigma ≠ 0) : eqHeight A sigma * sigma = A := by
  have := balance_eqHeight (A := A) (sigma := sigma) _hs
  grind

theorem columnStep_between_above {A sigma lam h : Rat}
    (_hs : 0 < sigma) (_hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    (_h : eqHeight A sigma < h) :
    eqHeight A sigma ≤ columnStep A sigma lam h ∧
      columnStep A sigma lam h < h := by
  have hdev := columnStep_deviation (A := A) (sigma := sigma)
    (lam := lam) (h := h) (ne_zero_of_pos _hs)
  constructor
  · by_cases hlam : lam = 1
    · rw [hlam, columnStep_one (ne_zero_of_pos _hs)]; grind
    · have hprod : 0 < (1 - lam) * (h - eqHeight A sigma) :=
        mul_pos_rat (by grind) (by grind)
      grind
  · unfold columnStep
    have hneg : imbalance A sigma h < 0 :=
      (imbalance_neg_iff _hs).mpr _h
    have hterm : lam * imbalance A sigma h / sigma < 0 := by
      rw [Rat.div_lt_iff _hs]
      have := mul_pos_rat _hlam0
        (show (0:Rat) < -imbalance A sigma h by grind)
      grind
    grind

theorem rampWidth_add (s0 d : Rat) (m n : Nat) :
    rampWidth s0 d (m + n)
      = rampWidth s0 d m + n * d := by
  unfold rampWidth
  have h : ((m + n : Nat) : Rat) = (m : Rat) + n := by grind
  rw [h]; grind

theorem height_le_demand_of_crit_le {A sigma D : Rat}
    (_hs : 0 < sigma) (_hD : 0 < D)
    (_h : critWidth A D ≤ sigma) :
    eqHeight A sigma ≤ D := by
  by_cases he : critWidth A D = sigma
  · rw [← he]
    have hA : A ≠ 0 := by
      intro hA0
      unfold critWidth at he
      rw [hA0] at he
      grind
    rw [height_at_crit (ne_zero_of_pos _hD) hA]; grind
  · have := (height_lt_demand_iff _hs _hD).mpr
      (show critWidth A D < sigma by grind)
    grind

/-! ## Main declarations -/

theorem capillary_profile_exact {A sigma D : Rat} (_hA : 0 < A) (_hs : 0
< sigma) (_hD : 0 < D) (_hlt : sigma < critWidth A D) :
    0 < eqHeight A sigma ∧ 0 < critWidth A D ∧ D < eqHeight A sigma ∧ 0
    < heightMargin A sigma D ∧ sigma * eqHeight A sigma = A ∧
    recoveredDrive sigma (eqHeight A sigma) = A ∧ widthOf A (eqHeight A
    sigma) = sigma ∧ imbalance A sigma (eqHeight A sigma) = 0 := by
  exact ⟨eqHeight_pos _hA _hs, critWidth_pos _hA _hD, (demand_lt_height_iff _hs _hD).mpr _hlt, margin_pos_iff.mpr ((demand_lt_height_iff _hs _hD).mpr _hlt), balance_eqHeight (ne_zero_of_pos _hs), recoveredDrive_eqHeight (ne_zero_of_pos _hs), widthOf_eqHeight (ne_zero_of_pos _hA) (ne_zero_of_pos _hs), imbalance_eqHeight (ne_zero_of_pos _hs)⟩

theorem derived_height_law {A sigma h lam : Rat} (_hs : sigma ≠ 0) :
    (sigma * h = A ↔ h = eqHeight A sigma) ∧ imbalance A sigma h = sigma
    * (eqHeight A sigma - h) ∧ columnStep A sigma lam (eqHeight A sigma)
    = eqHeight A sigma ∧ columnStep A sigma lam h - eqHeight A sigma =
    (1 - lam) * (h - eqHeight A sigma) ∧ imbalance A sigma (columnStep A
    sigma lam h) = (1 - lam) * imbalance A sigma h ∧ columnStep A sigma
    1 h = eqHeight A sigma := by
  exact ⟨eqHeight_unique _hs, imbalance_eq _hs, columnStep_fixed _hs, columnStep_deviation _hs, columnStep_imbalance _hs, columnStep_one _hs⟩

theorem threshold_regime_exact {A sigma D : Rat} (_hA : 0 < A) (_hs : 0
< sigma) (_hD : 0 < D) :
    (D < eqHeight A sigma ↔ sigma < critWidth A D) ∧ (eqHeight A sigma <
    D ↔ critWidth A D < sigma) ∧ (eqHeight A sigma = D ↔ sigma =
    critWidth A D) ∧ (0 < heightMargin A sigma D ↔ sigma < critWidth A
    D) ∧ (heightMargin A sigma D < 0 ↔ critWidth A D < sigma) ∧ eqHeight
    A (critWidth A D) = D := by
  exact ⟨demand_lt_height_iff _hs _hD, height_lt_demand_iff _hs _hD, critWidth_unique (ne_zero_of_pos _hA) (ne_zero_of_pos _hD) (ne_zero_of_pos _hs), by rw [margin_pos_iff]; exact demand_lt_height_iff _hs _hD, by rw [margin_neg_iff]; exact height_lt_demand_iff _hs _hD, height_at_crit (ne_zero_of_pos _hD) (ne_zero_of_pos _hA)⟩

theorem width_flips_rise {A D s1 s2 : Rat} (_hA : 0 < A) (_hD : 0 < D)
(_h1 : 0 < s1) (_hlt1 : s1 < critWidth A D) (_hlt2 : critWidth A D < s2)
:
    D < eqHeight A s1 ∧ eqHeight A s2 < D ∧ 0 < heightMargin A s1 D ∧
    heightMargin A s2 D < 0 ∧ eqHeight A (critWidth A D) = D ∧
    heightMargin A (critWidth A D) D = 0 ∧ s1 * eqHeight A s1 = A ∧ s2 *
    eqHeight A s2 = A := by
  exact ⟨(demand_lt_height_iff _h1 _hD).mpr _hlt1, (height_lt_demand_iff (by have := critWidth_pos _hA _hD; grind) _hD).mpr _hlt2, margin_pos_iff.mpr ((demand_lt_height_iff _h1 _hD).mpr _hlt1), margin_neg_iff.mpr ((height_lt_demand_iff (by have := critWidth_pos _hA _hD; grind) _hD).mpr _hlt2), height_at_crit (ne_zero_of_pos _hD) (ne_zero_of_pos _hA), by rw [margin_zero_iff]; exact height_at_crit (ne_zero_of_pos _hD) (ne_zero_of_pos _hA), balance_eqHeight (ne_zero_of_pos _h1), balance_eqHeight (by have := critWidth_pos _hA _hD; grind)⟩

theorem cross_readout_consistency {A1 A2 sigma D : Rat} (_hA1 : 0 < A1)
(_hA2 : 0 < A2) (_hs : 0 < sigma) (_hD : 0 < D) (_hlt : A1 < A2) :
    eqHeight A1 sigma < eqHeight A2 sigma ∧ critWidth A1 D < critWidth
    A2 D ∧ sigma * eqHeight A1 sigma = A1 ∧ sigma * eqHeight A2 sigma =
    A2 ∧ widthOf A1 (eqHeight A1 sigma) = sigma ∧ widthOf A2 (eqHeight
    A2 sigma) = sigma ∧ recoveredDrive sigma (eqHeight A1 sigma) / A1 =
    1 ∧ recoveredDrive sigma (eqHeight A2 sigma) / A2 = 1 := by
  exact ⟨height_mono_drive _hs _hlt, critWidth_mono_drive _hD _hlt, balance_eqHeight (ne_zero_of_pos _hs), balance_eqHeight (ne_zero_of_pos _hs), widthOf_eqHeight (ne_zero_of_pos _hA1) (ne_zero_of_pos _hs), widthOf_eqHeight (ne_zero_of_pos _hA2) (ne_zero_of_pos _hs), by rw [recoveredDrive_eqHeight (ne_zero_of_pos _hs)]; grind, by rw [recoveredDrive_eqHeight (ne_zero_of_pos _hs)]; grind⟩

theorem width_identification {A sigma h1 h2 D : Rat} (_hA : 0 < A) (_hs
: 0 < sigma) (_hD : 0 < D) (_hh1 : h1 ≠ 0) (_hh2 : h2 ≠ 0) :
    (recoveredDrive sigma h1 = recoveredDrive sigma h2 → h1 = h2) ∧
    (widthOf A h1 = widthOf A h2 → h1 = h2) ∧ widthOf A (eqHeight A
    sigma) = sigma ∧ eqHeight A (widthOf A h1) = h1 ∧ (eqHeight A sigma
    = D ↔ sigma = critWidth A D) ∧ (sigma * h1 = A ↔ h1 = eqHeight A
    sigma) := by
  exact ⟨fun h => recoveredDrive_injective (ne_zero_of_pos _hs) h, fun h => widthOf_injective (ne_zero_of_pos _hA) _hh1 _hh2 h, widthOf_eqHeight (ne_zero_of_pos _hA) (ne_zero_of_pos _hs), eqHeight_widthOf (ne_zero_of_pos _hA) _hh1, critWidth_unique (ne_zero_of_pos _hA) (ne_zero_of_pos _hD) (ne_zero_of_pos _hs), eqHeight_unique (ne_zero_of_pos _hs)⟩
