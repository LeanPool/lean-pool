/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Cherenkov threshold interface: profile

A speed fraction `beta` in `(0, 1)` in a medium of refractive index `n` emits
above `beta * n = 1`. The
[PDG](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-passage-particles-matter.pdf#page=33)
gives the cosine and Frank–Tamm factor in Section 34.7.1. The model softens the
index excess by `H / (H + sigma)`. Below and at the threshold the emitted factor
is zero and there is no radiation cone. The signed yield and algebraic cone
extend the optical formulas as diagnostics for the threshold. Interval
feasibility built in from the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Cherenkov
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; no root and no floating point.
-/

namespace LeanPool.CherenkovThresholdInterface

public section
/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_pos {a : Rat} (ha : 0 < a) :
    0 < a * a :=
  Rat.mul_pos ha ha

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

theorem one_div_pos {a : Rat} (ha : 0 < a) :
    0 < 1 / a :=
  div_pos_of_pos_of_pos (by grind) ha

theorem one_div_lt_one_div {a b : Rat} (ha : 0 < a)
    (h : a < b) : 1 / b < 1 / a := by
  rw [div_lt_div_of_pos (by grind : (0:Rat) < b) ha]
  grind

theorem one_div_le_one_div {a b : Rat} (ha : 0 < a)
    (h : a ≤ b) : 1 / b ≤ 1 / a := by
  rw [div_le_div_of_pos (by grind : (0:Rat) < b) ha]
  grind

theorem sq_lt_sq_of_pos_lt {a b : Rat} (ha : 0 < a)
    (h : a < b) : a * a < b * b := by
  have e1 : a * a < b * a :=
    Rat.mul_lt_mul_of_pos_right h ha
  have e2 : b * a < b * b :=
    Rat.mul_lt_mul_of_pos_left h (by grind)
  grind

theorem sq_le_sq_of_nonneg_le {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have e1 : a * a ≤ b * a :=
    Rat.mul_le_mul_of_nonneg_right h ha
  have e2 : b * a ≤ b * b :=
    Rat.mul_le_mul_of_nonneg_left h (by grind)
  grind

theorem cone_antitone_load {a b : Rat} (ha : 0 < a)
    (h : a < b) : 1 / (b * b) < 1 / (a * a) :=
  one_div_lt_one_div (sq_pos_of_pos ha)
    (sq_lt_sq_of_pos_lt ha h)

theorem sq_eq_of_pos_eq {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) (h : a * a = b * b) : a = b := by
  by_cases hc : a < b
  · have := sq_lt_sq_of_pos_lt ha hc
    grind
  · by_cases hc2 : b < a
    · have := sq_lt_sq_of_pos_lt hb hc2
      grind
    · grind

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

theorem nat_cast_le_of_le {m n : Nat} (h : m ≤ n) :
    (m : Rat) ≤ n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    rw [this]; grind
  | succ k ih =>
    by_cases hm : m ≤ k
    · have e1 := ih hm
      have e2 : (((k + 1 : Nat)) : Rat)
          = (k : Rat) + 1 := by simp
      rw [e2]; grind
    · have : m = k + 1 := by omega
      rw [this]; grind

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

/-! ## Candidate definitions -/

/-- Soft share: scale over scale plus width. The
sharp index excess is softened by this share. -/
@[expose] def soft (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Hesitance share: width over scale plus width. -/
@[expose] def hesitance (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Softened index excess: declared sharp excess
times the soft share. -/
@[expose] def excess (H sigma e : Rat) : Rat :=
  e * soft H sigma

/-- Refractive index of the candidate medium: one
plus the softened excess. -/
@[expose] def refIndex (H sigma e : Rat) : Rat :=
  1 + excess H sigma e

/-- Threshold speed: reciprocal index. Radiation
exactly above this beta, by the known relation. -/
@[expose] def thresh (H sigma e : Rat) : Rat :=
  1 / refIndex H sigma e

/-- Load: beta times index. Radiation exactly when
the load exceeds one, by the known relation. -/
@[expose] def load (H sigma e beta : Rat) : Rat :=
  beta * refIndex H sigma e

/-- Algebraic continuation of the squared cone cosine. It describes a physical
cone only above the emission threshold. -/
@[expose] def coneSq (H sigma e beta : Rat) : Rat :=
  1 / (load H sigma e beta * load H sigma e beta)

/-- Signed algebraic continuation of the Frank–Tamm yield factor. It is diagnostic
at or below the emission threshold. -/
@[expose] def yieldF (H sigma e beta : Rat) : Rat :=
  1 - coneSq H sigma e beta

/-- Emitted Frank–Tamm factor, set to zero at and below threshold. -/
@[expose] def emittedYield (H sigma e beta : Rat) : Rat :=
  if 1 < load H sigma e beta then yieldF H sigma e beta else 0

/-- Squared cosine of the radiation cone, defined only above the threshold. -/
@[expose] def emittedConeSq (H sigma e beta : Rat) : Option Rat :=
  if 1 < load H sigma e beta then some (coneSq H sigma e beta) else none

/-- Margin: load minus one. Positive exactly when
radiating. -/
@[expose] def margin (H sigma e beta : Rat) : Rat :=
  load H sigma e beta - 1

/-- Critical width: past it radiation is killed
entirely at the declared beta. -/
@[expose] def critWidth (H e beta : Rat) : Rat :=
  H * (e * beta / (1 - beta) - 1)

/-- Width recovered from a threshold readout t. -/
@[expose] def recWidth (H e t : Rat) : Rat :=
  H * (e * t / (1 - t) - 1)

/-- Width recovered from a load readout. -/
@[expose] def recWidthLoad (H e beta L : Rat) : Rat :=
  H * (e * beta / (L - beta) - 1)

/-- Sharp index: one plus declared excess, the
zero-width medium. -/
@[expose] def sharpIndex (e : Rat) : Rat :=
  1 + e

/-- Sharp threshold speed. -/
@[expose] def sharpThresh (e : Rat) : Rat :=
  1 / sharpIndex e

/-- Sharp load. -/
@[expose] def sharpLoad (e beta : Rat) : Rat :=
  beta * sharpIndex e

/-- Sharp cone readout. -/
@[expose] def sharpConeSq (e beta : Rat) : Rat :=
  1 / (sharpLoad e beta * sharpLoad e beta)

/-- Sharp yield factor. -/
@[expose] def sharpYield (e beta : Rat) : Rat :=
  1 - sharpConeSq e beta

/-- Sharp margin. -/
@[expose] def sharpMargin (e beta : Rat) : Rat :=
  sharpLoad e beta - 1

/-- Beta ramp toward one: start beta closing the
remaining gap by one declared step count share. -/
@[expose] def betaRamp (b0 : Rat) (n : Nat) : Rat :=
  1 - (1 - b0) / ((n : Rat) + 1)

/-- Width ramp: start plus one declared increment
per step. -/
@[expose] def widthRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d

/-- Algebraic affine speed ramp. Only samples in `(0, 1)` represent physical speeds. -/
@[expose] def betaLinRamp (b0 d : Rat) (n : Nat) :
    Rat :=
  b0 + n * d

/-- Algebraic sum of the margins along the affine speed ramp. -/
@[expose] def accumMarginLin (H sigma e b0 d : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => accumMarginLin H sigma e b0 d n
      + margin H sigma e (betaLinRamp b0 d n)

/-- Algebraic sum of the loads along the affine speed ramp. -/
@[expose] def accumLoadLin (H sigma e b0 d : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => accumLoadLin H sigma e b0 d n
      + load H sigma e (betaLinRamp b0 d n)

/-- Sum of the signed yield diagnostic at fixed width and speed. -/
@[expose] def accumYieldConst (H sigma e beta : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => accumYieldConst H sigma e beta n
      + yieldF H sigma e beta

/-- Accumulated emitted yield at fixed width and speed. -/
@[expose] def accumEmittedConst (H sigma e beta : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumEmittedConst H sigma e beta n + emittedYield H sigma e beta

/-- Accumulated emitted yield at fixed speed along the width ramp. -/
@[expose] def accumEmittedWidth (H e beta s0 d : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumEmittedWidth H e beta s0 d n + emittedYield H (widthRamp s0 d n) e beta

/-- Accumulated margin at fixed beta over steps. -/
@[expose] def accumMarginConst (H sigma e beta : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => accumMarginConst H sigma e beta n
      + margin H sigma e beta

theorem soft_def (H sigma : Rat) :
    soft H sigma = H / (H + sigma) := rfl

theorem hesitance_def (H sigma : Rat) :
    hesitance H sigma = sigma / (H + sigma) := rfl

theorem excess_def (H sigma e : Rat) :
    excess H sigma e = e * soft H sigma := rfl

theorem refIndex_def (H sigma e : Rat) :
    refIndex H sigma e = 1 + excess H sigma e := rfl

theorem thresh_def (H sigma e : Rat) :
    thresh H sigma e = 1 / refIndex H sigma e := rfl

theorem load_def (H sigma e beta : Rat) :
    load H sigma e beta
      = beta * refIndex H sigma e := rfl

theorem coneSq_def (H sigma e beta : Rat) :
    coneSq H sigma e beta
      = 1 / (load H sigma e beta
          * load H sigma e beta) := rfl

theorem yieldF_def (H sigma e beta : Rat) :
    yieldF H sigma e beta
      = 1 - coneSq H sigma e beta := rfl

theorem margin_def (H sigma e beta : Rat) :
    margin H sigma e beta
      = load H sigma e beta - 1 := rfl

theorem critWidth_def (H e beta : Rat) :
    critWidth H e beta
      = H * (e * beta / (1 - beta) - 1) := rfl

theorem recWidth_def (H e t : Rat) :
    recWidth H e t
      = H * (e * t / (1 - t) - 1) := rfl

theorem recWidthLoad_def (H e beta L : Rat) :
    recWidthLoad H e beta L
      = H * (e * beta / (L - beta) - 1) := rfl

theorem sharpIndex_def (e : Rat) :
    sharpIndex e = 1 + e := rfl

theorem sharpThresh_def (e : Rat) :
    sharpThresh e = 1 / sharpIndex e := rfl

theorem sharpLoad_def (e beta : Rat) :
    sharpLoad e beta = beta * sharpIndex e := rfl

theorem sharpConeSq_def (e beta : Rat) :
    sharpConeSq e beta
      = 1 / (sharpLoad e beta * sharpLoad e beta) := rfl

theorem sharpYield_def (e beta : Rat) :
    sharpYield e beta = 1 - sharpConeSq e beta := rfl

theorem sharpMargin_def (e beta : Rat) :
    sharpMargin e beta = sharpLoad e beta - 1 := rfl

theorem betaRamp_def (b0 : Rat) (n : Nat) :
    betaRamp b0 n
      = 1 - (1 - b0) / ((n : Rat) + 1) := rfl

theorem widthRamp_def (s0 d : Rat) (n : Nat) :
    widthRamp s0 d n = s0 + n * d := rfl

theorem betaLinRamp_def (b0 d : Rat) (n : Nat) :
    betaLinRamp b0 d n = b0 + n * d := rfl

theorem accumMarginLin_zero (H sigma e b0 d : Rat) :
    accumMarginLin H sigma e b0 d 0 = 0 := rfl

theorem accumMarginLin_succ (H sigma e b0 d : Rat)
    (n : Nat) :
    accumMarginLin H sigma e b0 d (n + 1)
      = accumMarginLin H sigma e b0 d n
        + margin H sigma e (betaLinRamp b0 d n) := rfl

theorem accumLoadLin_zero (H sigma e b0 d : Rat) :
    accumLoadLin H sigma e b0 d 0 = 0 := rfl

theorem accumLoadLin_succ (H sigma e b0 d : Rat)
    (n : Nat) :
    accumLoadLin H sigma e b0 d (n + 1)
      = accumLoadLin H sigma e b0 d n
        + load H sigma e (betaLinRamp b0 d n) := rfl

theorem accumYieldConst_zero (H sigma e beta : Rat) :
    accumYieldConst H sigma e beta 0 = 0 := rfl

theorem accumYieldConst_succ (H sigma e beta : Rat)
    (n : Nat) :
    accumYieldConst H sigma e beta (n + 1)
      = accumYieldConst H sigma e beta n
        + yieldF H sigma e beta := rfl

theorem accumMarginConst_zero (H sigma e beta : Rat) :
    accumMarginConst H sigma e beta 0 = 0 := rfl

theorem accumMarginConst_succ (H sigma e beta : Rat)
    (n : Nat) :
    accumMarginConst H sigma e beta (n + 1)
      = accumMarginConst H sigma e beta n
        + margin H sigma e beta := rfl

/-! ## Profile -/

theorem soft_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < soft H sigma := by
  unfold soft
  exact div_pos_of_pos_of_pos hH (by grind)

theorem soft_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soft H sigma ≤ 1 := by
  unfold soft
  rw [div_le_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soft H sigma < 1 := by
  unfold soft
  rw [div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem hesitance_nonneg {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 ≤ hesitance H sigma := by
  unfold hesitance
  exact div_nonneg_of_nonneg_of_pos hs (by grind)

theorem hesitance_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < hesitance H sigma := by
  unfold hesitance
  exact div_pos_of_pos_of_pos hs (by grind)

theorem hesitance_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : hesitance H sigma < 1 := by
  unfold hesitance
  rw [div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_add_hesitance {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    soft H sigma + hesitance H sigma = 1 := by
  unfold soft hesitance
  have h1 : H + sigma ≠ 0 := by grind
  grind

theorem hesitance_eq_one_sub_soft {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance H sigma = 1 - soft H sigma := by
  have h := soft_add_hesitance hH hs
  grind

theorem excess_pos {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    0 < excess H sigma e := by
  unfold excess
  exact Rat.mul_pos he (soft_pos hH hs)

theorem excess_le_e {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    excess H sigma e ≤ e := by
  unfold excess
  have h := soft_le_one hH hs
  have e1 : e * soft H sigma ≤ e * 1 :=
    Rat.mul_le_mul_of_nonneg_left h (by grind)
  grind

theorem excess_lt_e {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (he : 0 < e) :
    excess H sigma e < e := by
  unfold excess
  have h := soft_lt_one hH hs
  have e1 : e * soft H sigma < e * 1 :=
    Rat.mul_lt_mul_of_pos_left h he
  grind

theorem excess_eq {H sigma e : Rat} (_hH : 0 < H)
    (_hs : 0 ≤ sigma) :
    excess H sigma e = e * H / (H + sigma) := by
  unfold excess soft
  have h1 : H + sigma ≠ 0 := by grind
  grind

theorem refIndex_gt_one {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    1 < refIndex H sigma e := by
  unfold refIndex
  have h := excess_pos hH hs he
  grind

theorem refIndex_pos {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    0 < refIndex H sigma e := by
  have h := refIndex_gt_one hH hs he
  grind

theorem refIndex_le_sharp {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    refIndex H sigma e ≤ sharpIndex e := by
  unfold refIndex sharpIndex
  have h := excess_le_e hH hs he
  grind

theorem refIndex_lt_sharp {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e) :
    refIndex H sigma e < sharpIndex e := by
  unfold refIndex sharpIndex
  have h := excess_lt_e hH hs he
  grind

theorem refIndex_eq {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    refIndex H sigma e
      = (H + sigma + e * H) / (H + sigma) := by
  unfold refIndex excess soft
  have h1 : H + sigma ≠ 0 := by grind
  grind

theorem thresh_pos {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    0 < thresh H sigma e := by
  unfold thresh
  exact one_div_pos (refIndex_pos hH hs he)

theorem thresh_lt_one {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    thresh H sigma e < 1 := by
  unfold thresh
  rw [div_lt_iff_of_pos (refIndex_pos hH hs he)]
  have h := refIndex_gt_one hH hs he
  grind

theorem thresh_eq {H sigma e : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    thresh H sigma e
      = (H + sigma) / (H + sigma + e * H) := by
  rw [thresh_def, refIndex_eq hH hs]
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : H + sigma + e * H ≠ 0 := by
    have hp : 0 < e * H := Rat.mul_pos he hH
    grind
  grind

theorem sharpIndex_gt_one {e : Rat} (he : 0 < e) :
    1 < sharpIndex e := by
  unfold sharpIndex
  grind

theorem sharpIndex_pos {e : Rat} (he : 0 < e) :
    0 < sharpIndex e := by
  have h := sharpIndex_gt_one he
  grind

theorem sharpThresh_pos {e : Rat} (he : 0 < e) :
    0 < sharpThresh e := by
  unfold sharpThresh
  exact one_div_pos (sharpIndex_pos he)

theorem sharpThresh_lt_one {e : Rat} (he : 0 < e) :
    sharpThresh e < 1 := by
  unfold sharpThresh
  rw [div_lt_iff_of_pos (sharpIndex_pos he)]
  have h := sharpIndex_gt_one he
  grind

theorem sharpThresh_le_thresh {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    sharpThresh e ≤ thresh H sigma e := by
  unfold sharpThresh thresh
  exact one_div_le_one_div (refIndex_pos hH hs he)
    (refIndex_le_sharp hH hs he)

theorem sharpThresh_lt_thresh {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e) :
    sharpThresh e < thresh H sigma e := by
  unfold sharpThresh thresh
  exact one_div_lt_one_div (refIndex_pos hH (by grind) he)
    (refIndex_lt_sharp hH hs he)

theorem load_pos {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) (hb : 0 < beta) :
    0 < load H sigma e beta := by
  unfold load
  exact Rat.mul_pos hb (refIndex_pos hH hs he)

theorem beta_lt_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    beta < load H sigma e beta := by
  unfold load
  have h := refIndex_gt_one hH hs he
  have e1 : beta * 1 < beta * refIndex H sigma e :=
    Rat.mul_lt_mul_of_pos_left h hb
  grind

theorem load_le_sharpLoad {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    load H sigma e beta ≤ sharpLoad e beta := by
  unfold load sharpLoad
  exact Rat.mul_le_mul_of_nonneg_left
    (refIndex_le_sharp hH hs he) (by grind)

theorem load_lt_sharpLoad {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    load H sigma e beta < sharpLoad e beta := by
  unfold load sharpLoad
  exact Rat.mul_lt_mul_of_pos_left
    (refIndex_lt_sharp hH hs he) hb

theorem load_eq {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    load H sigma e beta
      = beta * (H + sigma + e * H) / (H + sigma) := by
  rw [load_def, refIndex_eq hH hs]
  have h1 : H + sigma ≠ 0 := by grind
  grind

theorem sharpLoad_pos {e beta : Rat} (he : 0 < e)
    (hb : 0 < beta) : 0 < sharpLoad e beta := by
  unfold sharpLoad
  exact Rat.mul_pos hb (sharpIndex_pos he)

theorem beta_lt_sharpLoad {e beta : Rat} (he : 0 < e)
    (hb : 0 < beta) : beta < sharpLoad e beta := by
  unfold sharpLoad
  have h := sharpIndex_gt_one he
  have e1 : beta * 1 < beta * sharpIndex e :=
    Rat.mul_lt_mul_of_pos_left h hb
  grind

theorem coneSq_pos {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    0 < coneSq H sigma e beta := by
  unfold coneSq
  exact one_div_pos
    (sq_pos_of_pos (load_pos hH hs he hb))

theorem sharpConeSq_pos {e beta : Rat} (he : 0 < e)
    (hb : 0 < beta) : 0 < sharpConeSq e beta := by
  unfold sharpConeSq
  exact one_div_pos
    (sq_pos_of_pos (sharpLoad_pos he hb))

theorem yieldF_lt_one {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta < 1 := by
  unfold yieldF
  have h := coneSq_pos hH hs he hb
  grind

theorem sharpYield_lt_one {e beta : Rat} (he : 0 < e)
    (hb : 0 < beta) : sharpYield e beta < 1 := by
  unfold sharpYield
  have h := sharpConeSq_pos he hb
  grind

theorem margin_lt_sharpMargin {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    margin H sigma e beta < sharpMargin e beta := by
  unfold margin sharpMargin
  have h := load_lt_sharpLoad hH hs he hb
  grind

theorem sharpConeSq_lt_coneSq {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    sharpConeSq e beta < coneSq H sigma e beta := by
  unfold sharpConeSq coneSq
  exact cone_antitone_load (load_pos hH (by grind) he hb)
    (load_lt_sharpLoad hH hs he hb)

theorem yieldF_lt_sharpYield {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta < sharpYield e beta := by
  unfold yieldF sharpYield
  have h := sharpConeSq_lt_coneSq hH hs he hb
  grind

/-! ## Threshold regime -/

theorem load_gt_one_iff_thresh_lt_beta
    {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) (_hb : 0 < beta) :
    1 < load H sigma e beta
      ↔ thresh H sigma e < beta := by
  unfold load thresh
  rw [div_lt_iff_of_pos (refIndex_pos hH hs he)]

theorem load_eq_one_iff_beta_eq_thresh
    {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) (_hb : 0 < beta) :
    load H sigma e beta = 1
      ↔ beta = thresh H sigma e := by
  unfold load thresh
  constructor
  · intro h
    have hne : refIndex H sigma e ≠ 0 := by
      have hp := refIndex_pos hH hs he
      grind
    have h2 := congrArg
      (fun x => x / refIndex H sigma e) h
    grind
  · intro h
    rw [h]
    have hne : refIndex H sigma e ≠ 0 := by
      have hp := refIndex_pos hH hs he
      grind
    grind

theorem load_lt_one_iff_beta_lt_thresh
    {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) (_hb : 0 < beta) :
    load H sigma e beta < 1
      ↔ beta < thresh H sigma e := by
  unfold load thresh
  rw [lt_div_iff_of_pos (refIndex_pos hH hs he)]

theorem margin_pos_iff_load {H sigma e beta : Rat} :
    0 < margin H sigma e beta
      ↔ 1 < load H sigma e beta := by
  unfold margin
  constructor <;> intro h <;> grind

theorem margin_eq_zero_iff_load
    {H sigma e beta : Rat} :
    margin H sigma e beta = 0
      ↔ load H sigma e beta = 1 := by
  unfold margin
  constructor <;> intro h <;> grind

theorem margin_neg_iff_load {H sigma e beta : Rat} :
    margin H sigma e beta < 0
      ↔ load H sigma e beta < 1 := by
  unfold margin
  constructor <;> intro h <;> grind

theorem yieldF_pos_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    0 < yieldF H sigma e beta
      ↔ 1 < load H sigma e beta := by
  have hl := load_pos hH hs he hb
  have key : coneSq H sigma e beta < 1
      ↔ 1 < load H sigma e beta := by
    unfold coneSq
    rw [div_lt_iff_of_pos (sq_pos_of_pos hl)]
    constructor
    · intro h
      by_cases hc : 1 < load H sigma e beta
      · exact hc
      · have hsq : load H sigma e beta
            * load H sigma e beta ≤ 1 := by
          have e1 := sq_le_sq_of_nonneg_le
            (a := load H sigma e beta) (b := 1)
            (by grind) (by grind)
          grind
        grind
    · intro h
      have e1 := sq_lt_sq_of_pos_lt
        (a := (1 : Rat)) (b := load H sigma e beta)
        (by grind) h
      grind
  unfold yieldF
  constructor
  · intro h
    exact key.mp (by grind)
  · intro h
    have hc := key.mpr h
    grind

theorem emitted_readouts_of_emission {H sigma e beta : Rat}
    (h : 1 < load H sigma e beta) :
    emittedYield H sigma e beta = yieldF H sigma e beta ∧
      emittedConeSq H sigma e beta = some (coneSq H sigma e beta) := by
  simp only [emittedYield, emittedConeSq, ite_eq_left h, and_self]

theorem emitted_readouts_of_dark {H sigma e beta : Rat}
    (h : load H sigma e beta ≤ 1) :
    emittedYield H sigma e beta = 0 ∧ emittedConeSq H sigma e beta = none := by
  have dark : ¬ 1 < load H sigma e beta := by grind
  simp only [emittedYield, emittedConeSq, ite_eq_right dark, and_self]

theorem emittedYield_pos_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) (hb : 0 < beta) :
    0 < emittedYield H sigma e beta ↔ 1 < load H sigma e beta := by
  by_cases emits : 1 < load H sigma e beta
  · rw [(emitted_readouts_of_emission emits).1]
    exact yieldF_pos_iff_load hH hs he hb
  · rw [(emitted_readouts_of_dark (by grind : load H sigma e beta ≤ 1)).1]
    grind

theorem emittedYield_nonneg {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) (hb : 0 < beta) :
    0 ≤ emittedYield H sigma e beta := by
  by_cases emits : 1 < load H sigma e beta
  · have positive := (emittedYield_pos_iff_load hH hs he hb).mpr emits
    grind
  · rw [(emitted_readouts_of_dark (by grind : load H sigma e beta ≤ 1)).1]
    grind

theorem yieldF_eq_zero_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta = 0
      ↔ load H sigma e beta = 1 := by
  unfold yieldF coneSq
  have hl := load_pos hH hs he hb
  constructor
  · intro h
    have hcone : 1 / (load H sigma e beta
        * load H sigma e beta) = 1 := by grind
    have hne : load H sigma e beta
        * load H sigma e beta ≠ 0 := by
      have hp := sq_pos_of_pos hl
      grind
    have h2 := congrArg
      (fun x => x * (load H sigma e beta
        * load H sigma e beta)) hcone
    rw [Rat.div_mul_cancel hne] at h2
    have hsq : load H sigma e beta
        * load H sigma e beta = 1 * 1 := by grind
    exact sq_eq_of_pos_eq hl (by grind) hsq
  · intro h
    rw [h]
    grind

theorem yieldF_neg_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta < 0
      ↔ load H sigma e beta < 1 := by
  have hp := yieldF_pos_iff_load hH hs he hb
  have hz := yieldF_eq_zero_iff_load hH hs he hb
  constructor <;> intro h <;> grind

theorem coneSq_lt_one_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    coneSq H sigma e beta < 1
      ↔ 1 < load H sigma e beta := by
  unfold coneSq
  have hl := load_pos hH hs he hb
  rw [div_lt_iff_of_pos (sq_pos_of_pos hl)]
  constructor
  · intro h
    by_cases hc : 1 < load H sigma e beta
    · exact hc
    · have hsq : load H sigma e beta
          * load H sigma e beta ≤ 1 := by
        have e1 := sq_le_sq_of_nonneg_le
          (a := load H sigma e beta) (b := 1)
          (by grind) (by grind)
        grind
      grind
  · intro h
    have e1 := sq_lt_sq_of_pos_lt
      (a := (1 : Rat)) (b := load H sigma e beta)
      (by grind) h
    grind

theorem coneSq_eq_one_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    coneSq H sigma e beta = 1
      ↔ load H sigma e beta = 1 := by
  have hy := yieldF_eq_zero_iff_load hH hs he hb
  unfold yieldF at hy
  constructor <;> intro h
  · exact hy.mp (by grind)
  · have := hy.mpr h
    grind

theorem one_lt_coneSq_iff_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    1 < coneSq H sigma e beta
      ↔ load H sigma e beta < 1 := by
  have h1 := coneSq_lt_one_iff_load hH hs he hb
  have h2 := coneSq_eq_one_iff_load hH hs he hb
  constructor <;> intro h <;> grind

theorem sigma_lt_critWidth_iff_load
    {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    sigma < critWidth H e beta
      ↔ 1 < load H sigma e beta := by
  rw [load_eq hH (by grind), critWidth_def]
  rw [lt_div_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have key : H * (e * beta / (1 - beta) - 1)
      = (H * e * beta - H * (1 - beta)) / (1 - beta) := by
    have h2 : (1 : Rat) - beta ≠ 0 := by grind
    grind
  rw [key,
    lt_div_iff_of_pos (by grind : (0:Rat) < 1 - beta)]
  have hpos : 0 < e * beta * H :=
    Rat.mul_pos (Rat.mul_pos he hb) hH
  constructor <;> intro h <;> grind

theorem sigma_eq_critWidth_iff_load
    {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    sigma = critWidth H e beta
      ↔ load H sigma e beta = 1 := by
  have hlt := sigma_lt_critWidth_iff_load hH hs he hb hb1
  have hgt : critWidth H e beta < sigma
      ↔ load H sigma e beta < 1 := by
    rw [load_eq hH (by grind), critWidth_def]
    rw [div_lt_iff_of_pos
      (by grind : (0:Rat) < H + sigma)]
    have key : H * (e * beta / (1 - beta) - 1)
        = (H * e * beta - H * (1 - beta))
          / (1 - beta) := by
      have h2 : (1 : Rat) - beta ≠ 0 := by grind
      grind
    rw [key,
      div_lt_iff_of_pos (by grind : (0:Rat) < 1 - beta)]
    have hpos : 0 < e * beta * H :=
      Rat.mul_pos (Rat.mul_pos he hb) hH
    constructor <;> intro h <;> grind
  constructor <;> intro h <;> grind

theorem critWidth_lt_sigma_iff_load
    {H sigma e beta : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    critWidth H e beta < sigma
      ↔ load H sigma e beta < 1 := by
  have hlt := sigma_lt_critWidth_iff_load hH hs he hb hb1
  have heq := sigma_eq_critWidth_iff_load hH hs he hb hb1
  constructor <;> intro h <;> grind

theorem critWidth_pos_iff_sharpLoad {H e beta : Rat}
    (hH : 0 < H) (_he : 0 < e) (_hb : 0 < beta)
    (hb1 : beta < 1) :
    0 < critWidth H e beta ↔ 1 < sharpLoad e beta := by
  unfold critWidth sharpLoad sharpIndex
  rw [show (0 : Rat) < H * (e * beta / (1 - beta) - 1)
      ↔ 0 < e * beta / (1 - beta) - 1 from by
    constructor
    · intro h
      by_cases hc : 0 < e * beta / (1 - beta) - 1
      · exact hc
      · have e1 : H * (e * beta / (1 - beta) - 1) ≤ 0 :=
          by
            have := Rat.mul_le_mul_of_nonneg_left
              (a := e * beta / (1 - beta) - 1) (b := 0)
              (c := H) (by grind) (by grind)
            grind
        grind
    · intro h
      exact Rat.mul_pos hH h]
  rw [show (0 : Rat) < e * beta / (1 - beta) - 1
      ↔ 1 < e * beta / (1 - beta) from by
    constructor <;> intro h <;> grind]
  rw [lt_div_iff_of_pos (by grind : (0:Rat) < 1 - beta)]
  constructor <;> intro h <;> grind

theorem critWidth_eq_zero_iff_sharpLoad
    {H e beta : Rat} (hH : 0 < H) (he : 0 < e)
    (hb : 0 < beta) (hb1 : beta < 1) :
    critWidth H e beta = 0 ↔ sharpLoad e beta = 1 := by
  have hp := critWidth_pos_iff_sharpLoad hH he hb hb1
  have hn : critWidth H e beta < 0
      ↔ sharpLoad e beta < 1 := by
    unfold critWidth sharpLoad sharpIndex
    have key : H * (e * beta / (1 - beta) - 1)
        = H * (beta * (1 + e) - 1) / (1 - beta) := by
      have h2 : (1 : Rat) - beta ≠ 0 := by grind
      grind
    rw [key, div_lt_iff_of_pos
      (by grind : (0:Rat) < 1 - beta)]
    constructor
    · intro h
      by_cases hc : beta * (1 + e) < 1
      · exact hc
      · have e1 : 0 ≤ H * (beta * (1 + e) - 1) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
    · intro h
      have e1 : H * (beta * (1 + e) - 1) < H * 0 :=
        Rat.mul_lt_mul_of_pos_left (by grind) hH
      grind
  constructor <;> intro h <;> grind

theorem critWidth_neg_iff_sharpLoad {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    critWidth H e beta < 0 ↔ sharpLoad e beta < 1 := by
  have hp := critWidth_pos_iff_sharpLoad hH he hb hb1
  have hz := critWidth_eq_zero_iff_sharpLoad hH he hb hb1
  constructor <;> intro h <;> grind

theorem sharpLoad_gt_one_iff {e beta : Rat}
    (he : 0 < e) (_hb : 0 < beta) :
    1 < sharpLoad e beta ↔ sharpThresh e < beta := by
  unfold sharpLoad sharpThresh
  rw [div_lt_iff_of_pos (sharpIndex_pos he)]

/-! ## Cone and yield -/

theorem coneSq_add_yieldF {H sigma e beta : Rat} :
    coneSq H sigma e beta + yieldF H sigma e beta
      = 1 := by
  unfold yieldF
  grind

theorem sharpConeSq_add_sharpYield {e beta : Rat} :
    sharpConeSq e beta + sharpYield e beta = 1 := by
  unfold sharpYield
  grind

theorem coneSq_mul_load_sq {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    coneSq H sigma e beta
        * (load H sigma e beta
          * load H sigma e beta) = 1 := by
  unfold coneSq
  have hne : load H sigma e beta
      * load H sigma e beta ≠ 0 := by
    have hp := sq_pos_of_pos (load_pos hH hs he hb)
    grind
  grind

theorem yieldF_eq_factor {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta
      = margin H sigma e beta
        * (load H sigma e beta + 1)
        / (load H sigma e beta
          * load H sigma e beta) := by
  unfold yieldF coneSq margin
  have hne : load H sigma e beta ≠ 0 := by
    have hp := load_pos hH hs he hb
    grind
  grind

theorem yieldF_eq_load_form {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta
      = (load H sigma e beta * load H sigma e beta - 1)
        / (load H sigma e beta
          * load H sigma e beta) := by
  unfold yieldF coneSq
  have hne : load H sigma e beta ≠ 0 := by
    have hp := load_pos hH hs he hb
    grind
  grind

theorem coneSq_eq_thresh_form {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    coneSq H sigma e beta
      = thresh H sigma e * thresh H sigma e
        / (beta * beta) := by
  unfold coneSq load thresh
  have h1 : refIndex H sigma e ≠ 0 := by
    have hp := refIndex_pos hH hs he
    grind
  have h2 : beta ≠ 0 := by grind
  grind

theorem margin_eq_form {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    margin H sigma e beta
      = (beta * (H + sigma + e * H) - (H + sigma))
        / (H + sigma) := by
  rw [margin_def, load_eq hH hs]
  have h1 : H + sigma ≠ 0 := by grind
  grind

/-! ## Cross readout -/

theorem recWidth_thresh {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e) :
    recWidth H e (thresh H sigma e) = sigma := by
  unfold recWidth thresh refIndex excess soft
  have hsoft : 0 < H / (H + sigma) :=
    div_pos_of_pos_of_pos hH (by grind)
  have hex : 0 < e * (H / (H + sigma)) :=
    Rat.mul_pos he hsoft
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : (1 : Rat) + e * (H / (H + sigma)) ≠ 0 := by
    grind
  have h3 : (1 : Rat)
      - 1 / (1 + e * (H / (H + sigma))) ≠ 0 := by
    have hlt : 1 / (1 + e * (H / (H + sigma))) < 1 := by
      rw [div_lt_iff_of_pos (by grind :
        (0:Rat) < 1 + e * (H / (H + sigma)))]
      grind
    grind
  grind

theorem recWidthLoad_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    recWidthLoad H e beta (load H sigma e beta)
      = sigma := by
  unfold recWidthLoad load refIndex excess soft
  have hsoft : 0 < H / (H + sigma) :=
    div_pos_of_pos_of_pos hH (by grind)
  have hex : 0 < e * (H / (H + sigma)) :=
    Rat.mul_pos he hsoft
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : beta * (1 + e * (H / (H + sigma))) - beta
      ≠ 0 := by
    have hp : 0 < beta * (e * (H / (H + sigma))) :=
      Rat.mul_pos hb hex
    grind
  grind

theorem thresh_recWidth {H e t : Rat} (hH : 0 < H)
    (he : 0 < e) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    thresh H (recWidth H e t) e = t := by
  unfold thresh refIndex excess soft recWidth
  have h1 : (1 : Rat) - t ≠ 0 := by grind
  have h2 : H + H * (e * t / (1 - t) - 1) ≠ 0 := by
    have heq : H + H * (e * t / (1 - t) - 1)
        = H * e * t / (1 - t) := by grind
    rw [heq]
    have hnum : H * e * t ≠ 0 :=
      mul_ne_zero_of_ne
        (mul_ne_zero_of_ne (by grind) (by grind)) ht0
    intro hzero
    have h3 := congrArg (fun x => x * (1 - t)) hzero
    rw [Rat.div_mul_cancel h1] at h3
    grind
  have h3 : (1 : Rat)
      + e * (H / (H + H * (e * t / (1 - t) - 1)))
      ≠ 0 := by
    have heq : (1 : Rat)
        + e * (H / (H + H * (e * t / (1 - t) - 1)))
        = 1 / t := by grind
    rw [heq]
    intro hzero
    have h4 := congrArg (fun x => x * t) hzero
    rw [Rat.div_mul_cancel ht0] at h4
    grind
  grind

theorem load_recWidthLoad {H e beta L : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hL : L ≠ beta) :
    load H (recWidthLoad H e beta L) e beta = L := by
  unfold load refIndex excess soft recWidthLoad
  have h1 : L - beta ≠ 0 := by grind
  have h2 : H + H * (e * beta / (L - beta) - 1) ≠ 0 := by
    have heq : H + H * (e * beta / (L - beta) - 1)
        = H * e * beta / (L - beta) := by grind
    rw [heq]
    have hnum : H * e * beta ≠ 0 :=
      mul_ne_zero_of_ne
        (mul_ne_zero_of_ne (by grind) (by grind))
        (by grind)
    intro hzero
    have h3 := congrArg (fun x => x * (L - beta)) hzero
    rw [Rat.div_mul_cancel h1] at h3
    grind
  grind

theorem thresh_eq_beta_div_load {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    thresh H sigma e
      = beta / load H sigma e beta := by
  unfold thresh load
  have h1 : refIndex H sigma e ≠ 0 := by
    have hp := refIndex_pos hH hs he
    grind
  have h2 : beta ≠ 0 := by grind
  grind

theorem load_eq_beta_div_thresh {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (_hb : 0 < beta) :
    load H sigma e beta
      = beta / thresh H sigma e := by
  unfold load thresh
  have h1 : refIndex H sigma e ≠ 0 := by
    have hp := refIndex_pos hH hs he
    grind
  grind

theorem load_mul_thresh {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    load H sigma e beta * thresh H sigma e = beta := by
  unfold load thresh
  have h1 : refIndex H sigma e ≠ 0 := by
    have hp := refIndex_pos hH hs he
    grind
  grind

theorem excess_eq_load_div_beta {H sigma e beta : Rat}
    (_hH : 0 < H) (_hs : 0 ≤ sigma) (_he : 0 < e)
    (hb : 0 < beta) :
    excess H sigma e
      = load H sigma e beta / beta - 1 := by
  unfold load refIndex
  have h2 : beta ≠ 0 := by grind
  grind

theorem excess_eq_thresh_form {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    excess H sigma e
      = (1 - thresh H sigma e) / thresh H sigma e := by
  unfold thresh refIndex
  have h1 : refIndex H sigma e ≠ 0 := by
    have hp := refIndex_pos hH hs he
    grind
  have h2 : (1 : Rat) / refIndex H sigma e ≠ 0 := by
    intro hzero
    have h3 := congrArg
      (fun x => x * refIndex H sigma e) hzero
    rw [Rat.div_mul_cancel h1] at h3
    grind
  have h1' : (1 : Rat) + excess H sigma e ≠ 0 := h1
  have h2' : (1 : Rat)
      / (1 + excess H sigma e) ≠ 0 := h2
  grind

theorem refIndex_eq_one_div_thresh {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    refIndex H sigma e = 1 / thresh H sigma e := by
  unfold thresh
  have h1 : refIndex H sigma e ≠ 0 := by
    have hp := refIndex_pos hH hs he
    grind
  have h2 : (1 : Rat) / refIndex H sigma e ≠ 0 := by
    intro hzero
    have h3 := congrArg
      (fun x => x * refIndex H sigma e) hzero
    rw [Rat.div_mul_cancel h1] at h3
    grind
  grind

theorem soft_eq_excess_div_e {H sigma e : Rat}
    (he : 0 < e) :
    soft H sigma = excess H sigma e / e := by
  unfold excess
  have h2 : e ≠ 0 := by grind
  grind

theorem sigma_eq_hesitance_form {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    sigma = H * hesitance H sigma / soft H sigma := by
  unfold hesitance soft
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : H / (H + sigma) ≠ 0 := by
    have hp : 0 < H / (H + sigma) :=
      div_pos_of_pos_of_pos hH (by grind)
    grind
  grind

theorem recWidth_eq_recWidthLoad {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    recWidth H e (thresh H sigma e)
      = recWidthLoad H e beta (load H sigma e beta) := by
  rw [recWidth_thresh hH hs he,
    recWidthLoad_load hH hs he hb]

theorem recWidth_mono_t {H e t1 t2 : Rat}
    (hH : 0 < H) (he : 0 < e) (h : t1 < t2)
    (ht2 : t2 < 1) :
    recWidth H e t1 < recWidth H e t2 := by
  unfold recWidth
  have key : e * t2 / (1 - t2) - e * t1 / (1 - t1)
      = e * (t2 - t1) / ((1 - t1) * (1 - t2)) := by
    have h1 : (1 : Rat) - t1 ≠ 0 := by grind
    have h2 : (1 : Rat) - t2 ≠ 0 := by grind
    grind
  have hpos : 0 < e * (t2 - t1)
      / ((1 - t1) * (1 - t2)) :=
    div_pos_of_pos_of_pos
      (Rat.mul_pos he (by grind))
      (Rat.mul_pos (by grind) (by grind))
  have hdiff : 0 < (e * t2 / (1 - t2) - 1)
      - (e * t1 / (1 - t1) - 1) := by grind
  have e1 : H * (e * t1 / (1 - t1) - 1)
      < H * (e * t2 / (1 - t2) - 1) := by
    have := Rat.mul_lt_mul_of_pos_left
      (a := e * t1 / (1 - t1) - 1)
      (b := e * t2 / (1 - t2) - 1) (c := H)
      (by grind) hH
    exact this
  exact e1

theorem recWidth_le_of_le_t {H e t1 t2 : Rat}
    (hH : 0 < H) (he : 0 < e) (h : t1 ≤ t2)
    (ht2 : t2 < 1) :
    recWidth H e t1 ≤ recWidth H e t2 := by
  by_cases heq : t1 = t2
  · rw [heq]; grind
  · have hlt := recWidth_mono_t hH he
      (show t1 < t2 by grind) ht2
    grind

theorem recWidthLoad_antitone_L {H e beta L1 L2 : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (h : L1 < L2) (hL1 : beta < L1) :
    recWidthLoad H e beta L2
      < recWidthLoad H e beta L1 := by
  unfold recWidthLoad
  have key : e * beta / (L1 - beta)
      - e * beta / (L2 - beta)
      = e * beta * (L2 - L1)
        / ((L1 - beta) * (L2 - beta)) := by
    have h1 : L1 - beta ≠ 0 := by grind
    have h2 : L2 - beta ≠ 0 := by grind
    grind
  have hpos : 0 < e * beta * (L2 - L1)
      / ((L1 - beta) * (L2 - beta)) :=
    div_pos_of_pos_of_pos
      (Rat.mul_pos (Rat.mul_pos he hb) (by grind))
      (Rat.mul_pos (by grind) (by grind))
  have e1 : H * (e * beta / (L2 - beta) - 1)
      < H * (e * beta / (L1 - beta) - 1) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hH
  exact e1

/-! ## Monotonicity in width -/

theorem soft_antitone_sigma {H s1 s2 : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (h : s1 < s2) :
    soft H s2 < soft H s1 := by
  unfold soft
  rw [div_lt_div_of_pos (by grind : (0:Rat) < H + s2)
    (by grind : (0:Rat) < H + s1)]
  have e1 : H * (H + s1) < H * (H + s2) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hH
  grind

theorem hesitance_mono_sigma {H s1 s2 : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (h : s1 < s2) :
    hesitance H s1 < hesitance H s2 := by
  have e1 := soft_antitone_sigma hH hs1 h
  have e2 : soft H s1 + hesitance H s1 = 1 :=
    soft_add_hesitance hH (by grind)
  have e3 : soft H s2 + hesitance H s2 = 1 :=
    soft_add_hesitance hH (by grind)
  grind

theorem excess_antitone_sigma {H s1 s2 e : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (h : s1 < s2) :
    excess H s2 e < excess H s1 e := by
  unfold excess
  exact Rat.mul_lt_mul_of_pos_left
    (soft_antitone_sigma hH hs1 h) he

theorem refIndex_antitone_sigma {H s1 s2 e : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (h : s1 < s2) :
    refIndex H s2 e < refIndex H s1 e := by
  unfold refIndex
  have e1 := excess_antitone_sigma hH hs1 he h
  grind

theorem thresh_mono_sigma {H s1 s2 e : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (h : s1 < s2) :
    thresh H s1 e < thresh H s2 e := by
  unfold thresh
  exact one_div_lt_one_div
    (refIndex_pos hH (by grind) he)
    (refIndex_antitone_sigma hH hs1 he h)

theorem load_antitone_sigma {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 < s2) :
    load H s2 e beta < load H s1 e beta := by
  unfold load
  exact Rat.mul_lt_mul_of_pos_left
    (refIndex_antitone_sigma hH hs1 he h) hb

theorem coneSq_mono_sigma {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 < s2) :
    coneSq H s1 e beta < coneSq H s2 e beta := by
  unfold coneSq
  exact cone_antitone_load
    (load_pos hH (by grind) he hb)
    (load_antitone_sigma hH hs1 he hb h)

theorem yieldF_antitone_sigma {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 < s2) :
    yieldF H s2 e beta < yieldF H s1 e beta := by
  unfold yieldF
  have e1 := coneSq_mono_sigma hH hs1 he hb h
  grind

theorem margin_antitone_sigma {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 < s2) :
    margin H s2 e beta < margin H s1 e beta := by
  unfold margin
  have e1 := load_antitone_sigma hH hs1 he hb h
  grind

/-! ## Identification -/

theorem sigma_eq_of_thresh_eq {H s1 s2 e : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e)
    (h : thresh H s1 e = thresh H s2 e) : s1 = s2 := by
  have e1 := recWidth_thresh hH hs1 he
  have e2 := recWidth_thresh hH hs2 he
  rw [h] at e1
  grind

theorem sigma_eq_of_load_eq {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e) (hb : 0 < beta)
    (h : load H s1 e beta = load H s2 e beta) :
    s1 = s2 := by
  have e1 := recWidthLoad_load hH hs1 he hb
  have e2 := recWidthLoad_load hH hs2 he hb
  rw [h] at e1
  grind

theorem sigma_eq_of_coneSq_eq {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e) (hb : 0 < beta)
    (h : coneSq H s1 e beta = coneSq H s2 e beta) :
    s1 = s2 := by
  have hl1 : 0 < load H s1 e beta :=
    load_pos hH (by grind) he hb
  have hl2 : 0 < load H s2 e beta :=
    load_pos hH (by grind) he hb
  unfold coneSq at h
  have hne1 : load H s1 e beta * load H s1 e beta
      ≠ 0 := by
    have hp := sq_pos_of_pos hl1
    grind
  have hne2 : load H s2 e beta * load H s2 e beta
      ≠ 0 := by
    have hp := sq_pos_of_pos hl2
    grind
  have hsq : load H s1 e beta * load H s1 e beta
      = load H s2 e beta * load H s2 e beta := by
    have h2 := congrArg (fun x => x⁻¹) h
    grind
  have hload : load H s1 e beta = load H s2 e beta :=
    sq_eq_of_pos_eq hl1 hl2 hsq
  exact sigma_eq_of_load_eq hH hs1 hs2 he hb hload

theorem sigma_eq_of_yieldF_eq {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e) (hb : 0 < beta)
    (h : yieldF H s1 e beta = yieldF H s2 e beta) :
    s1 = s2 := by
  unfold yieldF at h
  exact sigma_eq_of_coneSq_eq hH hs1 hs2 he hb
    (by grind)

/-- A strictly positive emitted yield identifies width at fixed scale, excess and speed. -/
theorem sigma_eq_of_emittedYield_eq {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e) (hb : 0 < beta)
    (observed : 0 < emittedYield H s1 e beta)
    (same : emittedYield H s1 e beta = emittedYield H s2 e beta) :
    s1 = s2 := by
  have other := observed
  rw [same] at other
  have emitsFirst := (emittedYield_pos_iff_load hH (by grind : 0 ≤ s1) he hb).mp observed
  have emitsSecond := (emittedYield_pos_iff_load hH (by grind : 0 ≤ s2) he hb).mp other
  rw [(emitted_readouts_of_emission emitsFirst).1, (emitted_readouts_of_emission emitsSecond).1]
    at same
  exact sigma_eq_of_yieldF_eq hH hs1 hs2 he hb same

theorem sigma_eq_of_refIndex_eq {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e) (hb : 0 < beta)
    (h : refIndex H s1 e = refIndex H s2 e) :
    s1 = s2 := by
  apply sigma_eq_of_load_eq hH hs1 hs2 he hb
  unfold load
  rw [h]

theorem sigma_eq_of_margin_eq {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (he : 0 < e) (hb : 0 < beta)
    (h : margin H s1 e beta = margin H s2 e beta) :
    s1 = s2 := by
  apply sigma_eq_of_load_eq hH hs1 hs2 he hb
  unfold margin at h
  grind

/-! ## Monotonicity in scale, excess, beta -/

theorem soft_mono_H {H1 H2 sigma : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (h : H1 < H2) :
    soft H1 sigma < soft H2 sigma := by
  unfold soft
  rw [div_lt_div_of_pos (by grind : (0:Rat) < H1 + sigma)
    (by grind : (0:Rat) < H2 + sigma)]
  have e1 : H1 * sigma < H2 * sigma :=
    Rat.mul_lt_mul_of_pos_right h hs
  have hexp1 : H1 * (H2 + sigma)
      = H1 * H2 + H1 * sigma := by grind
  have hexp2 : H2 * (H1 + sigma)
      = H2 * H1 + H2 * sigma := by grind
  have hcomm : H1 * H2 = H2 * H1 := Rat.mul_comm H1 H2
  rw [hexp1, hexp2, hcomm]
  grind

theorem hesitance_antitone_H {H1 H2 sigma : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (h : H1 < H2) :
    hesitance H2 sigma < hesitance H1 sigma := by
  have e1 := soft_mono_H hH1 hs h
  have e2 : soft H1 sigma + hesitance H1 sigma = 1 :=
    soft_add_hesitance hH1 (by grind)
  have e3 : soft H2 sigma + hesitance H2 sigma = 1 :=
    soft_add_hesitance (by grind) (by grind)
  grind

theorem excess_mono_H {H1 H2 sigma e : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (he : 0 < e)
    (h : H1 < H2) :
    excess H1 sigma e < excess H2 sigma e := by
  unfold excess
  exact Rat.mul_lt_mul_of_pos_left
    (soft_mono_H hH1 hs h) he

theorem refIndex_mono_H {H1 H2 sigma e : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (he : 0 < e)
    (h : H1 < H2) :
    refIndex H1 sigma e < refIndex H2 sigma e := by
  unfold refIndex
  have e1 := excess_mono_H hH1 hs he h
  grind

theorem thresh_antitone_H {H1 H2 sigma e : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (he : 0 < e)
    (h : H1 < H2) :
    thresh H2 sigma e < thresh H1 sigma e := by
  unfold thresh
  exact one_div_lt_one_div
    (refIndex_pos hH1 (by grind) he)
    (refIndex_mono_H hH1 hs he h)

theorem load_mono_H {H1 H2 sigma e beta : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) (h : H1 < H2) :
    load H1 sigma e beta < load H2 sigma e beta := by
  unfold load
  exact Rat.mul_lt_mul_of_pos_left
    (refIndex_mono_H hH1 hs he h) hb

theorem coneSq_antitone_H {H1 H2 sigma e beta : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) (h : H1 < H2) :
    coneSq H2 sigma e beta < coneSq H1 sigma e beta := by
  unfold coneSq
  exact cone_antitone_load
    (load_pos hH1 (by grind) he hb)
    (load_mono_H hH1 hs he hb h)

theorem yieldF_mono_H {H1 H2 sigma e beta : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) (h : H1 < H2) :
    yieldF H1 sigma e beta < yieldF H2 sigma e beta := by
  unfold yieldF
  have e1 := coneSq_antitone_H hH1 hs he hb h
  grind

theorem excess_mono_e {H sigma e1 e2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : e1 < e2) :
    excess H sigma e1 < excess H sigma e2 := by
  unfold excess
  exact Rat.mul_lt_mul_of_pos_right h (soft_pos hH hs)

theorem refIndex_mono_e {H sigma e1 e2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : e1 < e2) :
    refIndex H sigma e1 < refIndex H sigma e2 := by
  unfold refIndex
  have e1 := excess_mono_e hH hs h
  grind

theorem thresh_antitone_e {H sigma e1 e2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he1 : 0 < e1)
    (h : e1 < e2) :
    thresh H sigma e2 < thresh H sigma e1 := by
  unfold thresh
  exact one_div_lt_one_div
    (refIndex_pos hH hs he1)
    (refIndex_mono_e hH hs h)

theorem load_mono_e {H sigma e1 e2 beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hb : 0 < beta)
    (h : e1 < e2) :
    load H sigma e1 beta < load H sigma e2 beta := by
  unfold load
  exact Rat.mul_lt_mul_of_pos_left
    (refIndex_mono_e hH hs h) hb

theorem yieldF_mono_e {H sigma e1 e2 beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he1 : 0 < e1)
    (hb : 0 < beta) (h : e1 < e2) :
    yieldF H sigma e1 beta < yieldF H sigma e2 beta := by
  unfold yieldF coneSq
  have e1 := cone_antitone_load
    (load_pos hH hs he1 hb)
    (load_mono_e hH hs hb h)
  grind

theorem load_mono_beta {H sigma e b1 b2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (h : b1 < b2) :
    load H sigma e b1 < load H sigma e b2 := by
  unfold load
  exact Rat.mul_lt_mul_of_pos_right h
    (refIndex_pos hH hs he)

theorem coneSq_antitone_beta {H sigma e b1 b2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb1 : 0 < b1) (h : b1 < b2) :
    coneSq H sigma e b2 < coneSq H sigma e b1 := by
  unfold coneSq
  exact cone_antitone_load (load_pos hH hs he hb1)
    (load_mono_beta hH hs he h)

theorem yieldF_mono_beta {H sigma e b1 b2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb1 : 0 < b1) (h : b1 < b2) :
    yieldF H sigma e b1 < yieldF H sigma e b2 := by
  unfold yieldF
  have e1 := coneSq_antitone_beta hH hs he hb1 h
  grind

theorem margin_mono_beta {H sigma e b1 b2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (h : b1 < b2) :
    margin H sigma e b1 < margin H sigma e b2 := by
  unfold margin
  have e1 := load_mono_beta hH hs he h
  grind

theorem critWidth_mono_H {H1 H2 e beta : Rat}
    (h : H1 < H2) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) (hsharp : 1 < sharpLoad e beta) :
    critWidth H1 e beta < critWidth H2 e beta := by
  unfold critWidth
  have hpos : 0 < e * beta / (1 - beta) - 1 := by
    have hH1 : (0 : Rat) < 1 := by grind
    have hp := (critWidth_pos_iff_sharpLoad hH1 he hb
      hb1).mpr hsharp
    unfold critWidth at hp
    grind
  exact Rat.mul_lt_mul_of_pos_right h hpos


/-! ## Main results -/

theorem profile_exact {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    0 < soft H sigma
    ∧ soft H sigma < 1
    ∧ 0 < hesitance H sigma
    ∧ hesitance H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ 0 < excess H sigma e
    ∧ excess H sigma e < e
    ∧ 1 < refIndex H sigma e
    ∧ refIndex H sigma e < sharpIndex e
    ∧ 0 < thresh H sigma e
    ∧ thresh H sigma e < 1
    ∧ sharpThresh e < thresh H sigma e
    ∧ 0 < load H sigma e beta
    ∧ beta < load H sigma e beta
    ∧ load H sigma e beta < sharpLoad e beta
    ∧ load H sigma e beta < refIndex H sigma e
    ∧ 0 < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < 1
    ∧ yieldF H sigma e beta < sharpYield e beta
    ∧ margin H sigma e beta < sharpMargin e beta := by
  refine ⟨soft_pos hH (by grind), soft_lt_one hH hs,
    hesitance_pos hH hs, hesitance_lt_one hH (by grind),
    soft_add_hesitance hH (by grind),
    excess_pos hH (by grind) he, excess_lt_e hH hs he,
    refIndex_gt_one hH (by grind) he,
    refIndex_lt_sharp hH hs he,
    thresh_pos hH (by grind) he,
    thresh_lt_one hH (by grind) he,
    sharpThresh_lt_thresh hH hs he,
    load_pos hH (by grind) he hb,
    beta_lt_load hH (by grind) he hb,
    load_lt_sharpLoad hH hs he hb, ?_,
    coneSq_pos hH (by grind) he hb,
    yieldF_lt_one hH (by grind) he hb,
    yieldF_lt_sharpYield hH hs he hb,
    margin_lt_sharpMargin hH hs he hb⟩
  unfold load
  have hi : 0 < refIndex H sigma e :=
    refIndex_pos hH (by grind) he
  have e1 : beta * refIndex H sigma e
      < 1 * refIndex H sigma e :=
    Rat.mul_lt_mul_of_pos_right hb1 hi
  grind

theorem threshold_regime_exact {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    (1 < load H sigma e beta ↔ thresh H sigma e < beta)
    ∧ (load H sigma e beta = 1 ↔ beta = thresh H sigma e)
    ∧ (load H sigma e beta < 1 ↔ beta < thresh H sigma e)
    ∧ (0 < margin H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ (0 < yieldF H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ (coneSq H sigma e beta < 1 ↔ 1 < load H sigma e beta)
    ∧ (sigma < critWidth H e beta ↔ 1 < load H sigma e beta)
    ∧ (sigma = critWidth H e beta ↔ load H sigma e beta = 1)
    ∧ (critWidth H e beta < sigma ↔ load H sigma e beta < 1)
    ∧ (0 < critWidth H e beta ↔ 1 < sharpLoad e beta)
    ∧ (critWidth H e beta = 0 ↔ sharpLoad e beta = 1)
    ∧ (critWidth H e beta < 0 ↔ sharpLoad e beta < 1) := by
  exact ⟨load_gt_one_iff_thresh_lt_beta hH (by grind) he hb,
    load_eq_one_iff_beta_eq_thresh hH (by grind) he hb,
    load_lt_one_iff_beta_lt_thresh hH (by grind) he hb,
    margin_pos_iff_load,
    yieldF_pos_iff_load hH (by grind) he hb,
    coneSq_lt_one_iff_load hH (by grind) he hb,
    sigma_lt_critWidth_iff_load hH hs he hb hb1,
    sigma_eq_critWidth_iff_load hH hs he hb hb1,
    critWidth_lt_sigma_iff_load hH hs he hb hb1,
    critWidth_pos_iff_sharpLoad hH he hb hb1,
    critWidth_eq_zero_iff_sharpLoad hH he hb hb1,
    critWidth_neg_iff_sharpLoad hH he hb hb1⟩

theorem width_elimination_exact {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta) :
    refIndex H sigma e = 1 + excess H sigma e
    ∧ thresh H sigma e = (H + sigma) / (H + sigma + e * H)
    ∧ load H sigma e beta = beta * (H + sigma + e * H) / (H + sigma)
    ∧ excess H sigma e = e * H / (H + sigma)
    ∧ coneSq H sigma e beta + yieldF H sigma e beta = 1
    ∧ coneSq H sigma e beta * (load H sigma e beta * load H sigma e
      beta) = 1
    ∧ yieldF H sigma e beta = margin H sigma e beta * (load H sigma e
      beta + 1) / (load H sigma e beta * load H sigma e beta)
    ∧ load H sigma e beta * thresh H sigma e = beta
    ∧ excess H sigma e = (1 - thresh H sigma e) / thresh H sigma e
    ∧ refIndex H sigma e = 1 / thresh H sigma e
    ∧ soft H sigma = excess H sigma e / e
    ∧ sigma = H * hesitance H sigma / soft H sigma
    ∧ margin H sigma e beta = (beta * (H + sigma + e * H) - (H + sigma))
      / (H + sigma)
    ∧ coneSq H sigma e beta = thresh H sigma e * thresh H sigma e /
      (beta * beta) := by
  exact ⟨rfl, thresh_eq hH (by grind) he,
    load_eq hH (by grind), excess_eq hH (by grind),
    coneSq_add_yieldF,
    coneSq_mul_load_sq hH (by grind) he hb,
    yieldF_eq_factor hH (by grind) he hb,
    load_mul_thresh hH (by grind) he,
    excess_eq_thresh_form hH (by grind) he,
    refIndex_eq_one_div_thresh hH (by grind) he,
    soft_eq_excess_div_e he,
    sigma_eq_hesitance_form hH (by grind),
    margin_eq_form hH (by grind),
    coneSq_eq_thresh_form hH (by grind) he hb⟩

theorem cone_yield_exact {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta) :
    coneSq H sigma e beta + yieldF H sigma e beta = 1
    ∧ 0 < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < 1
    ∧ (0 < yieldF H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ (yieldF H sigma e beta = 0 ↔ load H sigma e beta = 1)
    ∧ (yieldF H sigma e beta < 0 ↔ load H sigma e beta < 1)
    ∧ (coneSq H sigma e beta < 1 ↔ 1 < load H sigma e beta)
    ∧ (coneSq H sigma e beta = 1 ↔ load H sigma e beta = 1)
    ∧ (1 < coneSq H sigma e beta ↔ load H sigma e beta < 1)
    ∧ sharpConeSq e beta < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < sharpYield e beta
    ∧ yieldF H sigma e beta = (load H sigma e beta * load H sigma e beta
      - 1) / (load H sigma e beta * load H sigma e beta)
    ∧ sharpConeSq e beta + sharpYield e beta = 1
    ∧ 0 ≤ emittedYield H sigma e beta
    ∧ (load H sigma e beta ≤ 1 →
      emittedYield H sigma e beta = 0 ∧ emittedConeSq H sigma e beta = none)
    ∧ (1 < load H sigma e beta → emittedYield H sigma e beta = yieldF H sigma e beta ∧
      emittedConeSq H sigma e beta = some (coneSq H sigma e beta)) := by
  exact ⟨coneSq_add_yieldF,
    coneSq_pos hH (by grind) he hb,
    yieldF_lt_one hH (by grind) he hb,
    yieldF_pos_iff_load hH (by grind) he hb,
    yieldF_eq_zero_iff_load hH (by grind) he hb,
    yieldF_neg_iff_load hH (by grind) he hb,
    coneSq_lt_one_iff_load hH (by grind) he hb,
    coneSq_eq_one_iff_load hH (by grind) he hb,
    one_lt_coneSq_iff_load hH (by grind) he hb,
    sharpConeSq_lt_coneSq hH hs he hb,
    yieldF_lt_sharpYield hH hs he hb,
    yieldF_eq_load_form hH (by grind) he hb,
    sharpConeSq_add_sharpYield,
    emittedYield_nonneg hH (by grind) he hb,
    emitted_readouts_of_dark,
    emitted_readouts_of_emission⟩

theorem cross_readout_consistency {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta) :
    recWidth H e (thresh H sigma e) = sigma
    ∧ recWidthLoad H e beta (load H sigma e beta) = sigma
    ∧ recWidth H e (thresh H sigma e) = recWidthLoad H e beta (load H
      sigma e beta)
    ∧ thresh H sigma e = beta / load H sigma e beta
    ∧ load H sigma e beta = beta / thresh H sigma e
    ∧ excess H sigma e = load H sigma e beta / beta - 1
    ∧ coneSq H sigma e beta = thresh H sigma e * thresh H sigma e /
      (beta * beta)
    ∧ thresh H (recWidth H e (thresh H sigma e)) e = thresh H sigma e
    ∧ load H (recWidthLoad H e beta (load H sigma e beta)) e beta = load
      H sigma e beta := by
  refine ⟨recWidth_thresh hH hs he,
    recWidthLoad_load hH hs he hb,
    recWidth_eq_recWidthLoad hH hs he hb,
    thresh_eq_beta_div_load hH (by grind) he hb,
    load_eq_beta_div_thresh hH (by grind) he hb,
    excess_eq_load_div_beta hH (by grind) he hb,
    coneSq_eq_thresh_form hH (by grind) he hb, ?_, ?_⟩
  · have hp0 : thresh H sigma e ≠ 0 := by
      have hp : 0 < thresh H sigma e :=
        thresh_pos hH (by grind) he
      grind
    have hp1 : thresh H sigma e ≠ 1 := by
      have hp : thresh H sigma e < 1 :=
        thresh_lt_one hH (by grind) he
      grind
    exact thresh_recWidth hH he hp0 hp1
  · have hne : load H sigma e beta ≠ beta := by
      have hp : beta < load H sigma e beta :=
        beta_lt_load hH (by grind) he hb
      grind
    exact load_recWidthLoad hH he hb hne

theorem width_identification {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1)
    (hs2 : 0 < s2) (he : 0 < e)
    (hb : 0 < beta) :
    (thresh H s1 e = thresh H s2 e → s1 = s2)
    ∧ (load H s1 e beta = load H s2 e beta → s1 = s2)
    ∧ (coneSq H s1 e beta = coneSq H s2 e beta → s1 = s2)
    ∧ (yieldF H s1 e beta = yieldF H s2 e beta → s1 = s2)
    ∧ (refIndex H s1 e = refIndex H s2 e → s1 = s2)
    ∧ (margin H s1 e beta = margin H s2 e beta → s1 = s2)
    ∧ (s1 < s2 → thresh H s1 e < thresh H s2 e)
    ∧ (s1 < s2 → load H s2 e beta < load H s1 e beta)
    ∧ (s1 < s2 → coneSq H s1 e beta < coneSq H s2 e beta)
    ∧ (s1 < s2 → yieldF H s2 e beta < yieldF H s1 e beta)
    ∧ (s1 < s2 → margin H s2 e beta < margin H s1 e beta)
    ∧ (0 < emittedYield H s1 e beta →
      emittedYield H s1 e beta = emittedYield H s2 e beta → s1 = s2) := by
  exact ⟨fun h => sigma_eq_of_thresh_eq hH hs1 hs2 he h,
    fun h => sigma_eq_of_load_eq hH hs1 hs2 he hb h,
    fun h => sigma_eq_of_coneSq_eq hH hs1 hs2 he hb h,
    fun h => sigma_eq_of_yieldF_eq hH hs1 hs2 he hb h,
    fun h => sigma_eq_of_refIndex_eq hH hs1 hs2 he hb h,
    fun h => sigma_eq_of_margin_eq hH hs1 hs2 he hb h,
    fun h => thresh_mono_sigma hH hs1 he h,
    fun h => load_antitone_sigma hH hs1 he hb h,
    fun h => coneSq_mono_sigma hH hs1 he hb h,
    fun h => yieldF_antitone_sigma hH hs1 he hb h,
    fun h => margin_antitone_sigma hH hs1 he hb h,
    sigma_eq_of_emittedYield_eq hH hs1 hs2 he hb⟩

theorem monotonicity_exact {H1 H2 sigma e beta : Rat}
    (hH1 : 0 < H1) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta)
    (h : H1 < H2) :
    soft H1 sigma < soft H2 sigma
    ∧ hesitance H2 sigma < hesitance H1 sigma
    ∧ excess H1 sigma e < excess H2 sigma e
    ∧ refIndex H1 sigma e < refIndex H2 sigma e
    ∧ thresh H2 sigma e < thresh H1 sigma e
    ∧ load H1 sigma e beta < load H2 sigma e beta
    ∧ coneSq H2 sigma e beta < coneSq H1 sigma e beta
    ∧ yieldF H1 sigma e beta < yieldF H2 sigma e beta
    ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 → thresh H1 s1 e < thresh H1 s2
      e)
    ∧ (∀ b1 b2 : Rat, 0 < b1 → b1 < b2 → yieldF H1 sigma e b1 < yieldF
      H1 sigma e b2)
    ∧ (∀ t1 t2 : Rat, t1 < t2 → t2 < 1 → recWidth H1 e t1 < recWidth H1
      e t2)
    ∧ (∀ e1 e2 : Rat, 0 < e1 → e1 < e2 → thresh H1 sigma e2 < thresh H1
      sigma e1) := by
  exact ⟨soft_mono_H hH1 hs h,
    hesitance_antitone_H hH1 hs h,
    excess_mono_H hH1 hs he h,
    refIndex_mono_H hH1 hs he h,
    thresh_antitone_H hH1 hs he h,
    load_mono_H hH1 hs he hb h,
    coneSq_antitone_H hH1 hs he hb h,
    yieldF_mono_H hH1 hs he hb h,
    fun s1 s2 hs1 hlt => thresh_mono_sigma hH1 hs1 he hlt,
    fun b1 b2 hb1 hlt =>
      yieldF_mono_beta hH1 (by grind) he hb1 hlt,
    fun t1 t2 hlt ht2 => recWidth_mono_t hH1 he hlt ht2,
    fun e1 e2 he1 hlt =>
      thresh_antitone_e hH1 (by grind) he1 hlt⟩

