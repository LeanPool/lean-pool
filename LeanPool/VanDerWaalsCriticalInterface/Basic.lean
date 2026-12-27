/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # The width-dependent van der Waals critical point

The model adds a nonnegative width `σ` to the excluded volume `b` in the
classical van der Waals equation. Increasing width increases the critical
volume and decreases the critical pressure and temperature. At fixed positive
temperature and gas constant and fixed volume above the excluded volume,
ordinary pressure increases with width.

For a temperature below the zero-width critical temperature, the positive
width `8 * a / (27 * R * T) - b` takes the model from subcritical temperature
through equality to supercritical temperature. The crossing width is
nonnegative exactly when the declared temperature is at most the zero-width
critical temperature, and it is zero at equality. The reduced isotherm has a
positive-slope part precisely on the subcritical side. These are statements
about the rational equation of state. Equilibrium coexistence would require a
separate phase-equilibrium calculation, such as Maxwell's construction.

The classical equation and its reduced form are described in Daniel Arovas,
*Thermodynamics and Statistical Mechanics*, §7.1. The reduced equation and the
three-eighths invariant retain their classical form under the shift.
-/

namespace LeanPool.VanDerWaalsCriticalInterface

public section
/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem ne_zero_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := by
  intro e; rw [e] at h; grind

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := Rat.lt_div_iff hc

theorem div_lt_iff_of_pos {a b c : Rat} (hb : 0 < b) :
    a / b < c ↔ a < c * b := Rat.div_lt_iff hb

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff hc (a := b) (b := a)
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff hc (a := b) (b := c) (c := a)
  grind

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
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

theorem sq_pos_of_pos {x : Rat} (hx : 0 < x) : 0 < x ^ 2 := by
  have h := Rat.mul_pos hx hx
  grind

theorem sq_le_sq_of_nonneg {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h hx
  have h2 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0:Rat) ≤ y)
  grind

theorem sq_lt_sq_of_nonneg {x y : Rat} (hx : 0 ≤ x) (h : x < y) :
    x ^ 2 < y ^ 2 := by
  have hy : 0 < y := by grind
  have h1 := Rat.mul_lt_mul_of_pos_right h hy
  have h2 : x * x ≤ x * y := by
    apply Rat.mul_le_mul_of_nonneg_left _ hx
    grind
  grind

/-! ## Candidate definitions -/

/-- Effective excluded volume: sharp b plus width. -/
@[expose] def effB (b sigma : Rat) : Rat := b + sigma
/-- Critical volume at width sigma. -/
@[expose] def critV (b sigma : Rat) : Rat := 3 * (b + sigma)
/-- Critical pressure at width sigma. -/
@[expose] def critP (a b sigma : Rat) : Rat :=
  a / (27 * (b + sigma) ^ 2)
/-- Critical temperature at width sigma. -/
@[expose] def critT (a b R sigma : Rat) : Rat :=
  8 * a / (27 * R * (b + sigma))
/-- Sharp critical volume. -/
@[expose] def sharpV (b : Rat) : Rat := critV b 0
/-- Sharp critical pressure. -/
@[expose] def sharpP (a b : Rat) : Rat := critP a b 0
/-- Sharp critical temperature. -/
@[expose] def sharpT (a b R : Rat) : Rat := critT a b R 0
/-- Pressure at declared temperature and volume. -/
@[expose] def pressure (a b R T V sigma : Rat) : Rat :=
  R * T / (V - (b + sigma)) - a / V ^ 2
/-- Width recovered from a critical-volume readout. -/
@[expose] def recSigmaV (b v : Rat) : Rat := v / 3 - b
/-- Width recovered from a critical-temperature readout. -/
@[expose] def recSigmaT (a b R t : Rat) : Rat :=
  8 * a / (27 * R * t) - b
/-- Algebraic width at which the declared temperature equals the critical temperature. -/
@[expose] def critSigma (a b R T : Rat) : Rat := recSigmaT a b R T
/-- Critical temperature minus the declared temperature. -/
@[expose] def margin (a b R T sigma : Rat) : Rat :=
  critT a b R sigma - T
/-- Reduced volume. -/
@[expose] def redV (b V sigma : Rat) : Rat := V / critV b sigma
/-- Reduced temperature. -/
@[expose] def redT (a b R T sigma : Rat) : Rat :=
  T / critT a b R sigma
/-- Reduced pressure. -/
@[expose] def redP (a b R T V sigma : Rat) : Rat :=
  pressure a b R T V sigma / critP a b sigma
/-- Universal reduced pressure from reduced variables. -/
@[expose] def redLaw (Tr Vr : Rat) : Rat :=
  8 * Tr / (3 * Vr - 1) - 3 / Vr ^ 2
/-- Slope of the reduced isotherm. -/
@[expose] def redSlope (Tr Vr : Rat) : Rat :=
  -24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3
/-- Spinodal bound: slope positive exactly below it. -/
@[expose] def spinBound (Vr : Rat) : Rat :=
  (3 * Vr - 1) ^ 2 / (4 * Vr ^ 3)

theorem effB_pos {b sigma : Rat} (hb : 0 < b) (hs : 0 ≤ sigma) :
    0 < effB b sigma := by unfold effB; grind

theorem critV_pos {b sigma : Rat} (hb : 0 < b) (hs : 0 ≤ sigma) :
    0 < critV b sigma := by unfold critV; grind

theorem critP_pos {a b sigma : Rat} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ sigma) : 0 < critP a b sigma := by
  unfold critP
  apply div_pos_of_pos ha
  have h1 : 0 < (b + sigma) ^ 2 := sq_pos_of_pos (by grind)
  grind

theorem critT_pos {a b R sigma : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hs : 0 ≤ sigma) : 0 < critT a b R sigma := by
  unfold critT
  apply div_pos_of_pos (by grind)
  have h1 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
  grind

theorem sharpV_eq {b : Rat} : sharpV b = 3 * b := by
  unfold sharpV critV; grind

theorem sharpP_eq {a b : Rat} : sharpP a b = a / (27 * b ^ 2) := by
  unfold sharpP critP; grind

theorem sharpT_eq {a b R : Rat} :
    sharpT a b R = 8 * a / (27 * R * b) := by
  unfold sharpT critT; grind

theorem critV_zero {b : Rat} : critV b 0 = sharpV b := rfl
theorem critP_zero {a b : Rat} : critP a b 0 = sharpP a b := rfl
theorem critT_zero {a b R : Rat} :
    critT a b R 0 = sharpT a b R := rfl

theorem sharpV_le_critV {b sigma : Rat} (hs : 0 ≤ sigma) :
    sharpV b ≤ critV b sigma := by
  unfold sharpV critV; grind

theorem sharpV_lt_critV {b sigma : Rat} (hs : 0 < sigma) :
    sharpV b < critV b sigma := by
  unfold sharpV critV; grind

theorem critP_le_sharpP {a b sigma : Rat} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ sigma) : critP a b sigma ≤ sharpP a b := by
  rw [sharpP_eq]
  unfold critP
  rw [div_le_div_of_pos
    (by have h1 : 0 < (b + sigma) ^ 2 := sq_pos_of_pos (by grind)
        grind)
    (by have h1 : 0 < b ^ 2 := sq_pos_of_pos hb; grind)]
  have hsq : b ^ 2 ≤ (b + sigma) ^ 2 :=
    sq_le_sq_of_nonneg (by grind) (by grind)
  have h1 := Rat.mul_le_mul_of_nonneg_left hsq
    (by grind : (0:Rat) ≤ a * 27)
  grind

theorem critP_lt_sharpP {a b sigma : Rat} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < sigma) : critP a b sigma < sharpP a b := by
  rw [sharpP_eq]
  unfold critP
  rw [div_lt_div_of_pos
    (by have h1 : 0 < (b + sigma) ^ 2 := sq_pos_of_pos (by grind)
        grind)
    (by have h1 : 0 < b ^ 2 := sq_pos_of_pos hb; grind)]
  have hsq : b ^ 2 < (b + sigma) ^ 2 :=
    sq_lt_sq_of_nonneg (by grind) (by grind)
  have h1 := Rat.mul_lt_mul_of_pos_left hsq
    (show 0 < a * 27 by grind)
  grind

theorem critT_le_sharpT {a b R sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma) :
    critT a b R sigma ≤ sharpT a b R := by
  rw [sharpT_eq]
  unfold critT
  rw [div_le_div_of_pos
    (by have h1 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
        grind)
    (by have h1 : 0 < R * b := Rat.mul_pos hR hb; grind)]
  have h1 : R * b ≤ R * (b + sigma) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind : (0:Rat) ≤ R)
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_left h1
    (by grind : (0:Rat) ≤ 8 * a * 27)
  grind

theorem critT_lt_sharpT {a b R sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hs : 0 < sigma) :
    critT a b R sigma < sharpT a b R := by
  rw [sharpT_eq]
  unfold critT
  rw [div_lt_div_of_pos
    (by have h1 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
        grind)
    (by have h1 : 0 < R * b := Rat.mul_pos hR hb; grind)]
  have h1 : R * b < R * (b + sigma) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hR
  have h2 := Rat.mul_lt_mul_of_pos_left h1
    (show 0 < 8 * a * 27 by grind)
  grind

theorem recSigmaV_critV {b sigma : Rat} :
    recSigmaV b (critV b sigma) = sigma := by
  unfold recSigmaV critV; grind

theorem critV_recSigmaV {b v : Rat} :
    critV b (recSigmaV b v) = v := by
  unfold critV recSigmaV; grind

theorem recSigmaT_critT {a b R sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma) :
    recSigmaT a b R (critT a b R sigma) = sigma := by
  have h1 : (27 : Rat) * R * (b + sigma) ≠ 0 := by
    have h2 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
    grind
  have h2 : (8 : Rat) * a ≠ 0 := by grind
  have h3 : (27 : Rat) * R ≠ 0 := by grind
  unfold recSigmaT critT; grind

theorem critT_recSigmaT {a b R t : Rat} (ha : 0 < a) (hR : 0 < R)
    (ht : 0 < t) : critT a b R (recSigmaT a b R t) = t := by
  have h1 : (27 : Rat) * R * t ≠ 0 := by
    have h2 : 0 < R * t := Rat.mul_pos hR ht; grind
  have h2 : (8 : Rat) * a ≠ 0 := by grind
  unfold critT recSigmaT; grind

theorem critP_sq_readout {a b sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hs : 0 ≤ sigma) :
    a / (27 * critP a b sigma) = (b + sigma) ^ 2 := by
  have h1 : (b + sigma) ^ 2 ≠ 0 :=
    ne_zero_of_pos (sq_pos_of_pos (by grind))
  have h2 : a ≠ 0 := by grind
  unfold critP; grind

theorem invariant_three_eighths {a b R sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma) :
    critP a b sigma * critV b sigma
      / (R * critT a b R sigma) = 3 / 8 := by
  have h1 : (b + sigma) ≠ 0 := by grind
  have h2 : a ≠ 0 := by grind
  have h3 : R ≠ 0 := by grind
  unfold critP critV critT; grind

theorem critT_mul_effB {a b R sigma : Rat} (_ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma) :
    critT a b R sigma * (b + sigma) = 8 * a / (27 * R) := by
  have h1 : (27 : Rat) * R * (b + sigma) ≠ 0 := by
    have h2 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
    grind
  have h2 : R ≠ 0 := by grind
  unfold critT; grind

theorem critP_mul_critV_sq {a b sigma : Rat} (_ha : 0 < a)
    (hb : 0 < b) (hs : 0 ≤ sigma) :
    critP a b sigma * (critV b sigma) ^ 2 = a / 3 := by
  have h1 : (b + sigma) ^ 2 ≠ 0 :=
    ne_zero_of_pos (sq_pos_of_pos (by grind))
  unfold critP critV; grind

theorem reduced_law {a b R T V sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma)
    (hV : b + sigma < V) :
    redP a b R T V sigma
      = redLaw (redT a b R T sigma) (redV b V sigma) := by
  have h1 : (b + sigma) ≠ 0 := by grind
  have h2 : a ≠ 0 := by grind
  have h3 : R ≠ 0 := by grind
  have h4 : V ≠ 0 := by grind
  have h5 : V - (b + sigma) ≠ 0 := by grind
  have h6 : (3 : Rat) * (V / (3 * (b + sigma))) - 1 ≠ 0 := by
    rw [show (3 : Rat) * (V / (3 * (b + sigma))) - 1
        = (V - (b + sigma)) / (b + sigma) by grind]
    grind
  have h7 : (27 : Rat) * (b + sigma) ^ 2 ≠ 0 :=
    ne_zero_of_pos (by
      have h8 : 0 < (b + sigma) ^ 2 := sq_pos_of_pos (by grind)
      grind)
  have h8 : a / (27 * (b + sigma) ^ 2) ≠ 0 :=
    ne_zero_of_pos (critP_pos ha hb hs)
  have h9 : 8 * a / (27 * R * (b + sigma)) ≠ 0 :=
    ne_zero_of_pos (critT_pos ha hb hR hs)
  have h10 : (V / (3 * (b + sigma))) ^ 2 ≠ 0 :=
    ne_zero_of_pos (sq_pos_of_pos (div_pos_of_pos (by grind)
      (by grind)))
  have h11 : (27 : Rat) * R * (b + sigma) ≠ 0 :=
    ne_zero_of_pos (by
      have h12 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
      grind)
  have h12 : V ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos_of_pos (by grind))
  have h13 : (3 : Rat) * (b + sigma) ≠ 0 := by grind
  unfold redP redLaw redT redV pressure critP critT critV
  grind

theorem redV_gt_third {b V sigma : Rat} (hb : 0 < b)
    (hs : 0 ≤ sigma) (hV : b + sigma < V) :
    1 / 3 < redV b V sigma := by
  unfold redV critV
  rw [div_lt_div_of_pos (by grind) (by grind)]
  grind

theorem spin_slope_pos_iff {Tr Vr : Rat} (hVr : 1 / 3 < Vr) :
    0 < redSlope Tr Vr ↔ Tr < spinBound Vr := by
  have h1 : (0:Rat) < 3 * Vr - 1 := by grind
  have h2 : (0:Rat) < Vr := by grind
  have h3 : (0:Rat) < Vr ^ 3 := by
    have h4 := Rat.mul_pos h2 h2
    have h5 := Rat.mul_pos h4 h2
    grind
  have h4 : (0:Rat) < (3 * Vr - 1) ^ 2 := sq_pos_of_pos h1
  unfold redSlope spinBound
  constructor
  · intro h
    rw [lt_div_iff_of_pos (by grind : (0:Rat) < 4 * Vr ^ 3)]
    have e1 : (-24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3)
        * ((3 * Vr - 1) ^ 2 * Vr ^ 3)
        = -24 * Tr * Vr ^ 3 + 6 * (3 * Vr - 1) ^ 2 := by
      have hn1 : (3 * Vr - 1) ^ 2 ≠ 0 := ne_zero_of_pos h4
      have hn2 : Vr ^ 3 ≠ 0 := ne_zero_of_pos h3
      grind
    have hpos : 0 < (-24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3)
        * ((3 * Vr - 1) ^ 2 * Vr ^ 3) :=
      Rat.mul_pos h (Rat.mul_pos h4 h3)
    rw [e1] at hpos
    grind
  · intro h
    rw [lt_div_iff_of_pos (by grind : (0:Rat) < 4 * Vr ^ 3)] at h
    have e1 : (-24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3)
        * ((3 * Vr - 1) ^ 2 * Vr ^ 3)
        = -24 * Tr * Vr ^ 3 + 6 * (3 * Vr - 1) ^ 2 := by
      have hn1 : (3 * Vr - 1) ^ 2 ≠ 0 := ne_zero_of_pos h4
      have hn2 : Vr ^ 3 ≠ 0 := ne_zero_of_pos h3
      grind
    have hpos : 0 < (-24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3)
        * ((3 * Vr - 1) ^ 2 * Vr ^ 3) := by
      rw [e1]; grind
    by_cases hc : 0 < -24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3
    · exact hc
    · exfalso
      have hle : (-24 * Tr / (3 * Vr - 1) ^ 2 + 6 / Vr ^ 3) ≤ 0 := by
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hle
        (by have h6 := Rat.mul_pos h4 h3; grind :
          (0:Rat) ≤ (3 * Vr - 1) ^ 2 * Vr ^ 3)
      grind

theorem spin_bound_at_one : spinBound 1 = 1 := by
  unfold spinBound; grind

/-- The subcritical condition as an upper bound on width. -/
theorem subcritical_iff {a b R T sigma : Rat} (_ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) (hs : 0 ≤ sigma) :
    T < critT a b R sigma ↔ sigma < critSigma a b R T := by
  unfold critT critSigma recSigmaT
  rw [lt_div_iff_of_pos
    (by have h1 : 0 < R * (b + sigma) := Rat.mul_pos hR (by grind)
        grind)]
  constructor
  · intro h
    have h2 : T * (27 * R * (b + sigma)) < 8 * a := by grind
    have h3 : (27 : Rat) * R * T ≠ 0 := by
      have h4 : 0 < R * T := Rat.mul_pos hR hT; grind
    have e : 8 * a / (27 * R * T) - b - sigma
        = (8 * a - T * (27 * R * (b + sigma))) / (27 * R * T) := by
      grind
    have hpos : 0 < (8 * a - T * (27 * R * (b + sigma)))
        / (27 * R * T) :=
      div_pos_of_pos (by grind)
        (by have h4 : 0 < R * T := Rat.mul_pos hR hT; grind)
    grind
  · intro h
    have h3 : (27 : Rat) * R * T ≠ 0 := by
      have h4 : 0 < R * T := Rat.mul_pos hR hT; grind
    have e : 8 * a / (27 * R * T) - b - sigma
        = (8 * a - T * (27 * R * (b + sigma))) / (27 * R * T) := by
      grind
    have hpos : 0 < (8 * a - T * (27 * R * (b + sigma)))
        / (27 * R * T) := by grind
    rw [Rat.lt_div_iff
      (by have h4 : 0 < R * T := Rat.mul_pos hR hT; grind :
        (0:Rat) < 27 * R * T)] at hpos
    grind

theorem marginal_iff {a b R T sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) (hs : 0 ≤ sigma) :
    T = critT a b R sigma ↔ sigma = critSigma a b R T := by
  constructor
  · intro h
    have h1 := recSigmaT_critT ha hb hR hs
    unfold critSigma
    rw [← h] at h1
    grind
  · intro h
    unfold critSigma at h
    rw [h]
    exact (critT_recSigmaT ha hR hT).symm

theorem supercritical_iff {a b R T sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) (hs : 0 ≤ sigma) :
    critT a b R sigma < T ↔ critSigma a b R T < sigma := by
  have h1 := subcritical_iff ha hb hR hT hs
  have h2 := marginal_iff ha hb hR hT hs
  constructor <;> intro h <;> grind

theorem critSigma_pos_iff {a b R T : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) :
    0 < critSigma a b R T ↔ T < sharpT a b R := by
  have h1 := subcritical_iff ha hb hR hT (by grind : (0:Rat) ≤ 0)
  rw [critT_zero] at h1
  constructor <;> intro h <;> grind

theorem margin_at_critSigma {a b R T : Rat} (ha : 0 < a)
    (hR : 0 < R) (hT : 0 < T) :
    margin a b R T (critSigma a b R T) = 0 := by
  unfold margin critSigma
  rw [critT_recSigmaT ha hR hT]; grind

theorem pressure_gt_sharp {a b R T V sigma : Rat} (hR : 0 < R)
    (hT : 0 < T) (hs : 0 < sigma) (hV : b + sigma < V) :
    pressure a b R T V 0 < pressure a b R T V sigma := by
  unfold pressure
  have h1 : (0:Rat) < V - (b + sigma) := by grind
  have h2 : (0:Rat) < V - (b + 0) := by grind
  have h3 : R * T / (V - (b + 0)) < R * T / (V - (b + sigma)) := by
    rw [div_lt_div_of_pos h2 h1]
    have h4 : (0:Rat) < R * T := Rat.mul_pos hR hT
    have h5 := Rat.mul_lt_mul_of_pos_left
      (show V - (b + sigma) < V - (b + 0) by grind) h4
    grind
  grind

theorem pressure_mono_sigma {a b R T V s1 s2 : Rat} (hR : 0 < R)
    (hT : 0 < T) (h : s1 < s2) (hV : b + s2 < V) :
    pressure a b R T V s1 < pressure a b R T V s2 := by
  unfold pressure
  have h1 : (0:Rat) < V - (b + s2) := by grind
  have h2 : (0:Rat) < V - (b + s1) := by grind
  have h3 : R * T / (V - (b + s1)) < R * T / (V - (b + s2)) := by
    rw [div_lt_div_of_pos h2 h1]
    have h4 : (0:Rat) < R * T := Rat.mul_pos hR hT
    have h5 := Rat.mul_lt_mul_of_pos_left
      (show V - (b + s2) < V - (b + s1) by grind) h4
    grind
  grind

theorem critV_injective {b s1 s2 : Rat}
    (h : critV b s1 = critV b s2) : s1 = s2 := by
  unfold critV at h; grind

theorem critT_injective {a b R s1 s2 : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : critT a b R s1 = critT a b R s2) : s1 = s2 := by
  have e1 := recSigmaT_critT ha hb hR h1
  have e2 := recSigmaT_critT ha hb hR h2
  rw [h] at e1
  grind

theorem critT_mono {a b R s1 s2 : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (h1 : 0 ≤ s1) (h : s1 < s2) :
    critT a b R s2 < critT a b R s1 := by
  unfold critT
  rw [div_lt_div_of_pos
    (by have h3 : 0 < R * (b + s2) := Rat.mul_pos hR (by grind)
        grind)
    (by have h3 : 0 < R * (b + s1) := Rat.mul_pos hR (by grind)
        grind)]
  have h3 : R * (b + s1) < R * (b + s2) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hR
  have h4 := Rat.mul_lt_mul_of_pos_left h3
    (show 0 < 8 * a * 27 by grind)
  grind

theorem critP_mono {a b s1 s2 : Rat} (ha : 0 < a) (hb : 0 < b)
    (h1 : 0 ≤ s1) (h : s1 < s2) :
    critP a b s2 < critP a b s1 := by
  unfold critP
  rw [div_lt_div_of_pos
    (by have h3 : 0 < (b + s2) ^ 2 := sq_pos_of_pos (by grind)
        grind)
    (by have h3 : 0 < (b + s1) ^ 2 := sq_pos_of_pos (by grind)
        grind)]
  have hsq : (b + s1) ^ 2 < (b + s2) ^ 2 :=
    sq_lt_sq_of_nonneg (by grind) (by grind)
  have h4 := Rat.mul_lt_mul_of_pos_left hsq
    (show 0 < a * 27 by grind)
  grind

theorem critV_mono {b s1 s2 : Rat} (h : s1 < s2) :
    critV b s1 < critV b s2 := by
  unfold critV; grind

theorem recSigmaT_anti {a b R t1 t2 : Rat} (ha : 0 < a)
    (hR : 0 < R) (h1 : 0 < t1) (h : t1 < t2) :
    recSigmaT a b R t2 < recSigmaT a b R t1 := by
  unfold recSigmaT
  have h2 : (0:Rat) < t2 := by grind
  have h3 : 8 * a / (27 * R * t2) < 8 * a / (27 * R * t1) := by
    rw [div_lt_div_of_pos
      (by have h4 : 0 < R * t2 := Rat.mul_pos hR h2; grind)
      (by have h4 : 0 < R * t1 := Rat.mul_pos hR h1; grind)]
    have h4 : R * t1 < R * t2 := Rat.mul_lt_mul_of_pos_left h hR
    have h5 := Rat.mul_lt_mul_of_pos_left h4
      (show 0 < 8 * a * 27 by grind)
    grind
  grind

theorem recSigmaV_mono {b v1 v2 : Rat} (h : v1 < v2) :
    recSigmaV b v1 < recSigmaV b v2 := by
  unfold recSigmaV; grind

theorem pressure_injective {a b R T V s1 s2 : Rat} (hR : 0 < R)
    (hT : 0 < T) (h1 : b + s1 < V) (h2 : b + s2 < V)
    (h : pressure a b R T V s1 = pressure a b R T V s2) :
    s1 = s2 := by
  by_cases hc : s1 < s2
  · have hlt : pressure a b R T V s1 < pressure a b R T V s2 :=
      pressure_mono_sigma hR hT hc h2
    grind
  · by_cases hc2 : s2 < s1
    · have hlt : pressure a b R T V s2 < pressure a b R T V s1 :=
      pressure_mono_sigma hR hT hc2 h1
      grind
    · grind

/-! ## Main declarations -/

theorem vdw_profile_exact {a b R T V sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (_hT : 0 < T) (hs : 0 ≤ sigma)
    (hV : b + sigma < V) :
    0 < critV b sigma
      ∧ 0 < critP a b sigma
      ∧ 0 < critT a b R sigma
      ∧ sharpV b ≤ critV b sigma
      ∧ critP a b sigma ≤ sharpP a b
      ∧ critT a b R sigma ≤ sharpT a b R
      ∧ critP a b sigma * critV b sigma
          / (R * critT a b R sigma) = 3 / 8
      ∧ redP a b R T V sigma
          = redLaw (redT a b R T sigma) (redV b V sigma)
      ∧ recSigmaV b (critV b sigma) = sigma
      ∧ recSigmaT a b R (critT a b R sigma) = sigma
      ∧ a / (27 * critP a b sigma) = (b + sigma) ^ 2 := by
  refine ⟨critV_pos hb hs, critP_pos ha hb hs,
    critT_pos ha hb hR hs, sharpV_le_critV hs,
    critP_le_sharpP ha hb hs, critT_le_sharpT ha hb hR hs,
    invariant_three_eighths ha hb hR hs,
    reduced_law ha hb hR hs hV, recSigmaV_critV,
    recSigmaT_critT ha hb hR hs, critP_sq_readout ha hb hs⟩

/-- Compare the declared temperature with the critical temperature via the crossing width. -/
theorem critical_temperature_regime_exact {a b R T sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hT : 0 < T)
    (hs : 0 ≤ sigma) :
    (T < critT a b R sigma ↔ sigma < critSigma a b R T)
      ∧ (T = critT a b R sigma ↔ sigma = critSigma a b R T)
      ∧ (critT a b R sigma < T ↔ critSigma a b R T < sigma)
      ∧ (0 < margin a b R T sigma ↔ T < critT a b R sigma)
      ∧ (0 < critSigma a b R T ↔ T < sharpT a b R)
      ∧ (redT a b R T sigma < 1 ↔ T < critT a b R sigma) := by
  refine ⟨subcritical_iff ha hb hR hT hs,
    marginal_iff ha hb hR hT hs,
    supercritical_iff ha hb hR hT hs, ?_,
    critSigma_pos_iff ha hb hR hT, ?_⟩
  · unfold margin; constructor <;> intro h <;> grind
  · unfold redT
    rw [div_lt_iff_of_pos (critT_pos ha hb hR hs)]
    constructor <;> intro h <;> grind

/-- Positive critical-temperature crossing for a temperature below its zero-width value. -/
theorem critical_temperature_crossing {a b R T : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T)
    (hsharp : T < sharpT a b R) :
    0 < critSigma a b R T
      ∧ T < critT a b R 0
      ∧ margin a b R T (critSigma a b R T) = 0
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          sigma < critSigma a b R T → T < critT a b R sigma)
      ∧ (∀ sigma : Rat, critSigma a b R T < sigma →
          critT a b R sigma < T)
      ∧ critP a b (critSigma a b R T)
          * critV b (critSigma a b R T)
          / (R * critT a b R (critSigma a b R T)) = 3 / 8 := by
  have hc : 0 < critSigma a b R T :=
    (critSigma_pos_iff ha hb hR hT).mpr hsharp
  refine ⟨hc, by rw [critT_zero]; exact hsharp,
    margin_at_critSigma ha hR hT, ?_, ?_,
    invariant_three_eighths ha hb hR (by grind)⟩
  · intro sigma hs hlt
    exact (subcritical_iff ha hb hR hT hs).mpr hlt
  · intro sigma hlt
    have hs : 0 ≤ sigma := by grind
    exact (supercritical_iff ha hb hR hT hs).mpr hlt

/-- The spinodal bound on the reduced-volume domain is maximized at volume one. -/
theorem spin_bound_le_one {volume : Rat} (domain : 1 / 3 < volume) :
    spinBound volume ≤ 1 := by
  have volumePositive : 0 < volume := by grind
  have volumeCubedPositive : 0 < volume ^ 3 := by
    have productPositive := Rat.mul_pos (Rat.mul_pos volumePositive volumePositive) volumePositive
    grind
  have squareNonnegative : 0 ≤ (volume - 1) ^ 2 := by
    by_cases nonnegative : 0 ≤ volume - 1
    · have productNonnegative := Rat.mul_nonneg nonnegative nonnegative
      grind
    · have flippedPositive : 0 < 1 - volume := by grind
      have squarePositive := sq_pos_of_pos flippedPositive
      grind
  have factorNonnegative : 0 ≤ 4 * volume - 1 := by grind
  have productNonnegative := Rat.mul_nonneg squareNonnegative factorNonnegative
  have factorization :
      4 * volume ^ 3 - (3 * volume - 1) ^ 2 = (volume - 1) ^ 2 * (4 * volume - 1) := by
    grind
  rw [← factorization] at productNonnegative
  unfold spinBound
  rw [div_le_iff_of_pos (Rat.mul_pos (by decide : (0 : Rat) < 4) volumeCubedPositive)]
  grind

/-- An accessible reduced isotherm has a positive-slope point exactly below the crossing width. -/
theorem positive_isotherm_slope_iff {a b R T sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) (hs : 0 ≤ sigma) :
    (∃ volume : Rat, 1 / 3 < volume ∧ 0 < redSlope (redT a b R T sigma) volume) ↔
      sigma < critSigma a b R T := by
  have temperatureComparison :=
    (critical_temperature_regime_exact ha hb hR hT hs).2.2.2.2.2
  rw [← subcritical_iff ha hb hR hT hs, ← temperatureComparison]
  constructor
  · rintro ⟨volume, domain, slope⟩
    have belowSpinodal := (spin_slope_pos_iff domain).mp slope
    have bound := spin_bound_le_one domain
    grind
  · intro subcritical
    have unitDomain : (1 : Rat) / 3 < 1 := by grind
    refine ⟨1, unitDomain, (spin_slope_pos_iff unitDomain).mpr ?_⟩
    rwa [spin_bound_at_one]

theorem cross_readout_consistency {a b R a2 b2 R2 sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (ha2 : 0 < a2)
    (hb2 : 0 < b2) (hR2 : 0 < R2) (hs : 0 ≤ sigma) :
    recSigmaV b (critV b sigma) = sigma
      ∧ recSigmaV b2 (critV b2 sigma) = sigma
      ∧ recSigmaT a b R (critT a b R sigma) = sigma
      ∧ recSigmaT a2 b2 R2 (critT a2 b2 R2 sigma) = sigma
      ∧ critP a b sigma * critV b sigma
          / (R * critT a b R sigma) = 3 / 8
      ∧ critP a2 b2 sigma * critV b2 sigma
          / (R2 * critT a2 b2 R2 sigma) = 3 / 8
      ∧ critT a b R sigma * (b + sigma) = 8 * a / (27 * R)
      ∧ critP a b sigma * (critV b sigma) ^ 2 = a / 3
      ∧ spinBound 1 = 1 := by
  refine ⟨recSigmaV_critV, recSigmaV_critV,
    recSigmaT_critT ha hb hR hs,
    recSigmaT_critT ha2 hb2 hR2 hs,
    invariant_three_eighths ha hb hR hs,
    invariant_three_eighths ha2 hb2 hR2 hs,
    critT_mul_effB ha hb hR hs,
    critP_mul_critV_sq ha hb hs, spin_bound_at_one⟩

theorem width_identification {a b R T V : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) :
    (∀ s1 s2 : Rat, critV b s1 = critV b s2 → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → 0 ≤ s2 →
          critT a b R s1 = critT a b R s2 → s1 = s2)
      ∧ (∀ sigma : Rat, recSigmaV b (critV b sigma) = sigma)
      ∧ (∀ v : Rat, critV b (recSigmaV b v) = v)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          recSigmaT a b R (critT a b R sigma) = sigma)
      ∧ (∀ t : Rat, 0 < t →
          critT a b R (recSigmaT a b R t) = t)
      ∧ (∀ sigma : Rat, 0 ≤ sigma → critT a b R sigma = T →
          sigma = critSigma a b R T)
      ∧ (∀ s1 s2 : Rat, b + s1 < V → b + s2 < V →
          pressure a b R T V s1 = pressure a b R T V s2 →
          s1 = s2) := by
  refine ⟨fun s1 s2 h => critV_injective h,
    fun s1 s2 h1 h2 h => critT_injective ha hb hR h1 h2 h,
    fun sigma => recSigmaV_critV,
    fun v => critV_recSigmaV,
    fun sigma hs => recSigmaT_critT ha hb hR hs,
    fun t ht => critT_recSigmaT ha hR ht, ?_,
    fun s1 s2 h1 h2 h => pressure_injective hR hT h1 h2 h⟩
  intro sigma hs h
  exact (marginal_iff ha hb hR hT hs).mp h.symm

theorem monotonicity_exact {a b R T V : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) :
    (∀ s1 s2 : Rat, s1 < s2 → critV b s1 < critV b s2)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → s1 < s2 →
          critP a b s2 < critP a b s1)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → s1 < s2 →
          critT a b R s2 < critT a b R s1)
      ∧ (∀ s1 s2 : Rat, s1 < s2 → b + s2 < V →
          pressure a b R T V s1 < pressure a b R T V s2)
      ∧ (∀ t1 t2 : Rat, 0 < t1 → t1 < t2 →
          recSigmaT a b R t2 < recSigmaT a b R t1)
      ∧ (∀ v1 v2 : Rat, v1 < v2 →
          recSigmaV b v1 < recSigmaV b v2) := by
  refine ⟨fun s1 s2 h => critV_mono h,
    fun s1 s2 h1 h => critP_mono ha hb h1 h,
    fun s1 s2 h1 h => critT_mono ha hb hR h1 h,
    fun s1 s2 h hV => pressure_mono_sigma hR hT h hV,
    fun t1 t2 h1 h => recSigmaT_anti ha hR h1 h,
    fun v1 v2 h => recSigmaV_mono h⟩
