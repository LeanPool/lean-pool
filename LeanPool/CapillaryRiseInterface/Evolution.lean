/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Basic

/-! # Capillary rise: imbalance-driven evolution

The column step is driven by the pressure
imbalance itself; the geometric deviation closed
form, pinned balance at the fixed point, bounds
between start and equilibrium at admissible
rates, overshoot, retreat, accumulation closed
forms, and finite-step width-ramp crossing of
the critical width are theorems. Declared model
dynamics, separate from physical interpretation.
Candidate only, declared inputs only, no added
numbers.
-/

namespace LeanPool.CapillaryRiseInterface

public section

/-- Column height after n imbalance-driven steps. -/
@[expose] def columnAt (A sigma lam h0 : Rat) : Nat → Rat
  | 0 => h0
  | n + 1 => columnStep A sigma lam (columnAt A sigma lam h0 n)

/-- Accumulated column height over the first n steps. -/
@[expose] def accHeight (A sigma lam h0 : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accHeight A sigma lam h0 n +
      columnAt A sigma lam h0 n

/-- Accumulated imbalance over the first n steps. -/
@[expose] def accImbalance (A sigma lam h0 : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accImbalance A sigma lam h0 n +
      imbalance A sigma (columnAt A sigma lam h0 n)

theorem mul_nonneg_rat {a b : Rat} (_ha : 0 ≤ a)
    (_hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0]; grind
  · by_cases hb0 : b = 0
    · rw [hb0]; grind
    · have := mul_pos_rat (show 0 < a by grind)
        (show 0 < b by grind)
      grind

theorem columnAt_zero (A sigma lam h0 : Rat) :
    columnAt A sigma lam h0 0 = h0 := rfl

theorem columnAt_succ (A sigma lam h0 : Rat) (n : Nat) :
    columnAt A sigma lam h0 (n + 1)
      = columnStep A sigma lam (columnAt A sigma lam h0 n) := rfl

theorem deviation_closed {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (n : Nat) :
    columnAt A sigma lam h0 n - eqHeight A sigma
      = (1 - lam) ^ n * (h0 - eqHeight A sigma) := by
  induction n with
  | zero => rw [columnAt_zero]; grind
  | succ k ih =>
    rw [columnAt_succ, columnStep_deviation _hs, ih]
    have h : (1 - lam) ^ (k + 1) = (1 - lam) ^ k * (1 - lam) := by
      grind
    rw [h]; grind

theorem columnAt_eq {A sigma lam h0 : Rat} (_hs : sigma ≠ 0)
    (n : Nat) :
    columnAt A sigma lam h0 n
      = eqHeight A sigma +
        (1 - lam) ^ n * (h0 - eqHeight A sigma) := by
  have hdev := deviation_closed (A := A) (sigma := sigma) (lam := lam) (h0 := h0) _hs n; grind

theorem imbalance_closed {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (n : Nat) :
    imbalance A sigma (columnAt A sigma lam h0 n)
      = (1 - lam) ^ n * imbalance A sigma h0 := by
  rw [imbalance_eq _hs, imbalance_eq _hs]
  have hdev := deviation_closed (A := A) (sigma := sigma)
    (lam := lam) (h0 := h0) _hs n
  grind

theorem columnAt_fixed {A sigma lam : Rat} (_hs : sigma ≠ 0)
    (n : Nat) :
    columnAt A sigma lam (eqHeight A sigma) n
      = eqHeight A sigma := by
  have := columnAt_eq (A := A) (sigma := sigma) (lam := lam)
    (h0 := eqHeight A sigma) _hs n
  grind

theorem columnAt_zero_lam (A sigma h0 : Rat) (n : Nat) :
    columnAt A sigma 0 h0 n = h0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [columnAt_succ, ih, columnStep_zero_lam]

theorem columnAt_one_lam {A sigma h0 : Rat} (_hs : sigma ≠ 0)
    {n : Nat} (_hn : 1 ≤ n) :
    columnAt A sigma 1 h0 n = eqHeight A sigma := by
  have h := columnAt_eq (A := A) (sigma := sigma) (lam := 1)
    (h0 := h0) _hs n
  have hpow : (1 - (1:Rat)) ^ n = 0 := by
    cases n with
    | zero => omega
    | succ k =>
      have e : (1 - (1:Rat)) ^ (k + 1)
          = (1 - (1:Rat)) ^ k * (1 - 1) := by grind
      rw [e]; grind
  rw [hpow] at h
  grind

theorem columnAt_bounds {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (n : Nat) (_hle : h0 ≤ eqHeight A sigma) :
    h0 ≤ columnAt A sigma lam h0 n ∧
      columnAt A sigma lam h0 n ≤ eqHeight A sigma := by
  have hdev := deviation_closed (A := A) (sigma := sigma) (lam := lam) (h0 := h0) _hs n
  have hr0 : (0:Rat) ≤ 1 - lam := by grind
  have hr1 : (1:Rat) - lam ≤ 1 := by grind
  have hpow := pow_nonneg_rat hr0 n
  have hpow1 := pow_le_one_rat hr0 hr1 n
  constructor
  · have hprod : 0 ≤ (1 - (1 - lam) ^ n) *
        (eqHeight A sigma - h0) :=
      mul_nonneg_rat (by grind) (by grind)
    grind
  · have hprod : (1 - lam) ^ n * (h0 - eqHeight A sigma) ≤ 0 := by
      have := mul_nonneg_rat hpow
        (show (0:Rat) ≤ eqHeight A sigma - h0 by grind)
      grind
    grind

theorem columnAt_bounds_above {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (n : Nat) (_hle : eqHeight A sigma ≤ h0) :
    eqHeight A sigma ≤ columnAt A sigma lam h0 n ∧
      columnAt A sigma lam h0 n ≤ h0 := by
  have hdev := deviation_closed (A := A) (sigma := sigma) (lam := lam) (h0 := h0) _hs n
  have hr0 : (0:Rat) ≤ 1 - lam := by grind
  have hr1 : (1:Rat) - lam ≤ 1 := by grind
  have hpow := pow_nonneg_rat hr0 n
  have hpow1 := pow_le_one_rat hr0 hr1 n
  constructor
  · have := mul_nonneg_rat hpow
      (show (0:Rat) ≤ h0 - eqHeight A sigma by grind)
    grind
  · have hprod : 0 ≤ (1 - (1 - lam) ^ n) *
        (h0 - eqHeight A sigma) :=
      mul_nonneg_rat (by grind) (by grind)
    grind

theorem accHeight_succ (A sigma lam h0 : Rat) (n : Nat) :
    accHeight A sigma lam h0 (n + 1)
      = accHeight A sigma lam h0 n +
        columnAt A sigma lam h0 n := rfl

theorem accImbalance_succ (A sigma lam h0 : Rat) (n : Nat) :
    accImbalance A sigma lam h0 (n + 1)
      = accImbalance A sigma lam h0 n +
        imbalance A sigma (columnAt A sigma lam h0 n) := rfl

theorem accHeight_closed {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accHeight A sigma lam h0 n
      = n * eqHeight A sigma +
        (h0 - eqHeight A sigma) *
          (1 - (1 - lam) ^ n) / lam := by
  induction n with
  | zero => grind [accHeight]
  | succ k ih =>
    rw [accHeight_succ, ih, columnAt_eq _hs k, nat_cast_succ]
    have h : (1 - lam) ^ (k + 1) = (1 - lam) ^ k * (1 - lam) := by
      grind
    rw [h]; grind

theorem accImbalance_closed {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accImbalance A sigma lam h0 n
      = imbalance A sigma h0 * (1 - (1 - lam) ^ n) / lam := by
  induction n with
  | zero => grind [accImbalance]
  | succ k ih =>
    rw [accImbalance_succ, ih, imbalance_closed _hs k]
    have h : (1 - lam) ^ (k + 1) = (1 - lam) ^ k * (1 - lam) := by
      grind
    rw [h]; grind

theorem ramp_crossing {s0 d c : Rat} (_hd : 0 < d) :
    ∃ n : Nat, c < rampWidth s0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - s0) / d)
  refine ⟨n, ?_⟩
  unfold rampWidth
  have hmul := (Rat.div_lt_iff _hd).mp hn
  grind

theorem ramp_stays_past {s0 d c : Rat} (_hd : 0 ≤ d)
    {m n : Nat} (_h : m ≤ n) (_hc : c < rampWidth s0 d m) :
    c < rampWidth s0 d n := by
  have hmono : rampWidth s0 d m ≤ rampWidth s0 d n := rampWidth_mono _hd _h; grind

theorem step_overshoot {A sigma lam h : Rat} (_hs : sigma ≠ 0)
    (_hlam : 1 < lam) (_h : h < eqHeight A sigma) :
    eqHeight A sigma < columnStep A sigma lam h := by
  have hdev := columnStep_deviation (A := A) (sigma := sigma)
    (lam := lam) (h := h) _hs
  have hprod : 0 < (1 - lam) * (h - eqHeight A sigma) := by
    have := mul_pos_rat (show (0:Rat) < lam - 1 by grind)
      (show (0:Rat) < eqHeight A sigma - h by grind)
    grind
  grind

theorem step_away {A sigma lam h : Rat} (_hs : 0 < sigma)
    (_hlam : lam < 0) (_h : h < eqHeight A sigma) :
    columnStep A sigma lam h < h := by
  unfold columnStep
  have hpos : 0 < imbalance A sigma h :=
    (imbalance_pos_iff _hs).mpr _h
  have hneg : lam * imbalance A sigma h < 0 := by
    have := mul_pos_rat (show (0:Rat) < -lam by grind) hpos
    grind
  have hterm : lam * imbalance A sigma h / sigma < 0 := by
    rw [Rat.div_lt_iff _hs]; grind
  grind


theorem accHeight_zero (A sigma lam h0 : Rat) :
    accHeight A sigma lam h0 0 = 0 := rfl

theorem accImbalance_zero (A sigma lam h0 : Rat) :
    accImbalance A sigma lam h0 0 = 0 := rfl

theorem columnAt_two_steps {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) :
    columnAt A sigma lam h0 2
      = eqHeight A sigma +
        (1 - lam) ^ 2 * (h0 - eqHeight A sigma) :=
  columnAt_eq _hs 2

theorem deviation_step_factor {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (n : Nat) :
    columnAt A sigma lam h0 (n + 1) - eqHeight A sigma
      = (1 - lam) *
        (columnAt A sigma lam h0 n - eqHeight A sigma) := by
  rw [columnAt_succ, columnStep_deviation _hs]

theorem imbalance_sign_preserved {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (n : Nat) (_hpos : 0 < imbalance A sigma h0) :
    0 ≤ imbalance A sigma (columnAt A sigma lam h0 n) := by
  rw [imbalance_closed _hs n]
  exact mul_nonneg_rat
    (pow_nonneg_rat (by grind) n) (by grind)

theorem accHeight_one {A sigma lam h0 : Rat} :
    accHeight A sigma lam h0 1 = h0 := by
  rw [accHeight_succ, accHeight_zero, columnAt_zero]; grind

/-! ## Main declarations -/

theorem column_evolution {A sigma lam h0 : Rat} (_hs : sigma ≠ 0) :
    (∀ n : Nat, columnAt A sigma lam h0 n - eqHeight A sigma = (1 - lam)
    ^ n * (h0 - eqHeight A sigma)) ∧ (∀ n : Nat, imbalance A sigma
    (columnAt A sigma lam h0 n) = (1 - lam) ^ n * imbalance A sigma h0)
    ∧ (∀ n : Nat, columnAt A sigma lam (eqHeight A sigma) n = eqHeight A
    sigma) ∧ (∀ n : Nat, columnAt A sigma 0 h0 n = h0) ∧ (∀ n : Nat, 1 ≤
    n → columnAt A sigma 1 h0 n = eqHeight A sigma) := by
  exact ⟨fun n => deviation_closed _hs n, fun n => imbalance_closed _hs n, fun n => columnAt_fixed _hs n, fun n => columnAt_zero_lam A sigma h0 n, fun n hn => columnAt_one_lam _hs hn⟩

theorem direction_evolution {A sigma lam h0 D s0 d : Rat} (_hA : 0 < A)
(_hs : 0 < sigma) (_hD : 0 < D) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1) (_hd : 0
< d) :
    (∀ n : Nat, h0 ≤ eqHeight A sigma → h0 ≤ columnAt A sigma lam h0 n ∧
    columnAt A sigma lam h0 n ≤ eqHeight A sigma) ∧ (∀ n : Nat, eqHeight
    A sigma ≤ h0 → eqHeight A sigma ≤ columnAt A sigma lam h0 n ∧
    columnAt A sigma lam h0 n ≤ h0) ∧ (∃ n : Nat, critWidth A D <
    rampWidth s0 d n) ∧ (∀ m n : Nat, m ≤ n → critWidth A D < rampWidth
    s0 d m → critWidth A D < rampWidth s0 d n) ∧ (1 < lam → h0 <
    eqHeight A sigma → eqHeight A sigma < columnStep A sigma lam h0) ∧
    (lam < 0 → h0 < eqHeight A sigma → columnStep A sigma lam h0 < h0)
    := by
  exact ⟨fun n hle => columnAt_bounds (ne_zero_of_pos _hs) _h0 _h1 n hle, fun n hle => columnAt_bounds_above (ne_zero_of_pos _hs) _h0 _h1 n hle, ramp_crossing _hd, fun m n h hc => ramp_stays_past (by grind) h hc, fun hlam hlt => step_overshoot (ne_zero_of_pos _hs) hlam hlt, fun hlam hlt => step_away _hs hlam hlt⟩

theorem accumulation_exact {A sigma lam h0 : Rat} (_hs : sigma ≠ 0)
(_hlam : lam ≠ 0) :
    (∀ n : Nat, accHeight A sigma lam h0 n = n * eqHeight A sigma + (h0
    - eqHeight A sigma) * (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat,
    accImbalance A sigma lam h0 n = imbalance A sigma h0 * (1 - (1 -
    lam) ^ n) / lam) ∧ (∀ n : Nat, accHeight A sigma lam h0 (n + 1) =
    accHeight A sigma lam h0 n + columnAt A sigma lam h0 n) ∧ (∀ n :
    Nat, accImbalance A sigma lam h0 (n + 1) = accImbalance A sigma lam
    h0 n + imbalance A sigma (columnAt A sigma lam h0 n)) := by
  exact ⟨fun n => accHeight_closed _hs _hlam n, fun n => accImbalance_closed _hs _hlam n, fun n => accHeight_succ A sigma lam h0 n, fun n => accImbalance_succ A sigma lam h0 n⟩
