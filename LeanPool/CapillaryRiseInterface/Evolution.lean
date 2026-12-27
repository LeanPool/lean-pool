/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.PreparedStability.Dynamics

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

open LeanPool.PreparedStability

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


/-! ## Reuse of merged PreparedStability affine iteration

The fixed-width column evolution is an affine iteration
about equilibrium. It is exactly the first component of
the merged PreparedStability `relaxIter` for the reflected
pair `(h0, 2 * eqHeight A sigma - h0)`, whose mean is the
equilibrium height. The width ramp below is a different
evolution: width changes with step count and no fixed-width
column iteration is claimed for it. -/

theorem geomPow_eq_pow (r : Rat) : ∀ n : Nat, geomPow r n = r ^ n
  | 0 => by rw [geomPow_zero]; grind
  | n + 1 => by
      rw [geomPow_succ, geomPow_eq_pow r n]
      have h : r ^ (n + 1) = r ^ n * r := by grind
      rw [h]; grind

theorem columnAt_eq_relaxIter {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (n : Nat) :
    columnAt A sigma lam h0 n
      = (relaxIter lam n (h0, 2 * eqHeight A sigma - h0)).1 := by
  rw [columnAt_eq _hs n, relaxIter_fst]
  rw [geomPow_eq_pow]
  grind

/-- Finite geometric sum of the affine deviation factor. -/
@[expose] def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + geomPow r n

theorem geomSum_closed {lam : Rat} (_hlam : lam ≠ 0) (n : Nat) :
    geomSum (1 - lam) n = (1 - (1 - lam) ^ n) / lam := by
  induction n with
  | zero => unfold geomSum; grind
  | succ k ih =>
    unfold geomSum
    rw [ih, geomPow_eq_pow]
    have h : (1 - lam) ^ (k + 1) = (1 - lam) ^ k * (1 - lam) := by grind
    rw [h]; grind

theorem accHeight_geomSum {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accHeight A sigma lam h0 n
      = n * eqHeight A sigma
        + (h0 - eqHeight A sigma) * geomSum (1 - lam) n := by
  rw [accHeight_closed _hs _hlam n, geomSum_closed _hlam n]; grind

theorem accImbalance_geomSum {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accImbalance A sigma lam h0 n
      = imbalance A sigma h0 * geomSum (1 - lam) n := by
  rw [accImbalance_closed _hs _hlam n, geomSum_closed _hlam n]; grind

/-! ## Gain regimes and the two-cycle

`lam` is the gain. The deviation factor is `1 - lam`:
contraction without sign change for `0 ≤ lam ≤ 1`,
overshoot with contraction for `1 < lam < 2`, an exact
two-cycle at `lam = 2`, and sign-alternating growth for
`lam > 2`. Negative gain moves away without sign change
in the deviation factor. -/

theorem gain_two_cycle {A sigma h0 : Rat} (_hs : sigma ≠ 0)
    (n : Nat) :
    columnAt A sigma 2 h0 (n + 2) = columnAt A sigma 2 h0 n ∧
    columnAt A sigma 2 h0 1 = 2 * eqHeight A sigma - h0 := by
  constructor
  · rw [columnAt_eq _hs (n + 2), columnAt_eq _hs n]
    have h : (1 - (2 : Rat)) ^ (n + 2) = (1 - 2) ^ n := by
      have h1 : (1 - (2 : Rat)) ^ (n + 2)
          = (1 - 2) ^ n * (1 - 2) ^ 2 := by grind
      rw [h1]; grind
    rw [h]
  · rw [columnAt_eq _hs 1]; grind

theorem gain_two_cycle_distinct {A sigma h0 : Rat}
    (_hs : sigma ≠ 0) (_h : h0 ≠ eqHeight A sigma) :
    columnAt A sigma 2 h0 1 ≠ h0 ∧
    columnAt A sigma 2 h0 2 = h0 := by
  obtain ⟨hper, h1⟩ := gain_two_cycle _hs 0
  constructor
  · rw [h1]; intro he; apply _h; grind
  · rw [columnAt_zero] at hper; exact hper

theorem gain_overshoot_contracts {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_h1 : 1 < lam) (_h2 : lam < 2)
    (_h : h0 < eqHeight A sigma) :
    eqHeight A sigma < columnAt A sigma lam h0 1 ∧
    columnAt A sigma lam h0 1 - eqHeight A sigma
      < eqHeight A sigma - h0 := by
  rw [columnAt_eq _hs 1]
  have hprod : 0 < (lam - 1) * (eqHeight A sigma - h0) := by
    exact mul_pos_rat (by grind) (by grind)
  have hlt : (lam - 1) * (eqHeight A sigma - h0)
      < eqHeight A sigma - h0 := by
    have := mul_lt_mul_pos (show (0:Rat) < eqHeight A sigma - h0 by grind)
      (show lam - 1 < 1 by grind)
    grind
  constructor <;> grind

theorem gain_growth_alternates {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (_hlam : 2 < lam)
    (_h : h0 < eqHeight A sigma) :
    eqHeight A sigma < columnAt A sigma lam h0 1 ∧
    eqHeight A sigma - h0
      < columnAt A sigma lam h0 1 - eqHeight A sigma ∧
    columnAt A sigma lam h0 2 < eqHeight A sigma := by
  rw [columnAt_eq _hs 1, columnAt_eq _hs 2]
  have hprod : 0 < (lam - 1) * (eqHeight A sigma - h0) := by
    exact mul_pos_rat (by grind) (by grind)
  have hgt : eqHeight A sigma - h0
      < (lam - 1) * (eqHeight A sigma - h0) := by
    have := mul_lt_mul_pos (show (0:Rat) < eqHeight A sigma - h0 by grind)
      (show (1:Rat) < lam - 1 by grind)
    grind
  refine ⟨by grind, by grind, ?_⟩
  have hsq : 0 < (1 - lam) ^ 2 * (eqHeight A sigma - h0) := by
    have hbase : (0:Rat) < (1 - lam) ^ 2 := by
      have h1 : (1 - lam) ^ 2 = (lam - 1) * (lam - 1) := by grind
      rw [h1]; exact mul_pos_rat (by grind) (by grind)
    exact mul_pos_rat hbase (by grind)
  grind

/-- Width-ramp evolution, distinct from fixed-width column
evolution: as the ramped width crosses critical width, the
equilibrium height at that width crosses demand. This
states no transient column height during the ramp. -/
theorem width_ramp_height_crossing {A D s0 d : Rat}
    (_hA : 0 < A) (_hD : 0 < D) (_hd : 0 < d) :
    ∃ n : Nat, 0 < rampWidth s0 d n ∧
      critWidth A D < rampWidth s0 d n ∧
      eqHeight A (rampWidth s0 d n) < D ∧
      ∀ m : Nat, n ≤ m → eqHeight A (rampWidth s0 d m) < D := by
  obtain ⟨n, hn⟩ := ramp_crossing (s0 := s0) (d := d)
    (c := max (critWidth A D) 0) _hd
  have hcrit : critWidth A D < rampWidth s0 d n := by
    unfold rampWidth at hn ⊢; grind
  have hpos : 0 < rampWidth s0 d n := by
    unfold rampWidth at hn ⊢; grind
  refine ⟨n, hpos, hcrit, ?_, ?_⟩
  · exact (height_lt_demand_iff hpos _hD).mpr hcrit
  · intro m hm
    have hstay := ramp_stays_past (by grind : (0:Rat) ≤ d) hm hcrit
    have hmpos : 0 < rampWidth s0 d m := by have hmono : rampWidth s0 d n ≤ rampWidth s0 d m := rampWidth_mono (by grind : (0:Rat) ≤ d) hm; grind
    exact (height_lt_demand_iff hmpos _hD).mpr hstay

/-! ## Main declarations -/

theorem column_evolution {A sigma lam h0 : Rat} (_hs : sigma ≠ 0) :
    (∀ n : Nat, columnAt A sigma lam h0 n - eqHeight A sigma = (1 - lam)
    ^ n * (h0 - eqHeight A sigma)) ∧ (∀ n : Nat, imbalance A sigma
    (columnAt A sigma lam h0 n) = (1 - lam) ^ n * imbalance A sigma h0)
    ∧ (∀ n : Nat, columnAt A sigma lam (eqHeight A sigma) n = eqHeight A
    sigma) ∧ (∀ n : Nat, columnAt A sigma 0 h0 n = h0) ∧ (∀ n : Nat, 1 ≤
    n → columnAt A sigma 1 h0 n = eqHeight A sigma) ∧ (∀ n : Nat,
    columnAt A sigma lam h0 n = (relaxIter lam n (h0, 2 * eqHeight A sigma
    - h0)).1) ∧ (∀ n : Nat, columnAt A sigma 2 h0 (n + 2) = columnAt A
    sigma 2 h0 n) ∧ columnAt A sigma 2 h0 1 = 2 * eqHeight A sigma - h0
    := by
  exact ⟨fun n => deviation_closed _hs n, fun n => imbalance_closed _hs n, fun n => columnAt_fixed _hs n, fun n => columnAt_zero_lam A sigma h0 n, fun n hn => columnAt_one_lam _hs hn, fun n => columnAt_eq_relaxIter _hs n, fun n => (gain_two_cycle _hs n).1, (gain_two_cycle _hs 0).2⟩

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
    (lam < 0 → h0 < eqHeight A sigma → columnStep A sigma lam h0 < h0) ∧
    (∃ n : Nat, 0 < rampWidth s0 d n ∧ critWidth A D < rampWidth s0 d n ∧
    eqHeight A (rampWidth s0 d n) < D ∧ ∀ m : Nat, n ≤ m → eqHeight A
    (rampWidth s0 d m) < D) := by
  exact ⟨fun n hle => columnAt_bounds (ne_zero_of_pos _hs) _h0 _h1 n hle, fun n hle => columnAt_bounds_above (ne_zero_of_pos _hs) _h0 _h1 n hle, ramp_crossing _hd, fun m n h hc => ramp_stays_past (by grind) h hc, fun hlam hlt => step_overshoot (ne_zero_of_pos _hs) hlam hlt, fun hlam hlt => step_away _hs hlam hlt, width_ramp_height_crossing _hA _hD _hd⟩

theorem accumulation_exact {A sigma lam h0 : Rat} (_hs : sigma ≠ 0)
(_hlam : lam ≠ 0) :
    (∀ n : Nat, accHeight A sigma lam h0 n = n * eqHeight A sigma + (h0
    - eqHeight A sigma) * (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat,
    accImbalance A sigma lam h0 n = imbalance A sigma h0 * (1 - (1 -
    lam) ^ n) / lam) ∧ (∀ n : Nat, accHeight A sigma lam h0 (n + 1) =
    accHeight A sigma lam h0 n + columnAt A sigma lam h0 n) ∧ (∀ n :
    Nat, accImbalance A sigma lam h0 (n + 1) = accImbalance A sigma lam
    h0 n + imbalance A sigma (columnAt A sigma lam h0 n)) ∧ (∀ n : Nat,
    geomSum (1 - lam) n = (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat,
    accHeight A sigma lam h0 n = n * eqHeight A sigma + (h0 - eqHeight A
    sigma) * geomSum (1 - lam) n) ∧ (∀ n : Nat, accImbalance A sigma lam
    h0 n = imbalance A sigma h0 * geomSum (1 - lam) n) := by
  exact ⟨fun n => accHeight_closed _hs _hlam n, fun n => accImbalance_closed _hs _hlam n, fun n => accHeight_succ A sigma lam h0 n, fun n => accImbalance_succ A sigma lam h0 n, fun n => geomSum_closed _hlam n, fun n => accHeight_geomSum _hs _hlam n, fun n => accImbalance_geomSum _hs _hlam n⟩
