/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Field.Rat
public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.PreparedStability.Dynamics

/-! # Frozen and width-driven capillary column updates

At fixed width, the column recurrence is the first coordinate of the two-site
relaxation in PreparedStability. This gives its geometric deviation and the
height and imbalance sums. At gain two a nonequilibrium column has period two.

Under a strictly increasing width ramp, each update uses the equilibrium at
the current width. Positive drive and gains in `(0,1]` give an eventual strict
retreat. Once a column is at or above the current equilibrium, it lies above
the new equilibrium at the next step and remains above subsequent equilibria.
These are results for the specified discrete model.
-/

namespace LeanPool.CapillaryRiseInterface

open LeanPool.PreparedStability

public section

/-- Column height after n imbalance-driven steps. -/
@[expose] def columnAt (A sigma lam h0 : Rat) : Nat → Rat
  | 0 => h0
  | n + 1 => columnStep A sigma lam (columnAt A sigma lam h0 n)

/-- Accumulated column height over the first `n` steps. -/
@[expose] def accHeight (A sigma lam h0 : Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, columnAt A sigma lam h0 k

/-- Accumulated pressure imbalance over the first `n` steps. -/
@[expose] def accImbalance (A sigma lam h0 : Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, imbalance A sigma (columnAt A sigma lam h0 k)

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

private theorem columnAt_relaxation {A sigma lam h0 : Rat} (hs : sigma ≠ 0) (n : Nat) :
    let equilibrium := eqHeight A sigma
    LeanPool.PreparedStability.relaxIter lam n (h0, 2 * equilibrium - h0) =
      (columnAt A sigma lam h0 n, 2 * equilibrium - columnAt A sigma lam h0 n) := by
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [LeanPool.PreparedStability.relaxIter_succ, ih, columnAt_succ]
    dsimp only [LeanPool.PreparedStability.relaxStep]
    have h := columnStep_deviation (lam := lam) (h := columnAt A sigma lam h0 k) (A := A) hs
    congr 1 <;> grind

theorem geomPow_eq_pow (r : Rat) (n : Nat) : geomPow r n = r ^ n := by
  induction n with
  | zero => rw [geomPow_zero, pow_zero]
  | succ k ih => rw [geomPow_succ, ih, pow_succ, mul_comm]

theorem deviation_closed {A sigma lam h0 : Rat} (_hs : sigma ≠ 0) (n : Nat) :
    columnAt A sigma lam h0 n - eqHeight A sigma
      = (1 - lam) ^ n * (h0 - eqHeight A sigma) := by
  have h := LeanPool.PreparedStability.relaxIter_fst lam h0 (2 * eqHeight A sigma - h0) n
  rw [columnAt_relaxation _hs, geomPow_eq_pow] at h
  dsimp only at h
  grind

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
    accHeight A sigma lam h0 (n + 1) =
      accHeight A sigma lam h0 n + columnAt A sigma lam h0 n :=
  Finset.sum_range_succ _ _

theorem accImbalance_succ (A sigma lam h0 : Rat) (n : Nat) :
    accImbalance A sigma lam h0 (n + 1) =
      accImbalance A sigma lam h0 n + imbalance A sigma (columnAt A sigma lam h0 n) :=
  Finset.sum_range_succ _ _

private theorem relaxation_sum {lam : Rat} (hlam : lam ≠ 0) (n : Nat) :
    ∑ k ∈ Finset.range n, (1 - lam) ^ k = (1 - (1 - lam) ^ n) / lam := by
  rw [geom_sum_eq (by grind : (1 - lam : Rat) ≠ 1)]
  have h : (1 - lam : Rat) - 1 = -lam := by grind
  rw [h, div_neg]
  grind

theorem accHeight_closed {A sigma lam h0 : Rat} (_hs : sigma ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accHeight A sigma lam h0 n =
      n * eqHeight A sigma + (h0 - eqHeight A sigma) * (1 - (1 - lam) ^ n) / lam := by
  simp only [accHeight, columnAt_eq _hs, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, relaxation_sum _hlam n]
  grind

theorem accImbalance_closed {A sigma lam h0 : Rat} (_hs : sigma ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accImbalance A sigma lam h0 n = imbalance A sigma h0 * (1 - (1 - lam) ^ n) / lam := by
  simp only [accImbalance, imbalance_closed _hs, ← Finset.sum_mul, relaxation_sum _hlam n]
  grind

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
    accHeight A sigma lam h0 0 = 0 := by simp [accHeight]

theorem accImbalance_zero (A sigma lam h0 : Rat) :
    accImbalance A sigma lam h0 0 = 0 := by simp [accImbalance]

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


/-! ## Fixed-width specialization -/

theorem columnAt_eq_relaxIter {A sigma lam h0 : Rat} (hs : sigma ≠ 0) (n : Nat) :
    columnAt A sigma lam h0 n = (relaxIter lam n (h0, 2 * eqHeight A sigma - h0)).1 :=
  (congrArg Prod.fst (columnAt_relaxation hs n)).symm

/-- Finite geometric sum of the affine deviation factor. -/
@[expose] def geomSum (r : Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, r ^ k

theorem geomSum_closed {lam : Rat} (hlam : lam ≠ 0) (n : Nat) :
    geomSum (1 - lam) n = (1 - (1 - lam) ^ n) / lam :=
  relaxation_sum hlam n

theorem accHeight_geomSum {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (n : Nat) :
    accHeight A sigma lam h0 n
      = n * eqHeight A sigma
        + (h0 - eqHeight A sigma) * geomSum (1 - lam) n := by
  simp only [accHeight, columnAt_eq _hs, geomSum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
  grind

theorem accImbalance_geomSum {A sigma lam h0 : Rat}
    (_hs : sigma ≠ 0) (n : Nat) :
    accImbalance A sigma lam h0 n
      = imbalance A sigma h0 * geomSum (1 - lam) n := by
  simp only [accImbalance, imbalance_closed _hs, geomSum, ← Finset.sum_mul]
  grind

/-! ## Gain regimes and the two-cycle

`lam` is the gain. The deviation factor is `1 - lam`:
nonexpansion without sign change for `0 ≤ lam ≤ 1`,
overshoot with contraction for `1 < lam < 2`, an exact
two-cycle from nonequilibrium at `lam = 2`, and sign-alternating growth for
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
    have hmpos : 0 < rampWidth s0 d m := by
      have hmono := rampWidth_mono (s0 := s0) (show 0 ≤ d by grind) hm
      grind
    exact (height_lt_demand_iff hmpos _hD).mpr hstay

/-- At update `n`, feed the sampled width into the pressure imbalance. -/
@[expose] def rampColumnAt (A s0 d lam h0 : Rat) : Nat → Rat
  | 0 => h0
  | n + 1 => columnStep A (rampWidth s0 d n) lam (rampColumnAt A s0 d lam h0 n)

private theorem ramp_positive {s0 d : Rat} (hs0 : 0 < s0) (hd : 0 < d) (n : Nat) :
    0 < rampWidth s0 d n := by
  have hw := rampWidth_mono (s0 := s0) (show 0 ≤ d by grind) (Nat.zero_le n)
  rw [rampWidth_zero] at hw
  grind

private theorem ramp_above_next {A s0 d lam h0 : Rat}
    (hA : 0 < A) (hs0 : 0 < s0) (hd : 0 < d) (hlam : 0 < lam) (hle : lam ≤ 1)
    (n : Nat) (habove : eqHeight A (rampWidth s0 d n) ≤ rampColumnAt A s0 d lam h0 n) :
    eqHeight A (rampWidth s0 d (n + 1)) < rampColumnAt A s0 d lam h0 (n + 1) := by
  have hs := ramp_positive hs0 hd n
  have hfall := height_antitone_width (A := A) hA hs
    (show rampWidth s0 d n < rampWidth s0 d (n + 1) by rw [rampWidth_succ]; grind)
  have hstep : eqHeight A (rampWidth s0 d n) ≤ rampColumnAt A s0 d lam h0 (n + 1) := by
    change _ ≤ columnStep _ _ _ _
    rcases lt_or_eq_of_le habove with h | h
    · exact (columnStep_between_above hs hlam hle h).1
    · rw [← h, columnStep_fixed (ne_zero_of_pos hs)]
  exact lt_of_lt_of_le hfall hstep

private theorem ramp_eventually_above {A s0 d lam h0 : Rat}
    (hA : 0 < A) (hs0 : 0 < s0) (hd : 0 < d) (hlam : 0 < lam) (hle : lam ≤ 1)
    (hh0 : 0 ≤ h0) :
    ∃ n, eqHeight A (rampWidth s0 d n) < rampColumnAt A s0 d lam h0 n := by
  by_contra hnone
  have hbelow (n : Nat) : rampColumnAt A s0 d lam h0 n ≤ eqHeight A (rampWidth s0 d n) :=
    le_of_not_gt fun h => hnone ⟨n, h⟩
  let first := rampColumnAt A s0 d lam h0 1
  have hfirst : 0 < first := by
    change 0 < columnStep A (rampWidth s0 d 0) lam h0
    rw [rampWidth_zero]
    have htarget := eqHeight_pos hA hs0
    have hstep := columnStep_deviation (A := A) (lam := lam) (h := h0) (ne_zero_of_pos hs0)
    have hforce := mul_pos_rat hlam htarget
    have hinert := mul_nonneg_rat (show 0 ≤ 1 - lam by grind) hh0
    grind
  have hfirst_le : ∀ n : Nat, first ≤ rampColumnAt A s0 d lam h0 (n + 1) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      apply le_trans ih
      change _ ≤ columnStep A (rampWidth s0 d (k + 1)) lam _
      have hs := ramp_positive hs0 hd (k + 1)
      rcases lt_or_eq_of_le (hbelow (k + 1)) with hb | he
      · exact le_of_lt (columnStep_toward hs hlam hle hb).1
      · rw [he, columnStep_fixed (ne_zero_of_pos hs)]
  obtain ⟨n, hn⟩ := ramp_crossing (s0 := s0) (c := critWidth A first) hd
  have hn' := ramp_stays_past (show 0 ≤ d by grind) (Nat.le_succ n) hn
  have hlt := (height_lt_demand_iff (ramp_positive hs0 hd (n + 1)) hfirst).mpr hn'
  exact (not_lt_of_ge ((hfirst_le n).trans (hbelow (n + 1)))) hlt

/-- Under widening, a column at or above its current equilibrium stays above
later equilibria. Any nonnegative start reaches that strict regime in finite
time and then decreases at every sampled update. -/
theorem widening_column_eventual_retreat {A s0 d lam h0 : Rat}
    (hA : 0 < A) (hs0 : 0 < s0) (hd : 0 < d) (hlam : 0 < lam) (hle : lam ≤ 1)
    (hh0 : 0 ≤ h0) :
    (∀ n : Nat, eqHeight A (rampWidth s0 d n) ≤ rampColumnAt A s0 d lam h0 n →
      eqHeight A (rampWidth s0 d (n + 1)) < rampColumnAt A s0 d lam h0 (n + 1)) ∧
    ∃ n : Nat, ∀ k : Nat, n ≤ k →
      eqHeight A (rampWidth s0 d k) < rampColumnAt A s0 d lam h0 k ∧
        rampColumnAt A s0 d lam h0 (k + 1) < rampColumnAt A s0 d lam h0 k := by
  refine ⟨ramp_above_next hA hs0 hd hlam hle, ?_⟩
  obtain ⟨n, hn⟩ := ramp_eventually_above hA hs0 hd hlam hle hh0
  have habove : ∀ j : Nat, eqHeight A (rampWidth s0 d (n + j)) <
      rampColumnAt A s0 d lam h0 (n + j) := by
    intro j
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      exact ramp_above_next hA hs0 hd hlam hle (n + j) (le_of_lt ih)
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.le.dest hk
  exact ⟨habove j, (columnStep_between_above
    (ramp_positive hs0 hd (n + j)) hlam hle (habove j)).2⟩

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
  exact ⟨fun n => deviation_closed _hs n, fun n => imbalance_closed _hs n,
    fun n => columnAt_fixed _hs n, fun n => columnAt_zero_lam A sigma h0 n,
    fun n hn => columnAt_one_lam _hs hn, fun n => columnAt_eq_relaxIter _hs n,
    fun n => (gain_two_cycle _hs n).1, (gain_two_cycle _hs 0).2⟩

theorem direction_evolution {A sigma lam h0 D s0 d : Rat} (hs : 0 < sigma) :
    (0 ≤ lam → lam ≤ 1 → ∀ n : Nat, h0 ≤ eqHeight A sigma →
      h0 ≤ columnAt A sigma lam h0 n ∧ columnAt A sigma lam h0 n ≤ eqHeight A sigma) ∧
    (0 ≤ lam → lam ≤ 1 → ∀ n : Nat, eqHeight A sigma ≤ h0 →
      eqHeight A sigma ≤ columnAt A sigma lam h0 n ∧ columnAt A sigma lam h0 n ≤ h0) ∧
    (0 < d → ∃ n : Nat, critWidth A D < rampWidth s0 d n) ∧
    (0 ≤ d → ∀ m n : Nat, m ≤ n → critWidth A D < rampWidth s0 d m →
      critWidth A D < rampWidth s0 d n) ∧
    (1 < lam → h0 < eqHeight A sigma → eqHeight A sigma < columnStep A sigma lam h0) ∧
    (lam < 0 → h0 < eqHeight A sigma → columnStep A sigma lam h0 < h0) ∧
    (0 < A → 0 < D → 0 < d → ∃ n : Nat, 0 < rampWidth s0 d n ∧
      critWidth A D < rampWidth s0 d n ∧ eqHeight A (rampWidth s0 d n) < D ∧
      ∀ m : Nat, n ≤ m → eqHeight A (rampWidth s0 d m) < D) := by
  refine ⟨fun h0 h1 n h => columnAt_bounds (ne_zero_of_pos hs) h0 h1 n h,
    fun h0 h1 n h => columnAt_bounds_above (ne_zero_of_pos hs) h0 h1 n h,
    fun hd => ramp_crossing hd, fun hd _ _ h => ramp_stays_past hd h,
    fun hlam => step_overshoot (ne_zero_of_pos hs) hlam, fun hlam => step_away hs hlam,
    fun hA hD hd => width_ramp_height_crossing hA hD hd⟩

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
  exact ⟨fun n => accHeight_closed _hs _hlam n, fun n => accImbalance_closed _hs _hlam n,
    fun n => accHeight_succ A sigma lam h0 n, fun n => accImbalance_succ A sigma lam h0 n,
    fun n => geomSum_closed _hlam n, fun n => accHeight_geomSum _hs n,
    fun n => accImbalance_geomSum _hs n⟩

end

end LeanPool.CapillaryRiseInterface
