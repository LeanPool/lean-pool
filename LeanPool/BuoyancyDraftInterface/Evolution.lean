/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BuoyancyDraftInterface.Basic

/-! # Buoyancy draft: imbalance-driven evolution

The draft step is driven by the force imbalance itself; geometric
deviation and imbalance closed forms, pinned balance at the fixed point,
bounds between start and equilibrium at admissible rates, overshoot,
retreat, accumulation closed forms, and finite-step width-ramp crossing
of the critical width are theorems. Declared model dynamics, separate
from physical interpretation. Candidate only, declared inputs only, no
added numbers.
-/

namespace LeanPool.BuoyancyDraftInterface

public section
/-- Draft depth after n imbalance-driven steps. -/
@[expose] def draftAt (a c f H sigma lam d0 : Rat) :
    Nat → Rat
  | 0 => d0
  | n + 1 => draftStep a c f H sigma lam
      (draftAt a c f H sigma lam d0 n)

/-- Accumulated draft over the first n steps. -/
@[expose] def accDraft (a c f H sigma lam d0 : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => accDraft a c f H sigma lam d0 n +
      draftAt a c f H sigma lam d0 n

/-- Accumulated imbalance over the first n steps. -/
@[expose] def accImbalance (a c f H sigma lam d0 : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => accImbalance a c f H sigma lam d0 n +
      imbalance a c f H sigma
        (draftAt a c f H sigma lam d0 n)

/-- Accumulated ramp width over the first n steps. -/
@[expose] def accWidth (s0 delta : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accWidth s0 delta n + widthRamp s0 delta n

theorem draftAt_zero (a c f H sigma lam d0 : Rat) :
    draftAt a c f H sigma lam d0 0 = d0 := rfl

theorem draftAt_succ (a c f H sigma lam d0 : Rat)
    (n : Nat) :
    draftAt a c f H sigma lam d0 (n + 1)
      = draftStep a c f H sigma lam
        (draftAt a c f H sigma lam d0 n) := rfl

theorem deviation_closed {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (n : Nat) :
    draftAt a c f H sigma lam d0 n - draft a c f H sigma
      = (1 - lam) ^ n * (d0 - draft a c f H sigma) := by
  induction n with
  | zero => rw [draftAt_zero]; grind
  | succ k ih =>
    rw [draftAt_succ, draftStep_deviation _hf, ih]
    have h : (1 - lam) ^ (k + 1)
        = (1 - lam) ^ k * (1 - lam) := by grind
    rw [h]; grind

theorem draftAt_eq {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (n : Nat) :
    draftAt a c f H sigma lam d0 n
      = draft a c f H sigma +
        (1 - lam) ^ n * (d0 - draft a c f H sigma) := by
  have hdev := deviation_closed (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) (lam := lam) (d0 := d0) _hf n
  grind

theorem imbalance_closed {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (n : Nat) :
    imbalance a c f H sigma
        (draftAt a c f H sigma lam d0 n)
      = (1 - lam) ^ n * imbalance a c f H sigma d0 := by
  rw [imbalance_eq _hf, imbalance_eq _hf]
  have hdev := deviation_closed (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) (lam := lam) (d0 := d0) _hf n
  grind

theorem draftAt_fixed {a c f H sigma lam : Rat}
    (_hf : f ≠ 0) (n : Nat) :
    draftAt a c f H sigma lam (draft a c f H sigma) n
      = draft a c f H sigma := by
  have := draftAt_eq (a := a) (c := c) (f := f) (H := H)
    (sigma := sigma) (lam := lam)
    (d0 := draft a c f H sigma) _hf n
  grind

theorem draftAt_zero_lam (a c f H sigma d0 : Rat)
    (n : Nat) : draftAt a c f H sigma 0 d0 n = d0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [draftAt_succ, ih, draftStep_zero_lam]

theorem draftAt_one_lam {a c f H sigma d0 : Rat}
    (_hf : f ≠ 0) {n : Nat} (_hn : 1 ≤ n) :
    draftAt a c f H sigma 1 d0 n = draft a c f H sigma := by
  have h := draftAt_eq (a := a) (c := c) (f := f) (H := H)
    (sigma := sigma) (lam := 1) (d0 := d0) _hf n
  have hpow : (1 - (1:Rat)) ^ n = 0 := by
    cases n with
    | zero => omega
    | succ k =>
      have e : (1 - (1:Rat)) ^ (k + 1)
          = (1 - (1:Rat)) ^ k * (1 - 1) := by grind
      rw [e]; grind
  rw [hpow] at h
  grind

theorem draftAt_bounds {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (n : Nat) (_hle : d0 ≤ draft a c f H sigma) :
    d0 ≤ draftAt a c f H sigma lam d0 n ∧
      draftAt a c f H sigma lam d0 n
        ≤ draft a c f H sigma := by
  have hdev := deviation_closed (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) (lam := lam) (d0 := d0) _hf n
  have hr0 : (0:Rat) ≤ 1 - lam := by grind
  have hr1 : (1:Rat) - lam ≤ 1 := by grind
  have hpow := pow_nonneg_rat hr0 n
  have hpow1 := pow_le_one_rat hr0 hr1 n
  constructor
  · have hprod : 0 ≤ (1 - (1 - lam) ^ n) *
        (draft a c f H sigma - d0) :=
      mul_nonneg_rat (by grind) (by grind)
    grind
  · have hprod : (1 - lam) ^ n *
        (d0 - draft a c f H sigma) ≤ 0 := by
      have := mul_nonneg_rat hpow
        (show (0:Rat) ≤ draft a c f H sigma - d0 by grind)
      grind
    grind

theorem draftAt_bounds_above {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (n : Nat) (_hle : draft a c f H sigma ≤ d0) :
    draft a c f H sigma
        ≤ draftAt a c f H sigma lam d0 n ∧
      draftAt a c f H sigma lam d0 n ≤ d0 := by
  have hdev := deviation_closed (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) (lam := lam) (d0 := d0) _hf n
  have hr0 : (0:Rat) ≤ 1 - lam := by grind
  have hr1 : (1:Rat) - lam ≤ 1 := by grind
  have hpow := pow_nonneg_rat hr0 n
  have hpow1 := pow_le_one_rat hr0 hr1 n
  constructor
  · have := mul_nonneg_rat hpow
      (show (0:Rat) ≤ d0 - draft a c f H sigma by grind)
    grind
  · have hprod : 0 ≤ (1 - (1 - lam) ^ n) *
        (d0 - draft a c f H sigma) :=
      mul_nonneg_rat (by grind) (by grind)
    grind

theorem accDraft_succ (a c f H sigma lam d0 : Rat)
    (n : Nat) :
    accDraft a c f H sigma lam d0 (n + 1)
      = accDraft a c f H sigma lam d0 n +
        draftAt a c f H sigma lam d0 n := rfl

theorem accImbalance_succ (a c f H sigma lam d0 : Rat)
    (n : Nat) :
    accImbalance a c f H sigma lam d0 (n + 1)
      = accImbalance a c f H sigma lam d0 n +
        imbalance a c f H sigma
          (draftAt a c f H sigma lam d0 n) := rfl

theorem accDraft_closed {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accDraft a c f H sigma lam d0 n
      = n * draft a c f H sigma +
        (d0 - draft a c f H sigma) *
          (1 - (1 - lam) ^ n) / lam := by
  induction n with
  | zero => grind [accDraft]
  | succ k ih =>
    rw [accDraft_succ, ih, draftAt_eq _hf k, nat_cast_succ]
    have h : (1 - lam) ^ (k + 1)
        = (1 - lam) ^ k * (1 - lam) := by grind
    rw [h]; grind

theorem accImbalance_closed {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (_hlam : lam ≠ 0) (n : Nat) :
    accImbalance a c f H sigma lam d0 n
      = imbalance a c f H sigma d0 *
          (1 - (1 - lam) ^ n) / lam := by
  induction n with
  | zero => grind [accImbalance]
  | succ k ih =>
    rw [accImbalance_succ, ih, imbalance_closed _hf k]
    have h : (1 - lam) ^ (k + 1)
        = (1 - lam) ^ k * (1 - lam) := by grind
    rw [h]; grind

theorem accWidth_succ (s0 delta : Rat) (n : Nat) :
    accWidth s0 delta (n + 1)
      = accWidth s0 delta n + widthRamp s0 delta n := rfl

theorem accWidth_closed (s0 delta : Rat) (n : Nat) :
    accWidth s0 delta n
      = n * s0 + delta * ((n : Rat) * ((n : Rat) - 1) / 2) := by
  induction n with
  | zero => grind [accWidth]
  | succ k ih =>
    rw [accWidth_succ, ih]
    unfold widthRamp
    rw [nat_cast_succ]
    grind

theorem ramp_crossing {s0 delta t : Rat} (_hd : 0 < delta) :
    ∃ n : Nat, t < widthRamp s0 delta n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - s0) / delta)
  refine ⟨n, ?_⟩
  unfold widthRamp
  have hmul := (Rat.div_lt_iff _hd).mp hn
  grind

theorem ramp_stays_past {s0 delta t : Rat}
    (_hd : 0 ≤ delta) {m n : Nat} (_h : m ≤ n)
    (_hc : t < widthRamp s0 delta m) :
    t < widthRamp s0 delta n := by
  have hmono : widthRamp s0 delta m
      ≤ widthRamp s0 delta n := widthRamp_mono _hd _h
  grind

theorem step_overshoot {a c f H sigma lam d : Rat}
    (_hf : f ≠ 0) (_hlam : 1 < lam)
    (_h : d < draft a c f H sigma) :
    draft a c f H sigma
      < draftStep a c f H sigma lam d := by
  have hdev := draftStep_deviation (a := a) (c := c)
    (f := f) (H := H) (sigma := sigma) (lam := lam)
    (d := d) _hf
  have hprod : 0 < (1 - lam) * (d - draft a c f H sigma) := by
    have := mul_pos_rat (show (0:Rat) < lam - 1 by grind)
      (show (0:Rat) < draft a c f H sigma - d by grind)
    grind
  grind

theorem step_away {a c f H sigma lam d : Rat}
    (_hf : 0 < f) (_hlam : lam < 0)
    (_h : d < draft a c f H sigma) :
    draftStep a c f H sigma lam d < d := by
  unfold draftStep
  have hpos : 0 < imbalance a c f H sigma d :=
    (imbalance_pos_iff _hf).mpr _h
  have hneg : lam * imbalance a c f H sigma d < 0 := by
    have := mul_pos_rat (show (0:Rat) < -lam by grind) hpos
    grind
  have hterm : lam * imbalance a c f H sigma d / f < 0 := by
    rw [Rat.div_lt_iff _hf]; grind
  grind

theorem deviation_step_factor {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (n : Nat) :
    draftAt a c f H sigma lam d0 (n + 1)
        - draft a c f H sigma
      = (1 - lam) *
        (draftAt a c f H sigma lam d0 n
          - draft a c f H sigma) := by
  rw [draftAt_succ, draftStep_deviation _hf]

theorem imbalance_sign_preserved {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (n : Nat) (_hpos : 0 < imbalance a c f H sigma d0) :
    0 ≤ imbalance a c f H sigma
      (draftAt a c f H sigma lam d0 n) := by
  rw [imbalance_closed _hf n]
  exact mul_nonneg_rat
    (pow_nonneg_rat (by grind) n) (by grind)

theorem accDraft_one {a c f H sigma lam d0 : Rat} :
    accDraft a c f H sigma lam d0 1 = d0 := by
  rw [accDraft_succ, draftAt_zero]; grind [accDraft]

/-! ## Main declarations -/

theorem draft_evolution {a c f H sigma lam d0 : Rat} (_hf : f ≠ 0) :
    (∀ n : Nat, draftAt a c f H sigma lam d0 n - draft a c f H sigma = (1 - lam) ^ n * (d0 - draft a c f H sigma)) ∧ (∀ n : Nat, imbalance a c f H sigma (draftAt a c f H sigma lam d0 n) = (1 - lam) ^ n * imbalance a c f H sigma d0) ∧ (∀ n : Nat, draftAt a c f H sigma lam (draft a c f H sigma) n = draft a c f H sigma) ∧ (∀ n : Nat, draftAt a c f H sigma 0 d0 n = d0) ∧ (∀ n : Nat, 1 ≤ n → draftAt a c f H sigma 1 d0 n = draft a c f H sigma) := by
  exact ⟨fun n => deviation_closed _hf n, fun n => imbalance_closed _hf n, fun n => draftAt_fixed _hf n, fun n => draftAt_zero_lam a c f H sigma d0 n, fun n hn => draftAt_one_lam _hf hn⟩

theorem direction_evolution {a c f H sigma lam d0 s0 delta : Rat} (_hf : 0 < f) (_hca : a < c) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1) (_hd : 0 < delta) :
    (∀ n : Nat, d0 ≤ draft a c f H sigma → d0 ≤ draftAt a c f H sigma lam d0 n ∧ draftAt a c f H sigma lam d0 n ≤ draft a c f H sigma) ∧ (∀ n : Nat, draft a c f H sigma ≤ d0 → draft a c f H sigma ≤ draftAt a c f H sigma lam d0 n ∧ draftAt a c f H sigma lam d0 n ≤ d0) ∧ (∃ n : Nat, critWidth a c f H < widthRamp s0 delta n) ∧ (∀ m n : Nat, m ≤ n → critWidth a c f H < widthRamp s0 delta m → critWidth a c f H < widthRamp s0 delta n) ∧ (1 < lam → d0 < draft a c f H sigma → draft a c f H sigma < draftStep a c f H sigma lam d0) ∧ (lam < 0 → d0 < draft a c f H sigma → draftStep a c f H sigma lam d0 < d0) := by
  exact ⟨fun n hle => draftAt_bounds (ne_zero_of_pos _hf) _h0 _h1 n hle, fun n hle => draftAt_bounds_above (ne_zero_of_pos _hf) _h0 _h1 n hle, ramp_crossing _hd, fun m n h hc => ramp_stays_past (by grind) h hc, fun hlam hlt => step_overshoot (ne_zero_of_pos _hf) hlam hlt, fun hlam hlt => step_away _hf hlam hlt⟩

theorem accumulation_exact {a c f H sigma lam d0 s0 delta : Rat} (_hf : f ≠ 0) (_hlam : lam ≠ 0) :
    (∀ n : Nat, accDraft a c f H sigma lam d0 n = n * draft a c f H sigma + (d0 - draft a c f H sigma) * (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat, accImbalance a c f H sigma lam d0 n = imbalance a c f H sigma d0 * (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat, accWidth s0 delta n = n * s0 + delta * ((n : Rat) * ((n : Rat) - 1) / 2)) ∧ (∀ n : Nat, accDraft a c f H sigma lam d0 (n + 1) = accDraft a c f H sigma lam d0 n + draftAt a c f H sigma lam d0 n) := by
  exact ⟨fun n => accDraft_closed _hf _hlam n, fun n => accImbalance_closed _hf _hlam n, fun n => accWidth_closed s0 delta n, fun n => accDraft_succ a c f H sigma lam d0 n⟩
