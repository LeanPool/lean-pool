/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.FabryPerotInterface.Basic

/-! # Fabry-Perot interface: ramps and accumulation

Specified dynamics only. A width ramp raises the
width step by step: the trough rises and contrast
falls at every step, the ramp crosses the critical
width in finite steps and stays past it, and from
there the half-maximum crossing is dead, the whole
fringe above half maximum, while the peak stays
pinned at one. A phase ramp lowers transmission
step by step, crosses below half maximum in finite
steps and stays, can jump over exact half maximum
when the step straddles it, and never reaches half
maximum inside the phase range once width has
killed the crossing; that bounded attainment is
characterized, not assumed. Accumulated reciprocal
transmission and accumulated width have exact
quadratic closed forms. Candidate model only. No
added numbers: starts, steps, and bounds are
declared inputs.
-/

namespace LeanPool.FabryPerotInterface

public section

/-- Width ramp: start plus step count times step. -/
@[expose] def widthRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d
/-- Phase-load ramp. -/
@[expose] def phaseRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d
/-- Accumulated reciprocal transmission over the
first `n` phase-ramp steps. -/
@[expose] def accumInv (F H sigma s0 d : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumInv F H sigma s0 d n
      + invTrans F H sigma (phaseRamp s0 d n)
/-- Accumulated width over the first `n` width-ramp
steps. -/
@[expose] def accumWidth (s0 d : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumWidth s0 d n + widthRamp s0 d n
/-- Accumulated transmission change over the first
`n` phase-ramp steps. -/
@[expose] def accumDiff (F H sigma s0 d : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumDiff F H sigma s0 d n
      + (transmit F H sigma (phaseRamp s0 d (n + 1))
        - transmit F H sigma (phaseRamp s0 d n))

theorem nat_cast_succ (n : Nat) :
    (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp

theorem widthRamp_step (s0 d : Rat) (n : Nat) :
    widthRamp s0 d (n + 1) = widthRamp s0 d n + d := by
  unfold widthRamp
  rw [nat_cast_succ]; grind

theorem phaseRamp_step (s0 d : Rat) (n : Nat) :
    phaseRamp s0 d (n + 1) = phaseRamp s0 d n + d := by
  unfold phaseRamp
  rw [nat_cast_succ]; grind

theorem widthRamp_nonneg {s0 d : Rat} (hs0 : 0 ≤ s0)
    (hd : 0 ≤ d) (n : Nat) : 0 ≤ widthRamp s0 d n := by
  unfold widthRamp
  have hn := nat_cast_nonneg n
  have h := Rat.mul_nonneg hn hd
  grind

theorem phaseRamp_nonneg {s0 d : Rat} (hs0 : 0 ≤ s0)
    (hd : 0 ≤ d) (n : Nat) : 0 ≤ phaseRamp s0 d n := by
  unfold phaseRamp
  have hn := nat_cast_nonneg n
  have h := Rat.mul_nonneg hn hd
  grind

theorem nat_cast_le {n m : Nat} (h : n ≤ m) :
    (n : Rat) ≤ m := by
  have h2 : ((n : Int) : Rat) ≤ ((m : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr (by omega)
  have e1 : ((n : Int) : Rat) = (n : Rat) := rfl
  have e2 : ((m : Int) : Rat) = (m : Rat) := rfl
  grind

theorem widthRamp_mono {s0 d : Rat} (hd : 0 ≤ d)
    {n m : Nat} (h : n ≤ m) :
    widthRamp s0 d n ≤ widthRamp s0 d m := by
  unfold widthRamp
  have hcast := nat_cast_le h
  have hprod := Rat.mul_nonneg
    (show (0 : Rat) ≤ (m : Rat) - n by grind) hd
  grind

theorem phaseRamp_mono {s0 d : Rat} (hd : 0 ≤ d)
    {n m : Nat} (h : n ≤ m) :
    phaseRamp s0 d n ≤ phaseRamp s0 d m := by
  unfold phaseRamp
  have hcast := nat_cast_le h
  have hprod := Rat.mul_nonneg
    (show (0 : Rat) ≤ (m : Rat) - n by grind) hd
  grind

theorem exists_widthRamp_gt {s0 d x : Rat} (hd : 0 < d) :
    ∃ n : Nat, x < widthRamp s0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - s0) / d)
  refine ⟨n, ?_⟩
  unfold widthRamp
  rw [Rat.div_lt_iff hd] at hn
  grind

theorem exists_phaseRamp_gt {s0 d x : Rat} (hd : 0 < d) :
    ∃ n : Nat, x < phaseRamp s0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - s0) / d)
  refine ⟨n, ?_⟩
  unfold phaseRamp
  rw [Rat.div_lt_iff hd] at hn
  grind

theorem accumInv_closed (F H sigma s0 d : Rat) (n : Nat) :
    accumInv F H sigma s0 d n
      = n * (1 + effF F H sigma * s0)
        + effF F H sigma * d * ((n : Rat) * (n - 1) / 2) := by
  induction n with
  | zero => unfold accumInv; grind
  | succ k ih =>
    unfold accumInv invTrans phaseRamp
    rw [ih, nat_cast_succ]
    grind

theorem accumWidth_closed (s0 d : Rat) (n : Nat) :
    accumWidth s0 d n
      = n * s0 + d * ((n : Rat) * (n - 1) / 2) := by
  induction n with
  | zero => unfold accumWidth; grind
  | succ k ih =>
    unfold accumWidth widthRamp
    rw [ih, nat_cast_succ]
    grind

theorem accumDiff_telescope (F H sigma s0 d : Rat)
    (n : Nat) :
    accumDiff F H sigma s0 d n
      = transmit F H sigma (phaseRamp s0 d n)
        - transmit F H sigma s0 := by
  induction n with
  | zero =>
    unfold accumDiff phaseRamp
    grind
  | succ k ih =>
    unfold accumDiff
    rw [ih]
    grind

theorem accumInv_ge_nat {F H sigma s0 d : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hs0 : 0 ≤ s0) (hd : 0 ≤ d) (n : Nat) :
    (n : Rat) ≤ accumInv F H sigma s0 d n := by
  induction n with
  | zero => unfold accumInv; grind
  | succ k ih =>
    unfold accumInv
    rw [nat_cast_succ]
    have he := effF_pos hF hH hs
    have hphase := phaseRamp_nonneg hs0 hd k
    have hprod := Rat.mul_nonneg
      (show (0 : Rat) ≤ effF F H sigma by grind) hphase
    unfold invTrans
    grind

theorem width_ramp_evolution {F H s0 d : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs0 : 0 ≤ s0)
    (hd : 0 < d) :
    (∀ n : Nat, trough F H (widthRamp s0 d n)
        < trough F H (widthRamp s0 d (n + 1)))
      ∧ (∀ n : Nat, contrast F H (widthRamp s0 d (n + 1))
          < contrast F H (widthRamp s0 d n))
      ∧ (∀ n : Nat, transmit F H (widthRamp s0 d n) 0 = 1)
      ∧ (∃ n : Nat, critSigma F H < widthRamp s0 d n
          ∧ ∀ m : Nat, n ≤ m →
            critSigma F H < widthRamp s0 d m
            ∧ 1 / 2 < trough F H (widthRamp s0 d m))
      ∧ (∀ n : Nat, widthRamp s0 d n ≤ critSigma F H →
          trough F H (widthRamp s0 d n) ≤ 1 / 2) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => transmit_peak,
    ?_, fun n hn => ?_⟩
  · apply trough_strictMono_sigma hF hH
      (widthRamp_nonneg hs0 (by grind) n)
    rw [widthRamp_step]; grind
  · apply contrast_strictAnti_sigma hF hH
      (widthRamp_nonneg hs0 (by grind) n)
    rw [widthRamp_step]; grind
  · obtain ⟨n, hn⟩ := exists_widthRamp_gt (s0 := s0)
      (d := d) (x := critSigma F H) hd
    refine ⟨n, hn, fun m hm => ⟨?_, ?_⟩⟩
    · have hmono := widthRamp_mono (s0 := s0) (d := d)
        (by grind : (0 : Rat) ≤ d)
        hm
      grind
    · have hmono := widthRamp_mono (s0 := s0) (d := d)
        (by grind : (0 : Rat) ≤ d)
        hm
      have hcrit : critSigma F H < widthRamp s0 d m := by
        grind
      exact (trough_gt_half_iff hF hH
        (widthRamp_nonneg hs0 (by grind) m)).mpr hcrit
  · exact (trough_le_half_iff hF hH
      (widthRamp_nonneg hs0 (by grind) n)).mpr hn

theorem phase_ramp_evolution {F H sigma s0 d : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hs0 : 0 ≤ s0) (hd : 0 < d) :
    (∀ n : Nat, transmit F H sigma (phaseRamp s0 d (n + 1))
        < transmit F H sigma (phaseRamp s0 d n))
      ∧ (∃ n : Nat, halfS F H sigma < phaseRamp s0 d n
          ∧ ∀ m : Nat, n ≤ m →
            transmit F H sigma (phaseRamp s0 d m) < 1 / 2)
      ∧ (critSigma F H < sigma → ∀ s : Rat, 0 ≤ s →
          s ≤ 1 → 1 / 2 < transmit F H sigma s)
      ∧ (∀ n : Nat, phaseRamp s0 d n < halfS F H sigma →
          halfS F H sigma < phaseRamp s0 d (n + 1) →
          1 / 2 < transmit F H sigma (phaseRamp s0 d n)
          ∧ transmit F H sigma (phaseRamp s0 d (n + 1))
            < 1 / 2
          ∧ transmit F H sigma (phaseRamp s0 d n) ≠ 1 / 2
          ∧ transmit F H sigma (phaseRamp s0 d (n + 1))
            ≠ 1 / 2)
      ∧ (∀ n : Nat, phaseRamp s0 d n = halfS F H sigma →
          transmit F H sigma (phaseRamp s0 d n) = 1 / 2)
      ∧ (∀ s : Rat, 0 ≤ s → s ≤ 1 →
          transmit F H sigma s < 1 / 2 →
          sigma < critSigma F H) := by
  have he := effF_pos hF hH hs
  refine ⟨fun n => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply transmit_strictAnti_s hF hH hs
      (phaseRamp_nonneg hs0 (by grind) n)
    rw [phaseRamp_step]; grind
  · obtain ⟨n, hn⟩ := exists_phaseRamp_gt (s0 := s0)
      (d := d) (x := halfS F H sigma) hd
    refine ⟨n, hn, fun m hm => ?_⟩
    have hmono := phaseRamp_mono (s0 := s0) (d := d)
      (by grind : (0 : Rat) ≤ d)
      hm
    have hgt : halfS F H sigma < phaseRamp s0 d m := by
      grind
    have hhalf := transmit_halfS hF hH hs
    have hlt := transmit_strictAnti_s hF hH hs
      (by have := halfS_pos hF hH hs; grind) hgt
    grind
  · intro hcrit s hv hv1
    have htr := (trough_gt_half_iff hF hH hs).mpr hcrit
    have hle : trough F H sigma
        ≤ transmit F H sigma s := by
      unfold trough
      exact transmit_anti_s hF hH hs hv hv1
    grind
  · intro n hlt hgt
    have hhalf := transmit_halfS hF hH hs
    have h1 := transmit_strictAnti_s hF hH hs
      (phaseRamp_nonneg hs0 (by grind) n) hlt
    have h2 := transmit_strictAnti_s hF hH hs
      (by have := halfS_pos hF hH hs; grind) hgt
    refine ⟨by grind, by grind, by grind, by grind⟩
  · intro n hn
    rw [hn]
    exact transmit_halfS hF hH hs
  · intro s hv hv1 hlt
    unfold transmit at hlt
    have h2 := (airy_gt_half_iff he hv)
    have h3 : 1 < effF F H sigma * s := by
      by_cases hc : 1 < effF F H sigma * s
      · exact hc
      · by_cases heq : effF F H sigma * s = 1
        · have heq2 := (airy_half_iff he hv).mpr heq
          grind
        · have h6 : 1 / 2 < airy (effF F H sigma) s :=
            h2.mpr (by grind)
          grind
    have h4 : 1 < effF F H sigma := by
      by_cases hc : 1 < effF F H sigma
      · exact hc
      · have h5 := Rat.mul_nonneg
          (show (0 : Rat) ≤ effF F H sigma by grind)
          (show (0 : Rat) ≤ 1 - s by grind)
        have h6 : effF F H sigma * s
            ≤ effF F H sigma := by grind
        grind
    have h5 := halfMargin_sign hF hH hs
    have h6 : 0 < halfMargin F H sigma := by
      unfold halfMargin; grind
    exact h5.1.mp h6

theorem accumulation_exact {F H sigma s0 d bound : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hs0 : 0 ≤ s0) (hd : 0 < d) :
    (∀ n : Nat, accumInv F H sigma s0 d n
        = n * (1 + effF F H sigma * s0)
          + effF F H sigma * d
            * ((n : Rat) * (n - 1) / 2))
      ∧ (∀ n : Nat, accumWidth s0 d n
          = n * s0 + d * ((n : Rat) * (n - 1) / 2))
      ∧ (∀ n : Nat, accumDiff F H sigma s0 d n
          = transmit F H sigma (phaseRamp s0 d n)
            - transmit F H sigma s0)
      ∧ (∃ n : Nat, bound < accumInv F H sigma s0 d n)
      ∧ (∃ n : Nat, bound < widthRamp s0 d n) := by
  refine ⟨fun n => accumInv_closed F H sigma s0 d n,
    fun n => accumWidth_closed s0 d n,
    fun n => accumDiff_telescope F H sigma s0 d n, ?_,
    exists_widthRamp_gt hd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  exact ⟨n, by
    have hge := accumInv_ge_nat hF hH hs hs0
      (show (0 : Rat) ≤ d by grind) n
    grind⟩
