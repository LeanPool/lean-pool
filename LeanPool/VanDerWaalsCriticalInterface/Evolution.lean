/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.VanDerWaalsCriticalInterface.Basic

/-! # Van der Waals critical interface: evolution

Specified dynamics: width ramps in equal steps,
temperature ramps in equal steps, reduced
temperature ramps across the spinodal bound, and
accumulated width over a ramp. Ramps cross their
critical values in finite steps and stay past them;
the width ramp crosses the critical temperature and
the reduced isotherm slope turns nonpositive along
the spinodal ramp. Candidate model only. No added
numbers: starts and steps are declared inputs.
-/

namespace LeanPool.VanDerWaalsCriticalInterface

public section

/-- Width ramp: start plus step count times increment. -/
@[expose] def sigmaRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d
/-- Temperature ramp. -/
@[expose] def tempRamp (T0 d : Rat) (n : Nat) : Rat :=
  T0 + n * d
/-- Accumulated width over the first n ramp steps. -/
@[expose] def accumSigma (s0 d : Rat) (n : Nat) : Rat :=
  n * s0 + d * n * (n - 1) / 2

theorem sigmaRamp_zero (s0 d : Rat) : sigmaRamp s0 d 0 = s0 := by
  unfold sigmaRamp; grind

theorem sigmaRamp_succ (s0 d : Rat) (n : Nat) :
    sigmaRamp s0 d (n + 1) = sigmaRamp s0 d n + d := by
  unfold sigmaRamp
  have h : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp
  rw [h]; grind

theorem sigmaRamp_mono {s0 d : Rat} (hd : 0 ≤ d) {m n : Nat}
    (h : m ≤ n) : sigmaRamp s0 d m ≤ sigmaRamp s0 d n := by
  unfold sigmaRamp
  have hmn : (m : Rat) ≤ n := by
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; grind
    | succ k ih =>
      by_cases hc : m ≤ k
      · have h1 := ih hc
        have h2 : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
          simp
        rw [h2]; grind
      · have : m = k + 1 := by omega
        subst this; grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hmn hd
  grind

theorem ramp_exceeds {s0 d x : Rat} (hd : 0 < d) :
    ∃ n : Nat, x < s0 + n * d := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - s0) / d)
  refine ⟨n, ?_⟩
  rw [div_lt_iff_of_pos hd] at hn
  have h1 : (x - s0) < n * d := by grind
  grind

theorem accumSigma_zero (s0 d : Rat) : accumSigma s0 d 0 = 0 := by
  unfold accumSigma; grind

theorem accumSigma_succ (s0 d : Rat) (n : Nat) :
    accumSigma s0 d (n + 1)
      = accumSigma s0 d n + sigmaRamp s0 d n := by
  unfold accumSigma sigmaRamp
  have h : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp
  rw [h]; grind

theorem accumSigma_exceeds {s0 d x : Rat} (hs0 : 0 ≤ s0)
    (hd : 0 < d) : ∃ n : Nat, x < accumSigma s0 d n := by
  obtain ⟨m, hm⟩ := ramp_exceeds (s0 := 0) (d := d) (x := x) hd
  refine ⟨m + 2, ?_⟩
  unfold accumSigma
  have hcast : (((m + 2 : Nat)) : Rat) = (m : Rat) + 2 := by
    have h1 : (((m + 2 : Nat)) : Rat)
        = ((m : Rat)) + ((2 : Nat) : Rat) := by simp
    grind
  rw [hcast]
  have hm0 : (0:Rat) ≤ m := nat_cast_nonneg m
  have h1 : x < m * d := by grind
  have h2 : (0:Rat) ≤ (m + 2) * s0 := by
    apply Rat.mul_nonneg _ hs0; grind
  have h3 : m * d ≤ d * (m + 2) * (m + 2 - 1) / 2 := by
    have h4 : (0:Rat) ≤ d * m * m :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) hm0) hm0
    have h5 : (0:Rat) ≤ d * m := Rat.mul_nonneg (by grind) hm0
    grind
  grind

theorem width_ramp_evolution {a b R T s0 d : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) (hs0 : 0 ≤ s0)
    (hd : 0 < d) :
    (∀ n : Nat, critT a b R (sigmaRamp s0 d (n + 1))
        < critT a b R (sigmaRamp s0 d n))
      ∧ (∀ n : Nat, critV b (sigmaRamp s0 d n)
          < critV b (sigmaRamp s0 d (n + 1)))
      ∧ (∃ n : Nat, critSigma a b R T < sigmaRamp s0 d n)
      ∧ (∀ m n : Nat, m ≤ n →
          critSigma a b R T < sigmaRamp s0 d m →
          critSigma a b R T < sigmaRamp s0 d n
            ∧ critT a b R (sigmaRamp s0 d n) < T)
      ∧ (∀ n : Nat, sigmaRamp s0 d n < critSigma a b R T →
          T < critT a b R (sigmaRamp s0 d n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [sigmaRamp_succ]
    have hsn : 0 ≤ sigmaRamp s0 d n := by
      unfold sigmaRamp
      have h1 : (0:Rat) ≤ n * d :=
        Rat.mul_nonneg (nat_cast_nonneg n) (by grind)
      grind
    exact critT_mono ha hb hR hsn (by grind)
  · intro n
    rw [sigmaRamp_succ]
    exact critV_mono (by grind)
  · obtain ⟨n, hn⟩ := ramp_exceeds (s0 := s0) (d := d)
      (x := critSigma a b R T) hd
    exact ⟨n, by unfold sigmaRamp; exact hn⟩
  · intro m n hmn hlt
    have hmono : sigmaRamp s0 d m ≤ sigmaRamp s0 d n :=
      sigmaRamp_mono (by grind : (0:Rat) ≤ d) hmn
    have hsn : 0 ≤ sigmaRamp s0 d n := by
      unfold sigmaRamp
      have h1 : (0:Rat) ≤ n * d :=
        Rat.mul_nonneg (nat_cast_nonneg n) (by grind)
      grind
    refine ⟨by grind, ?_⟩
    exact (supercritical_iff ha hb hR hT hsn).mpr (by grind)
  · intro n hlt
    have hsn : 0 ≤ sigmaRamp s0 d n := by
      unfold sigmaRamp
      have h1 : (0:Rat) ≤ n * d :=
        Rat.mul_nonneg (nat_cast_nonneg n) (by grind)
      grind
    exact (subcritical_iff ha hb hR hT hsn).mpr hlt

theorem temperature_and_spinodal_evolution
    {a b R sigma T0 d Tr0 Vr : Rat} (_ha : 0 < a) (_hb : 0 < b)
    (_hR : 0 < R) (_hs : 0 ≤ sigma) (hd : 0 < d)
    (hVr : 1 / 3 < Vr) :
    (∃ n : Nat, critT a b R sigma < tempRamp T0 d n)
      ∧ (∀ m n : Nat, m ≤ n →
          critT a b R sigma < tempRamp T0 d m →
          critT a b R sigma < tempRamp T0 d n)
      ∧ (∀ n : Nat, margin a b R (tempRamp T0 d (n + 1)) sigma
          = margin a b R (tempRamp T0 d n) sigma - d)
      ∧ (∃ n : Nat, spinBound Vr < tempRamp Tr0 d n)
      ∧ (∀ n : Nat, spinBound Vr ≤ tempRamp Tr0 d n →
          redSlope (tempRamp Tr0 d n) Vr ≤ 0)
      ∧ (∀ n : Nat, tempRamp Tr0 d n < spinBound Vr →
          0 < redSlope (tempRamp Tr0 d n) Vr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := ramp_exceeds (s0 := T0) (d := d)
      (x := critT a b R sigma) hd
    exact ⟨n, by unfold tempRamp; exact hn⟩
  · intro m n hmn hlt
    have hmono : tempRamp T0 d m ≤ tempRamp T0 d n := by
      unfold tempRamp
      have h1 := sigmaRamp_mono (s0 := T0) (d := d)
        (by grind : (0:Rat) ≤ d) hmn
      unfold sigmaRamp at h1
      exact h1
    grind
  · intro n
    unfold margin tempRamp
    have h : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp
    rw [h]; grind
  · obtain ⟨n, hn⟩ := ramp_exceeds (s0 := Tr0) (d := d)
      (x := spinBound Vr) hd
    exact ⟨n, by unfold tempRamp; exact hn⟩
  · intro n hge
    by_cases hc : 0 < redSlope (tempRamp Tr0 d n) Vr
    · exfalso
      have hlt := (spin_slope_pos_iff hVr).mp hc
      grind
    · grind
  · intro n hlt
    exact (spin_slope_pos_iff hVr).mpr hlt

theorem accumulation_exact {s0 d x : Rat} (hs0 : 0 ≤ s0)
    (hd : 0 < d) :
    accumSigma s0 d 0 = 0
      ∧ (∀ n : Nat, accumSigma s0 d (n + 1)
          = accumSigma s0 d n + sigmaRamp s0 d n)
      ∧ (∀ n : Nat, accumSigma s0 d n
          = n * s0 + d * n * (n - 1) / 2)
      ∧ (∃ n : Nat, x < accumSigma s0 d n)
      ∧ (∃ n : Nat, x < sigmaRamp s0 d n)
      ∧ (∀ m n : Nat, m ≤ n →
          sigmaRamp s0 d m ≤ sigmaRamp s0 d n) := by
  refine ⟨accumSigma_zero s0 d,
    fun n => accumSigma_succ s0 d n,
    fun n => rfl,
    accumSigma_exceeds hs0 hd, ?_,
    fun m n h => sigmaRamp_mono (by grind) h⟩
  obtain ⟨n, hn⟩ := ramp_exceeds (s0 := s0) (d := d) (x := x) hd
  exact ⟨n, by unfold sigmaRamp; exact hn⟩
