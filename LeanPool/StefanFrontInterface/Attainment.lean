/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Data.Nat.Find
public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution
public import LeanPool.StefanFrontInterface.Interval

/-!
# Stefan front attainment

With constant positive heat and each advance smaller than ε, a front
starting at or below the target has a sample where the front minus the
target is in [0, ε) and no earlier sample is above the target. Negative input
gives a separate retreat result. Sampled exact arrival corresponds to equality
of cumulative and critical heat at the same step. The algebraic critical-heat
readout gives the target width whether or not a sampled constant pulse lands
on it. The algebraic inverse formulas have their
stated nonzero assumptions, and the positive-advance theorem characterizes
positive latent coefficients for positive delivered heat.
-/

namespace LeanPool.StefanFrontInterface

public section

theorem front_exceeds {L q s0 bound : Rat} (hL : 0 < L)
    (hq : 0 < q) :
    ∃ n : Nat, bound < frontAt L q s0 n := by
  obtain ⟨n, hn, -⟩ := front_cross hL hq
    (s0 := s0) (bound := bound)
  exact ⟨n, hn⟩

theorem front_below {L q s0 bound : Rat} (hL : 0 < L)
    (hq : q < 0) :
    ∃ n : Nat, frontAt L q s0 n < bound := by
  obtain ⟨n, hn, -⟩ := front_retreat_cross hL hq
    (s0 := s0) (bound := bound)
  exact ⟨n, hn⟩

theorem remaining_below_eps {L q H s0 eps : Rat}
    (hL : 0 < L) (hq : 0 < q) :
    ∃ n : Nat, remaining H (frontAt L q s0 n) < eps := by
  obtain ⟨n, hn⟩ := front_exceeds hL hq
    (s0 := s0) (bound := H - eps)
  exact ⟨n, by unfold remaining; grind⟩

theorem heat_exceeds {q bound : Rat} (hq : 0 < q) :
    ∃ n : Nat, bound < heatAt q n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (bound / q)
  refine ⟨n, ?_⟩
  rw [heatAt_closed]
  have h2 : bound < n * q := by
    have h3 := (div_lt_iff_of_pos hq).mp hn
    grind
  exact h2

theorem step_small_of_large_L {q eps : Rat} (hq : 0 < q)
    (heps : 0 < eps) :
    ∃ L : Rat, 0 < L ∧ stepWidth L q < eps := by
  refine ⟨q / eps + 1, by
    have := div_pos_of_pos hq heps; grind, ?_⟩
  unfold stepWidth
  rw [div_lt_iff_of_pos (by
    have := div_pos_of_pos hq heps; grind)]
  have h2 : eps * (q / eps) = q := by grind
  have h3 : eps * (q / eps + 1) = q + eps := by grind
  grind

theorem frontAt_eq_iff_heat {L q H s0 : Rat}
    (hL : L ≠ 0) (n : Nat) :
    frontAt L q s0 n = H
      ↔ heatAt q n = critHeat L H s0 :=
  frontAt_eq_H_iff hL n

theorem no_arrival_of_heat_ne {L q H s0 : Rat}
    (hL : L ≠ 0) (n : Nat)
    (h : heatAt q n ≠ critHeat L H s0) :
    frontAt L q s0 n ≠ H := by
  intro he
  exact h ((frontAt_eq_H_iff hL n).mp he)

theorem arrival_unique_heat {L H s0 t1 t2 : Rat}
    (hL : L ≠ 0)
    (h1 : widthOfHeat L s0 t1 = H)
    (h2 : widthOfHeat L s0 t2 = H) : t1 = t2 := by
  have e1 := width_from_heat (L := L)
    (s0 := s0) (t := t1) hL
  have e2 := width_from_heat (L := L)
    (s0 := s0) (t := t2) hL
  rw [h1] at e1
  rw [h2] at e2
  grind

theorem driven_width {L s0 target : Rat} (hL : L ≠ 0) :
    ∃ t : Rat, widthOfHeat L s0 t = target
      ∧ ∀ t' : Rat, widthOfHeat L s0 t' = target
        → t' = t :=
  ⟨recoveredHeat L s0 target,
    heat_from_width hL,
    fun _t' h => arrival_unique_heat hL h
      (heat_from_width hL)⟩

theorem driven_frac {H target : Rat} (hH : H ≠ 0) :
    ∃ s : Rat, meltFrac H s = target
      ∧ ∀ s' : Rat, meltFrac H s' = target → s' = s := by
  refine ⟨target * H, by unfold meltFrac; grind,
    fun s' h => ?_⟩
  unfold meltFrac at h; grind

theorem driven_remaining {H target : Rat} :
    ∃ s : Rat, remaining H s = target
      ∧ ∀ s' : Rat, remaining H s' = target → s' = s := by
  refine ⟨H - target, by unfold remaining; grind,
    fun s' h => ?_⟩
  unfold remaining at h; grind

theorem driven_advance {q target : Rat} (hq : q ≠ 0)
    (ht : target ≠ 0) :
    ∃ L : Rat, L ≠ 0 ∧ stepWidth L q = target
      ∧ ∀ L' : Rat, L' ≠ 0 → stepWidth L' q = target
        → L' = L := by
  refine ⟨q / target, by grind, by
    unfold stepWidth; grind, fun L' hL' h => ?_⟩
  unfold stepWidth at h
  grind

theorem first_crossing_tolerance {L q H s0 eps : Rat} (hL : 0 < L) (hq : 0 < q)
    (initial : s0 ≤ H) (fine : stepWidth L q < eps) :
    ∃ n : Nat, (∀ k < n, frontAt L q s0 k ≤ H) ∧
      0 ≤ frontAt L q s0 n - H ∧ frontAt L q s0 n - H < eps := by
  let hit : ∃ n : Nat, H < frontAt L q s0 n := front_exceeds hL hq
  have reached := Nat.find_spec hit
  cases first : Nat.find hit with
  | zero =>
    rw [first, frontAt_zero] at reached
    exact (not_lt_of_ge initial reached).elim
  | succ n =>
    have earlier (k : Nat) (hk : k < n + 1) : frontAt L q s0 k ≤ H :=
      le_of_not_gt (Nat.find_min hit (by simpa only [first] using hk))
    have predecessor := earlier n (Nat.lt_succ_self n)
    rw [first] at reached
    refine ⟨n + 1, earlier, by grind, ?_⟩
    rw [frontAt_succ]
    grind

-- @main
theorem tolerance_attainment {L q H s0 bound eps : Rat} (hL : 0 < L) (heps : 0 < eps) :
    (0 < q → ∃ n : Nat, bound < frontAt L q s0 n)
      ∧ (0 < q → s0 ≤ H → stepWidth L q < eps → ∃ n : Nat,
        (∀ k < n, frontAt L q s0 k ≤ H) ∧ 0 ≤ frontAt L q s0 n - H ∧ frontAt L q s0 n - H < eps)
      ∧ (0 < q → ∃ n : Nat, bound < heatAt q n)
      ∧ (0 < q → ∃ L' : Rat, 0 < L' ∧ stepWidth L' q < eps)
      ∧ (q < 0 → ∃ n : Nat, frontAt L q s0 n < bound) := by
  exact ⟨front_exceeds hL, fun hq initial fine => first_crossing_tolerance hL hq initial fine,
    heat_exceeds, fun hq => step_small_of_large_L hq heps, front_below hL⟩

-- @main
theorem finite_arrival_obstruction {L q H s0 : Rat}
    (hL : 0 < L) (hH : 0 < H) :
    (∀ n : Nat, frontAt L q s0 n = H
      ↔ heatAt q n = critHeat L H s0)
      ∧ (∀ n : Nat, heatAt q n ≠ critHeat L H s0
        → frontAt L q s0 n ≠ H)
      ∧ (stepWidth L q = 0 ↔ q = 0)
      ∧ (meltFrac H s0 = 1 ↔ s0 = H)
      ∧ (remaining H s0 = 0 ↔ s0 = H)
      ∧ (q = 0 → s0 ≠ H
        → ∀ n : Nat, frontAt L q s0 n ≠ H) := by
  refine ⟨fun n => frontAt_eq_H_iff (ne_zero_of_pos hL) n,
    fun n h => no_arrival_of_heat_ne
      (ne_zero_of_pos hL) n h,
    stepWidth_eq_zero (ne_zero_of_pos hL),
    meltFrac_eq_one (ne_zero_of_pos hH),
    remaining_eq_zero,
    fun hq hs n he => ?_⟩
  rw [hq] at he
  rw [frontAt_pinned_step] at he
  exact hs he

-- @main
theorem driven_attainment {L q H s0 target : Rat}
    (hL : L ≠ 0) (hH : H ≠ 0) (hq : q ≠ 0)
    (ht : target ≠ 0) :
    (∃ t : Rat, widthOfHeat L s0 t = target
      ∧ ∀ t' : Rat, widthOfHeat L s0 t' = target
        → t' = t)
      ∧ (∃ s : Rat, meltFrac H s = target
        ∧ ∀ s' : Rat, meltFrac H s' = target
          → s' = s)
      ∧ (∃ s : Rat, remaining H s = target
        ∧ ∀ s' : Rat, remaining H s' = target
          → s' = s)
      ∧ (∃ L' : Rat, L' ≠ 0 ∧ stepWidth L' q = target
        ∧ ∀ L'' : Rat, L'' ≠ 0
          → stepWidth L'' q = target → L'' = L')
      ∧ widthOfHeat L s0 (critHeat L H s0) = H := by
  exact ⟨driven_width hL, driven_frac hH,
    driven_remaining, driven_advance hq ht,
    widthOfHeat_crit hL⟩

/-- A positive prescribed heat input admits a positive latent coefficient for a target advance
exactly when the target advance is positive. -/
theorem positive_advance_feasible {q target : Rat} (hq : 0 < q) :
    (∃ L : Rat, 0 < L ∧ stepWidth L q = target) ↔ 0 < target := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact stepWidth_pos hL hq
  · intro ht
    have positive := div_pos_of_pos hq ht
    refine ⟨q / target, positive, ?_⟩
    exact ((balance_iff positive.ne').mp (div_mul_cancel₀ q ht.ne')).symm

end

end LeanPool.StefanFrontInterface
