/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution
public import LeanPool.StefanFrontInterface.Interval

/-! # Stefan front: attainment and obstruction

Every tolerance is attained in finite steps under
the admissible sign regime, exact arrival is
characterized rather than assumed, and driven
targets are attained inside their true feasible
ranges with uniqueness stated separately.
Candidate only, declared inputs only, no added
numbers.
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
  have e1 := recoveredHeat_widthOfHeat (L := L)
    (s0 := s0) (t := t1) hL
  have e2 := recoveredHeat_widthOfHeat (L := L)
    (s0 := s0) (t := t2) hL
  rw [h1] at e1
  rw [h2] at e2
  grind

theorem driven_width {L s0 target : Rat} (hL : L ≠ 0) :
    ∃ t : Rat, widthOfHeat L s0 t = target
      ∧ ∀ t' : Rat, widthOfHeat L s0 t' = target
        → t' = t :=
  ⟨recoveredHeat L s0 target,
    widthOfHeat_recoveredHeat hL,
    fun _t' h => arrival_unique_heat hL h
      (widthOfHeat_recoveredHeat hL)⟩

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

-- @main
theorem tolerance_attainment {L q H s0 bound eps : Rat}
    (hL : 0 < L) (hq : 0 < q) (heps : 0 < eps) :
    (∃ n : Nat, bound < frontAt L q s0 n)
      ∧ (∃ n : Nat,
        remaining H (frontAt L q s0 n) < eps)
      ∧ (∃ n : Nat, bound < heatAt q n)
      ∧ (∃ L' : Rat, 0 < L' ∧ stepWidth L' q < eps)
      ∧ (q < 0 → ∃ n : Nat, frontAt L q s0 n < bound) := by
  exact ⟨front_exceeds hL hq,
    remaining_below_eps hL hq,
    heat_exceeds hq,
    step_small_of_large_L hq heps,
    fun h => front_below hL h⟩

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
