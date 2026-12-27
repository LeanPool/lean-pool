/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StefanFrontInterface.Basic

/-!
# Stefan front evolution

The constant-input front has exact positions and accumulated heat. For a
varying nonnegative schedule, the first crossing occurs at the first step
whose accumulated heat reaches the critical threshold.
-/

namespace LeanPool.StefanFrontInterface

public section

/-- Accumulated front widths over the first n steps. -/
@[expose] def accumFront (L q s0 : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumFront L q s0 n + frontAt L q s0 n

/-- Triangular numbers as rationals. -/
@[expose] def tri : Nat → Rat
  | 0 => 0
  | n + 1 => tri n + n

theorem frontAt_closed {L q s0 : Rat} (n : Nat) :
    frontAt L q s0 n = s0 + n * stepWidth L q := by
  induction n with
  | zero => simp [frontAt]
  | succ k ih =>
    rw [frontAt_succ, ih, nat_cast_succ]
    grind

theorem heatAt_closed {q : Rat} (n : Nat) :
    heatAt q n = n * q := by
  induction n with
  | zero => simp [heatAt]
  | succ k ih =>
    rw [heatAt_succ, ih, nat_cast_succ]
    grind

theorem pinned_heat_width {L q s0 : Rat} (hL : L ≠ 0)
    (n : Nat) :
    recoveredHeat L s0 (frontAt L q s0 n) = heatAt q n := by
  rw [frontAt_closed, heatAt_closed]
  unfold recoveredHeat stepWidth
  grind

theorem frontAt_mono_step {L q s0 : Rat} (hL : 0 < L)
    (hq : 0 < q) (n : Nat) :
    frontAt L q s0 n < frontAt L q s0 (n + 1) := by
  rw [frontAt_succ]
  have := stepWidth_pos hL hq
  grind

theorem frontAt_anti_step {L q s0 : Rat} (hL : 0 < L)
    (hq : q < 0) (n : Nat) :
    frontAt L q s0 (n + 1) < frontAt L q s0 n := by
  rw [frontAt_succ]
  have := stepWidth_neg hL hq
  grind

theorem frontAt_pinned_step {L s0 : Rat} (n : Nat) :
    frontAt L 0 s0 n = s0 := by
  rw [frontAt_closed]
  unfold stepWidth; grind

theorem frontAt_le_of_le {L q s0 : Rat} (hL : 0 < L)
    (hq : 0 ≤ q) {m n : Nat} (h : m ≤ n) :
    frontAt L q s0 m ≤ frontAt L q s0 n := by
  rw [frontAt_closed, frontAt_closed]
  have hs := stepWidth_nonneg hL hq
  have hcast := nat_cast_le_of_le h
  have := Rat.mul_le_mul_of_nonneg_right hcast hs
  grind

theorem frontAt_lt_of_lt {L q s0 : Rat} (hL : 0 < L)
    (hq : 0 < q) {m n : Nat} (h : m < n) :
    frontAt L q s0 m < frontAt L q s0 n := by
  rw [frontAt_closed, frontAt_closed]
  have hs := stepWidth_pos hL hq
  have hcast := nat_cast_lt_of_lt h
  have hdiff : (0 : Rat) < (n : Rat) - m := by grind
  have := Rat.mul_pos hdiff hs
  grind

theorem front_cross {L q s0 bound : Rat} (hL : 0 < L)
    (hq : 0 < q) :
    ∃ n : Nat, bound < frontAt L q s0 n
      ∧ ∀ m : Nat, n ≤ m → bound < frontAt L q s0 m := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((bound - s0) / stepWidth L q)
  refine ⟨n, ?_, fun m hm => ?_⟩
  · rw [frontAt_closed]
    have hs := stepWidth_pos hL hq
    have h2 : bound - s0 < n * stepWidth L q := by
      have h3 := (div_lt_iff_of_pos hs).mp hn
      grind
    grind
  · have hle : frontAt L q s0 n ≤ frontAt L q s0 m :=
      frontAt_le_of_le hL (by grind) hm
    have hlt : bound < frontAt L q s0 n := by
      rw [frontAt_closed]
      have hs := stepWidth_pos hL hq
      have h2 : bound - s0 < n * stepWidth L q := by
        have h3 := (div_lt_iff_of_pos hs).mp hn
        grind
      grind
    grind

theorem front_retreat_cross {L q s0 bound : Rat}
    (hL : 0 < L) (hq : q < 0) :
    ∃ n : Nat, frontAt L q s0 n < bound
      ∧ ∀ m : Nat, n ≤ m → frontAt L q s0 m < bound := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((s0 - bound) / (-stepWidth L q))
  have hs : 0 < -stepWidth L q := by
    have := stepWidth_neg hL hq; grind
  have hlt : frontAt L q s0 n < bound := by
    rw [frontAt_closed]
    have h2 : s0 - bound < n * (-stepWidth L q) := by
      have h3 := (div_lt_iff_of_pos hs).mp hn
      grind
    grind
  refine ⟨n, hlt, fun m hm => ?_⟩
  rw [frontAt_closed] at hlt
  rw [frontAt_closed]
  have hcast := nat_cast_le_of_le hm
  have hneg : stepWidth L q ≤ 0 := by grind
  have hmul : (m : Rat) * stepWidth L q
      ≤ (n : Rat) * stepWidth L q := by
    have hdiff : (0 : Rat) ≤ (m : Rat) - n := by grind
    have := Rat.mul_nonneg hdiff
      (show (0 : Rat) ≤ -stepWidth L q by grind)
    grind
  grind

theorem tri_two (n : Nat) : 2 * tri n = n * (n - 1) := by
  induction n with
  | zero => show 2 * tri 0 = ((0 : Nat) : Rat) * (((0 : Nat) : Rat) - 1); grind [tri]
  | succ k ih =>
    have e1 : tri (k + 1) = tri k + k := rfl
    rw [e1, nat_cast_succ]
    grind

theorem accumFront_closed {L q s0 : Rat} (n : Nat) :
    accumFront L q s0 n
      = n * s0 + stepWidth L q * tri n := by
  induction n with
  | zero => simp [accumFront, tri]
  | succ k ih =>
    have e1 : accumFront L q s0 (k + 1)
        = accumFront L q s0 k + frontAt L q s0 k := rfl
    have e2 : tri (k + 1) = tri k + k := rfl
    rw [e1, ih, frontAt_closed, e2, nat_cast_succ]
    grind

theorem heatAt_mono {q : Rat} (hq : 0 ≤ q) {m n : Nat}
    (h : m ≤ n) : heatAt q m ≤ heatAt q n := by
  rw [heatAt_closed, heatAt_closed]
  exact Rat.mul_le_mul_of_nonneg_right
    (nat_cast_le_of_le h) hq

theorem frontAt_eq_H_iff {L q H s0 : Rat} (hL : L ≠ 0)
    (n : Nat) :
    frontAt L q s0 n = H ↔ heatAt q n = critHeat L H s0 := by
  constructor
  · intro h
    have hp := pinned_heat_width (L := L) (q := q)
      (s0 := s0) hL n
    rw [h] at hp
    rw [← hp, recoveredHeat_crit]
  · intro h
    have hp := pinned_heat_width (L := L) (q := q)
      (s0 := s0) hL n
    rw [h] at hp
    unfold recoveredHeat critHeat at hp
    grind

theorem meltthrough_heat_ge {L q H s0 : Rat} (hL : 0 < L)
    (n : Nat) (h : H ≤ frontAt L q s0 n) :
    critHeat L H s0 ≤ heatAt q n := by
  have hp := pinned_heat_width (L := L) (q := q)
    (s0 := s0) (ne_zero_of_pos hL) n
  rw [← hp]
  unfold recoveredHeat critHeat
  exact Rat.mul_le_mul_of_nonneg_left
    (show H - s0 ≤ frontAt L q s0 n - s0 by grind)
    (by grind)

-- @main
theorem front_evolution {L q H s0 : Rat} (hL : 0 < L)
    (hq : 0 < q) (hH : 0 < H) (_hlt : s0 < H) :
    (∀ n : Nat, frontAt L q s0 n
      = s0 + n * stepWidth L q)
      ∧ (∀ n : Nat,
        recoveredHeat L s0 (frontAt L q s0 n)
          = heatAt q n)
      ∧ (∀ n : Nat, frontAt L q s0 n
        < frontAt L q s0 (n + 1))
      ∧ (∃ n : Nat, H < frontAt L q s0 n
        ∧ ∀ m : Nat, n ≤ m
          → H < frontAt L q s0 m
            ∧ remaining H (frontAt L q s0 m) < 0
            ∧ 1 < meltFrac H (frontAt L q s0 m))
      ∧ (∀ n : Nat, frontAt L q s0 n < H
        → heatAt q n < critHeat L H s0) := by
  obtain ⟨n, hn1, hn2⟩ := front_cross hL hq
    (s0 := s0) (bound := H)
  refine ⟨fun n => frontAt_closed n,
    fun n => pinned_heat_width (ne_zero_of_pos hL) n,
    fun n => frontAt_mono_step hL hq n,
    ⟨n, hn1, fun m hm => ⟨hn2 m hm,
      remaining_neg.mpr (hn2 m hm),
      (meltFrac_gt_one hH).mpr (hn2 m hm)⟩⟩,
    fun n hn => ?_⟩
  have hp := pinned_heat_width (L := L) (q := q)
    (s0 := s0) (ne_zero_of_pos hL) n
  rw [← hp]
  unfold recoveredHeat critHeat
  have := Rat.mul_pos hL
    (show (0 : Rat) < H - frontAt L q s0 n by grind)
  grind

theorem frontAt_le_start_of_nonpos {L q s0 : Rat} (hL : 0 < L) (hq : q ≤ 0) (n : Nat) :
    frontAt L q s0 n ≤ s0 := by
  rw [frontAt_closed]
  have advance : stepWidth L q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hq hL.le
  have increment := mul_nonpos_of_nonneg_of_nonpos (nat_cast_nonneg n) advance
  grind

-- @main
theorem direction_evolution {L q H s0 bound : Rat}
    (hL : 0 < L) (_hH : 0 < H) (hlt : s0 < H) :
    (q = 0 → ∀ n : Nat, frontAt L q s0 n = s0)
      ∧ (q < 0 → ∃ n : Nat, frontAt L q s0 n < bound
        ∧ ∀ m : Nat, n ≤ m
          → frontAt L q s0 m < bound)
      ∧ (q ≤ 0 → ∀ n : Nat, frontAt L q s0 n ≤ s0)
      ∧ (q ≤ 0 → ∀ n : Nat, frontAt L q s0 n < H)
      ∧ (0 < q → ∃ n : Nat, H < frontAt L q s0 n) := by
  refine ⟨fun h n => by rw [h]; exact frontAt_pinned_step n,
    fun h => front_retreat_cross hL h, frontAt_le_start_of_nonpos hL,
    fun h n => (frontAt_le_start_of_nonpos hL h n).trans_lt hlt, ?_⟩
  intro h
  obtain ⟨n, hn, -⟩ := front_cross hL h (s0 := s0) (bound := H)
  exact ⟨n, hn⟩

-- @main
theorem accumulation_exact {L q s0 : Rat} (hL : L ≠ 0) :
    (∀ n : Nat, heatAt q n = n * q)
      ∧ (∀ n : Nat, accumFront L q s0 n
        = n * s0 + stepWidth L q * tri n)
      ∧ (∀ n : Nat, 2 * tri n = n * (n - 1))
      ∧ (∀ n : Nat,
        recoveredHeat L s0 (frontAt L q s0 n)
          = heatAt q n)
      ∧ (∀ n : Nat, heatAt q (n + 1) - heatAt q n = q)
      ∧ (∀ n : Nat, frontAt L q s0 (n + 1)
        - frontAt L q s0 n = stepWidth L q) := by
  exact ⟨fun n => heatAt_closed n,
    fun n => accumFront_closed n,
    fun n => tri_two n,
    fun n => pinned_heat_width hL n,
    fun n => by rw [heatAt_succ]; grind,
    fun n => by rw [frontAt_succ]; grind⟩

/-- Cumulative heat input before step `n`. -/
@[expose] def scheduledHeat (input : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => scheduledHeat input n + input n

/-- Position of the reduced front under a prescribed heat schedule. -/
@[expose] def scheduledFront (L s0 : Rat) (input : Nat → Rat) (n : Nat) : Rat :=
  s0 + scheduledHeat input n / L

theorem scheduledFront_succ (L s0 : Rat) (input : Nat → Rat) (n : Nat) :
    scheduledFront L s0 input (n + 1) = frontStep L (input n) (scheduledFront L s0 input n) := by
  simp only [scheduledFront, scheduledHeat, frontStep, stepWidth, add_div, add_assoc]

theorem scheduledHeat_mono {input : Nat → Rat} (nonnegative : ∀ k, 0 ≤ input k) :
    Monotone (scheduledHeat input) := by
  apply monotone_nat_of_le_succ
  intro k
  change scheduledHeat input k ≤ scheduledHeat input k + input k
  exact le_add_of_nonneg_right (nonnegative k)

theorem scheduledFront_crossing {L H s0 : Rat} (hL : 0 < L) (input : Nat → Rat) (n : Nat) :
    H ≤ scheduledFront L s0 input n ↔ critHeat L H s0 ≤ scheduledHeat input n := by
  have divide := le_div_iff_of_pos (a := H - s0) (b := scheduledHeat input n) hL
  unfold scheduledFront critHeat
  rw [mul_comm L]
  grind

/-- For nonnegative heat inputs, the front first reaches or crosses the target at step
`n + 1` exactly when the cumulative heat crosses the critical threshold at that step. -/
theorem scheduled_first_passage {L H s0 : Rat} (hL : 0 < L) (input : Nat → Rat)
    (nonnegative : ∀ k, 0 ≤ input k) (n : Nat) :
    ((∀ k ≤ n, scheduledFront L s0 input k < H) ∧ H ≤ scheduledFront L s0 input (n + 1)) ↔
      scheduledHeat input n < critHeat L H s0 ∧ critHeat L H s0 ≤ scheduledHeat input (n + 1) := by
  have below (k : Nat) : scheduledFront L s0 input k < H ↔
      scheduledHeat input k < critHeat L H s0 := by
    simpa only [not_le] using not_congr (scheduledFront_crossing hL input k)
  constructor
  · intro ⟨earlier, crossing⟩
    exact ⟨(below n).mp (earlier n le_rfl), (scheduledFront_crossing hL input (n + 1)).mp crossing⟩
  · intro ⟨earlier, crossing⟩
    refine ⟨fun k hk => (below k).mpr ?_, (scheduledFront_crossing hL input (n + 1)).mpr crossing⟩
    exact lt_of_le_of_lt (scheduledHeat_mono nonnegative hk) earlier

end

end LeanPool.StefanFrontInterface
