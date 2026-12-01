/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Algebra.Order.Ring.Nat

/-! # Arithmetic for the cost of moving a passive occurrence -/

@[expose] public section
namespace BurnsideX.Proof

private theorem passive_observer_positive_gap_charge (k d l t : ℕ) (hk : 0 < k)
    (h : l + t ≤ 16 * (k + 1) * d) :
    15 * d + l + t ≤ (30 + 31 * k) * d := by
  have h14 : 1 ≤ 15 * k := (Nat.succ_le_of_lt hk).trans
    (Nat.le_mul_of_pos_left k (Nat.zero_lt_succ 14))
  calc
    _ = 15 * d + (l + t) := Nat.add_assoc _ _ _
    _ ≤ 15 * d + 16 * (k + 1) * d := Nat.add_le_add_left h _
    _ = (31 + 16 * k) * d := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_mul, ← Nat.add_assoc,
        Nat.add_comm (15 : ℕ) (16 * k), Nat.add_assoc]
      exact congrArg (fun z : ℕ => z * d) (Nat.add_comm (16 * k) 31)
    _ ≤ (30 + 31 * k) * d := Nat.mul_le_mul_right d (calc
      _ = (30 + 1) + 16 * k := rfl
      _ ≤ (30 + 15 * k) + 16 * k := Nat.add_le_add_right (Nat.add_le_add_left h14 _) _
      _ = 30 + 31 * k := by rw [Nat.add_assoc, ← Nat.add_mul])

/-- The degree-zero square reserve and the positive-degree family reserve
both leave fifteen periods after the actual two boundary charges. -/
theorem passive_middle_seed_reserve {n d u v k l t : ℕ}
    (hn : 122 ≤ n) (hk : k ≤ 2)
    (hhi : u ≤ (n - (60 + 31 * k)) * d)
    (hZero : k = 0 → u ≤ (n - 61) * d)
    (hbudget : (n - 30) * d < u + v)
    (hloss : l + t ≤ 16 * (k + 1) * d) :
    15 * d + l + t ≤ v := by
  have hn30 : 30 ≤ n := (Nat.le_add_right 30 92).trans hn
  by_cases hzero : k = 0
  · have hn61 : 61 ≤ n := (Nat.le_add_right 61 61).trans hn
    have hsplit₀ : n - 30 = (n - 61) + 31 :=
      (Nat.sub_eq_iff_eq_add hn30).2 (calc
        n = (n - 61) + 61 := (Nat.sub_add_cancel hn61).symm
        _ = ((n - 61) + 31) + 30 := (Nat.add_assoc _ 31 30).symm)
    have hsplit : (n - 30) * d = (n - 61) * d + 31 * d :=
      (congrArg (· * d) hsplit₀).trans (Nat.add_mul _ _ _)
    have hreserve : 31 * d < v := Nat.lt_of_add_lt_add_left
      ((hsplit ▸ hbudget).trans_le (Nat.add_le_add_right (hZero hzero) _))
    have hloss₀ : l + t ≤ 16 * d := by
      simpa only [hzero, Nat.zero_add, Nat.mul_one] using hloss
    exact (calc
      15 * d + l + t = 15 * d + (l + t) := Nat.add_assoc _ _ _
      _ ≤ 15 * d + 16 * d := Nat.add_le_add_left hloss₀ _
      _ = 31 * d := (Nat.add_mul 15 16 d).symm).trans hreserve.le
  · have hn60k : 60 + 31 * k ≤ n :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 31 hk) 60).trans hn
    have hsplit₀ : n - 30 = (n - (60 + 31 * k)) + (30 + 31 * k) :=
      (Nat.sub_eq_iff_eq_add hn30).2 (calc
        n = (n - (60 + 31 * k)) + (60 + 31 * k) := (Nat.sub_add_cancel hn60k).symm
        _ = ((n - (60 + 31 * k)) + (30 + 31 * k)) + 30 := by
          rw [Nat.add_assoc, Nat.add_right_comm 30])
    have hsplit : (n - 30) * d =
        (n - (60 + 31 * k)) * d + (30 + 31 * k) * d :=
      (congrArg (· * d) hsplit₀).trans (Nat.add_mul _ _ _)
    have hreserve : (30 + 31 * k) * d < v := Nat.lt_of_add_lt_add_left
      ((hsplit ▸ hbudget).trans_le (Nat.add_le_add_right hhi _))
    exact (passive_observer_positive_gap_charge k d l t
      (Nat.pos_of_ne_zero hzero) hloss).trans hreserve.le

theorem passive_row_reserve_of_rectangle {d initial target left right k : ℕ}
    (hd : 0 < d) (hFloor : (k + 61) * d ≤ initial)
    (hRectangle : initial + target = left + right)
    (hLeft : initial < left + 31 * d) (hRight : initial < right + 31 * d)
    (hJoint : left + 30 * d < initial → right + 30 * d < initial →
      ∃ tL tR : ℕ, initial < left + (30 * d + tL) ∧ initial < right + (30 * d + tR) ∧
        tL + tR ≤ d + initial % d) :
    k * d < target := by
  let allowance := 61 * d + initial % d
  have addCharges {l r : ℕ} (h : l + r ≤ allowance)
      (hL : initial ≤ left + l) (hR : initial < right + r) :
      initial < target + allowance := by
    apply Nat.lt_of_add_lt_add_left (n := initial)
    calc
      initial + initial < (left + l) + (right + r) := Nat.add_lt_add_of_le_of_lt hL hR
      _ = (left + right) + (l + r) := by
        rw [← Nat.add_assoc (left + l), Nat.add_right_comm left l right, Nat.add_assoc]
      _ ≤ initial + (target + allowance) := by
        rw [← hRectangle, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.add_le_add_left h _) _
  have hLoss : initial < target + allowance := by
    by_cases hL : initial ≤ left + 30 * d
    · apply addCharges ?_ hL hRight
      rw [← Nat.add_mul]
      exact Nat.le_add_right _ _
    by_cases hR : initial ≤ right + 30 * d
    · have hSum : initial + initial < (left + 31 * d) + (right + 30 * d) :=
        Nat.add_lt_add_of_lt_of_le hLeft hR
      have hMove : (left + 31 * d) + (right + 30 * d) = initial + target + 61 * d := by
        rw [← Nat.add_assoc (left + 31 * d), Nat.add_right_comm left (31 * d) right,
          Nat.add_assoc, ← Nat.add_mul, ← hRectangle]
      rw [hMove, Nat.add_assoc] at hSum
      exact (Nat.lt_of_add_lt_add_left hSum).trans_le
        (Nat.add_le_add_left (Nat.le_add_right _ _) target)
    obtain ⟨tL, tR, hLport, hRport, hExcess⟩ := hJoint (lt_of_not_ge hL) (lt_of_not_ge hR)
    apply addCharges ?_ hLport.le hRport
    calc
      (30 * d + tL) + (30 * d + tR) = (30 * d + 30 * d) + (tL + tR) := by
        rw [← Nat.add_assoc (30 * d + tL), Nat.add_right_comm (30 * d) tL (30 * d),
          Nat.add_assoc]
      _ ≤ (30 * d + 30 * d) + (d + initial % d) := Nat.add_le_add_left hExcess _
      _ = allowance := by
        rw [← Nat.add_assoc, ← Nat.add_mul, ← Nat.succ_mul]
  have hQuotient := (Nat.le_div_iff_mul_le hd).mpr hFloor
  apply Nat.lt_of_add_lt_add_right (n := allowance)
  calc
    k * d + allowance = (k + 61) * d + initial % d := by
      rw [Nat.add_mul, Nat.add_assoc]
    _ ≤ (initial / d) * d + initial % d :=
      Nat.add_le_add_right (Nat.mul_le_mul_right d hQuotient) _
    _ = initial := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    _ < target + allowance := hLoss


theorem wide_passive_degree_zero_strict_upper
    {n d initial original left right : ℕ}
    (hn : 122 ≤ n) (hd : 0 < d) (hOriginal : original ≤ (n - 122) * d)
    (hRectangle : initial + original = left + right)
    (hLeft : initial < left + 31 * d) (hRight : initial < right + 31 * d)
    (hJoint : left + 30 * d < initial → right + 30 * d < initial →
      ∃ tL tR : ℕ, initial < left + (30 * d + tL) ∧ initial < right + (30 * d + tR) ∧
        tL + tR ≤ d + initial % d) :
    initial < (n-61)*d := by
  apply lt_of_not_ge
  intro h
  have hcap : n - 122 + 61 = n - 61 := by
    symm
    apply (Nat.sub_eq_iff_eq_add (Nat.le_trans (Nat.le_add_right 61 61) hn)).2
    rw [Nat.add_assoc, show 61 + 61 = 122 from rfl, Nat.sub_add_cancel hn]
  rw [← hcap] at h
  exact (not_lt_of_ge hOriginal) (passive_row_reserve_of_rectangle hd h hRectangle hLeft hRight
      hJoint)

end BurnsideX.Proof
