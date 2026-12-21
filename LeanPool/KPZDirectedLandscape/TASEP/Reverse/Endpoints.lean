/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.RightHit.GeometricTail2
import Mathlib.Algebra.BigOperators.Fin

/-! First-crossing modes of the right walk, with the overshoot cut off by the fixed endpoint. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The reversed right modes summed over the first-hit sites of the endpoint list. -/
noncomputable def reverseRightModes (x : ℤ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | b :: bs, z =>
    qPower (bs.length + 1) x b * rightFirstHitAtLast [b] z +
      ∑ w ∈ Finset.Ioc z b, qPower 1 w z * reverseRightModes x bs w

open Classical in
theorem reverse_rightModes_sum (x : ℤ) (bs : List ℤ) (z : ℤ) :
    reverseRightModes x bs z =
      ∑ k : Fin bs.length, qPower (bs.length - k.val) x (bs.get k) *
        rightFirstHitAtLast (bs.take (k.val + 1)) z := by
  induction bs generalizing z with
  | nil => simp [reverseRightModes]
  | cons b bs ih =>
    change reverseRightModes x (b :: bs) z = ∑ k : Fin (bs.length + 1),
      qPower (bs.length + 1 - k.val) x ((b :: bs).get k) *
        rightFirstHitAtLast ((b :: bs).take (k.val + 1)) z
    rw [reverseRightModes, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, List.get_eq_getElem,
      List.getElem_cons_zero, Nat.zero_add, List.take_succ_cons, List.take_zero,
      Fin.val_succ, Nat.add_sub_add_right, List.getElem_cons_succ, add_right_inj]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _hk
    have htake : bs.take (k.val + 1) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_take, List.length_nil, min_eq_left (Nat.succ_le_of_lt k.isLt)] at hl
      omega
    generalize bs.take (k.val + 1) = cs at htake ⊢
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [rightFirstHitAtLast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _hw
      rw [List.get_eq_getElem]
      ring

open Classical in
/-- Finite endpoint version of the memoryless overshoot step of MQR (2.20). -/
theorem reverse_overshoot_sum (k : ℕ) {x b z : ℤ} (hz : z ≤ b) :
    (∑ w ∈ Finset.Ioc z x, if b < w then qPower 1 w z * qPower k x w else 0) =
      qPower (k + 1) x b * rightFirstHitAtLast [b] z := by
  rw [← Finset.sum_filter]
  have hs : (Finset.Ioc z x).filter (b < ·) = Finset.Ioc b x := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hs, ← reverse_qPower_sum_up k x b, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  have hb := (Finset.mem_Ioc.mp hw).1
  rw [right_overshoot_factor hz hb, qPower_one w b, ite_eq_left hb]
  ring

open Classical in
/-- A payoff of one records the presence of a strict hit anywhere along the bridge. -/
noncomputable def reverseHitPay (bs : List ℤ) (p : List ℤ) : ℝ :=
  if (List.zipWith (fun b w => decide (b < w)) bs p).any id then 1 else 0

open Classical in
theorem reverse_hitPay_nil (p : List ℤ) : reverseHitPay [] p = 0 := rfl

open Classical in
theorem reverse_hitPay_cons (b w : ℤ) (bs p : List ℤ) :
    reverseHitPay (b :: bs) (w :: p) = if b < w then 1 else reverseHitPay bs p := by
  by_cases h : b < w <;> simp [reverseHitPay, h]

open Classical in
theorem reverse_upPay_zero_of_le (k : ℕ) {x z : ℤ} (h : x ≤ z) (f : List ℤ → ℝ) :
    reverseUpPay x (k + 1) z f = 0 := by
  rw [reverseUpPay, Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]

open Classical in
/-- Summing by the first crossing of the ascending barriers gives the right-walk modes. -/
theorem reverse_rightModes_eq_upPay (x : ℤ) (bs : List ℤ) (z : ℤ)
    (horder : bs.Pairwise (· < ·)) (hstart : ∀ b ∈ bs, z ≤ b) :
    reverseRightModes x bs z = reverseUpPay x bs.length z (reverseHitPay bs) := by
  induction bs generalizing z with
  | nil => simp [reverseRightModes, reverseUpPay, reverse_hitPay_nil]
  | cons b bs ih =>
    have hz := hstart b (List.mem_cons_self ..)
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp horder
    rw [reverseRightModes, List.length_cons, reverseUpPay, ← reverse_overshoot_sum _ hz,
      ← Finset.sum_filter]
    have hrest :
        (∑ w ∈ Finset.Ioc z b, qPower 1 w z * reverseRightModes x bs w) =
        ∑ w ∈ (Finset.Ioc z x).filter (fun w => ¬ b < w),
          qPower 1 w z * reverseUpPay x bs.length w (reverseHitPay bs) := by
      have hfilter : (Finset.Ioc z x).filter (fun w => ¬ b < w) =
          Finset.Ioc z (min b x) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_Ioc, le_min_iff]
        omega
      rw [hfilter]
      have hsub : Finset.Ioc z (min b x) ⊆ Finset.Ioc z b := by
        intro w hw
        obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hw
        exact Finset.mem_Ioc.mpr ⟨hl, hr.trans (min_le_left ..)⟩
      calc
        _ = ∑ w ∈ Finset.Ioc z (min b x), qPower 1 w z * reverseRightModes x bs w := by
          symm
          apply Finset.sum_subset hsub
          intro w hw hnot
          have hw' := Finset.mem_Ioc.mp hw
          have hxw : x < w := by
            simp only [Finset.mem_Ioc, le_min_iff] at hnot
            omega
          rw [ih w hbs (fun c hc => hw'.2.trans (hb c hc).le)]
          cases bs with
          | nil => simp [reverseUpPay, reverse_hitPay_nil]
          | cons c cs => rw [List.length_cons, reverse_upPay_zero_of_le _ hxw.le, mul_zero]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro w hw
          have hw' := Finset.mem_Ioc.mp (hsub hw)
          rw [ih w hbs (fun c hc => hw'.2.trans (hb c hc).le)]
    rw [hrest, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _hw
    by_cases hw : b < w
    · simp only [hw, ite_true, not_true_eq_false, ite_false, add_zero]
      congr 1
      rw [← reverse_upPay_one]
      exact reverse_upPay_ext x bs.length w (fun p _ => by
        rw [reverse_hitPay_cons, ite_eq_left hw])
    · simp only [hw, ite_false, not_false_eq_true, ite_true, zero_add]
      congr 1
      exact reverse_upPay_ext x bs.length w (fun p _ => by
        rw [reverse_hitPay_cons, ite_eq_right hw])

end KPZDirectedLandscape.TASEP
