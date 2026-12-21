/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk
import LeanPool.KPZDirectedLandscape.TASEP.QPower.Convolution

/-! Finite bridge sums in the two directions of MQR (2.21) and (2.27). -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- Descending bridges, paying on the list of visited sites excluding the final site. -/
noncomputable def reverseDownPay (z : ℤ) : ℕ → ℤ → (List ℤ → ℝ) → ℝ
  | 0, x, f => if x = z then f [] else 0
  | k + 1, x, f =>
    ∑ w ∈ Finset.Ico z x, qPower 1 x w * reverseDownPay z k w (fun p => f (x :: p))

/-- Ascending bridges, paying on the list of visited sites excluding the initial site. -/
noncomputable def reverseUpPay (x : ℤ) : ℕ → ℤ → (List ℤ → ℝ) → ℝ
  | 0, z, f => if z = x then f [] else 0
  | k + 1, z, f =>
    ∑ w ∈ Finset.Ioc z x, qPower 1 w z * reverseUpPay x k w (fun p => f (w :: p))

/-- Any geometric descent ends weakly below its start. -/
theorem reverse_qPower_zero_of_lt (k : ℕ) {x z : ℤ} (h : x < z) :
    qPower k x z = 0 := by
  cases k with
  | zero => simp [qPower, h.ne]
  | succ k =>
    rw [qPower, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right]
    omega

/-- A positive number of steps requires a strict descent. -/
theorem reverse_qPower_succ_zero_of_le (k : ℕ) {x z : ℤ} (h : x ≤ z) :
    qPower (k + 1) x z = 0 := by
  rw [qPower, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right]
  omega

theorem reverse_qPower_sum_down (k : ℕ) (x z : ℤ) :
    (∑ w ∈ Finset.Ico z x, qPower 1 x w * qPower k w z) = qPower (k + 1) x z := by
  rw [Nat.add_comm k 1]
  refine (hasSum_sum_of_ne_finset_zero ?_).unique (qPower_convolution 1 k x z)
  intro w hw
  rw [Finset.mem_Ico, not_and_or] at hw
  rcases hw with hl | hr
  · rw [reverse_qPower_zero_of_lt k (lt_of_not_ge hl), mul_zero]
  · rw [qPower_one, ite_eq_right hr, zero_mul]

theorem reverse_qPower_sum_up (k : ℕ) (x z : ℤ) :
    (∑ w ∈ Finset.Ioc z x, qPower 1 w z * qPower k x w) = qPower (k + 1) x z := by
  simp_rw [mul_comm (qPower 1 _ _)]
  refine (hasSum_sum_of_ne_finset_zero ?_).unique (qPower_convolution k 1 x z)
  intro w hw
  rw [Finset.mem_Ioc, not_and_or] at hw
  rcases hw with hl | hr
  · rw [qPower_one, ite_eq_right hl, mul_zero]
  · rw [reverse_qPower_zero_of_lt k (lt_of_not_ge hr), zero_mul]

theorem reverse_downPay_one (k : ℕ) (x z : ℤ) :
    reverseDownPay z k x (fun _ => 1) = qPower k x z := by
  induction k generalizing x with
  | zero => simp [reverseDownPay, qPower]
  | succ k ih => simp only [reverseDownPay, ih, reverse_qPower_sum_down]

theorem reverse_upPay_one (k : ℕ) (x z : ℤ) :
    reverseUpPay x k z (fun _ => 1) = qPower k x z := by
  induction k generalizing z with
  | zero => simp [reverseUpPay, qPower, eq_comm]
  | succ k ih => simp only [reverseUpPay, ih, reverse_qPower_sum_up]

theorem reverse_upPay_ext (x : ℤ) (k : ℕ) (z : ℤ) {f g : List ℤ → ℝ}
    (h : ∀ p : List ℤ, p.length = k → f p = g p) :
    reverseUpPay x k z f = reverseUpPay x k z g := by
  induction k generalizing z f g with
  | zero => rw [reverseUpPay, reverseUpPay, h [] rfl]
  | succ k ih =>
    rw [reverseUpPay, reverseUpPay]
    apply Finset.sum_congr rfl
    intro w _hw
    congr 1
    exact ih w (fun p hp => h (w :: p) (by simp [hp]))

theorem reverse_downPay_ext (z : ℤ) (k : ℕ) (x : ℤ) {f g : List ℤ → ℝ}
    (h : ∀ p : List ℤ, p.length = k →
      (∀ w ∈ p, w ≤ x) → f p = g p) :
    reverseDownPay z k x f = reverseDownPay z k x g := by
  induction k generalizing x f g with
  | zero => rw [reverseDownPay, reverseDownPay, h [] rfl (by simp)]
  | succ k ih =>
    rw [reverseDownPay, reverseDownPay]
    apply Finset.sum_congr rfl
    intro w hw
    congr 1
    apply ih
    intro p hp hle
    apply h (x :: p) (by simp [hp])
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact le_rfl
    · exact (hle u hu).trans (Finset.mem_Ico.mp hw).2.le

theorem reverse_downPay_zero (z : ℤ) (k : ℕ) (x : ℤ) :
    reverseDownPay z k x (fun _ => 0) = 0 := by
  induction k generalizing x with
  | zero => simp [reverseDownPay]
  | succ k ih => simp [reverseDownPay, ih]

end KPZDirectedLandscape.TASEP
