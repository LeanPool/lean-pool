/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Intervals

/-!
# Two visibility intervals for the marker sequence

The two specific observations on a marker word at every positive width Q.
-/

@[expose] public section

namespace MarkerWindows

variable {p Q k : ℕ}

/-- Alignment shift after compression. -/
def az (p Q : ℕ) := span p Q - 1

/-- Width of the alignment window. -/
def va (p Q : ℕ) := 2*span p Q - 1

/-- Width of the zero-length window. -/
def vz (p Q : ℕ) := (2*Q - 2 + (g p Q - 1)) / g p Q

theorem aFrame (p : ℕ) (hq : 0 < Q) :
    Frame p Q (az p Q) (va p Q) 1 (2 * Q) Q := by
  have u := sp hq p
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · rw [az, Nat.sub_add_cancel (show 1 ≤ span p Q by omega), q_eq]
  intro i
  have d : 0 < g p Q := Nat.gcd_pos_of_pos_right p hq
  have e : 2*Q = g p Q * (2 * span p Q) := by rw [Nat.mul_left_comm (g p Q), q_eq]
  rw [e, Nat.mul_lt_mul_left d, va]
  omega

theorem zFrame (hp : 0 < p) (Q : ℕ) :
    Frame p Q 0 (vz p Q) 0 (2 * Q - 2) 0 := by
  refine ⟨by decide, by simp, ?_⟩
  intro i
  rw [vz, Nat.lt_div_iff_mul_lt (gp hp Q), Nat.add_sub_cancel, Nat.mul_comm i, Nat.add_zero]

theorem zNest (hp : 0 < p) (hk : 2 ≤ k) (q a : ℕ) (_ : 0 < q)
    (h : coord p q 0 a < vz p q) : coord p (q * k) 0 a < vz p (q * k) := by
  obtain ⟨t, _, lt, e⟩ := ((zFrame hp q).visible hp _).mp h
  refine ((zFrame hp _).visible hp _).mpr ⟨t*k, Nat.zero_le _, ?_, ?_⟩
  · have le := Nat.mul_le_mul_right k (show t+3 ≤ 2*q by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at le
    omega
  simpa only [Nat.add_zero, Nat.mul_right_comm q a k] using e.mul_right k

theorem aNest (hp : 0 < p) (hk : 2 ≤ k) (q a : ℕ) (hq : 0 < q)
    (h : coord p q (az p q) a < va p q) :
    coord p (q * k) (az p (q * k)) a < va p (q * k) := by
  have kp : 0 < k := by omega
  obtain ⟨t, lo, lt, e⟩ := ((aFrame p hq).visible hp _).mp h
  refine ((aFrame p (Nat.mul_pos hq kp)).visible hp _).mpr
    ⟨t*k, Nat.mul_pos lo kp, ?_, ?_⟩
  · rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right lt kp
  simpa only [Nat.add_mul, Nat.mul_right_comm q a k] using e.mul_right k

theorem aTop (hp : 0 < p) (e : p ≤ Q) : modn p Q ≤ va p Q := by
  have u := sp (hp.trans_le e) p
  have z : modn p Q ≤ span p Q := Nat.div_le_div_right e
  unfold va
  omega

theorem zTop (hp : 3 ≤ p) (e : p ≤ Q) : modn p Q ≤ vz p Q := by
  rw [vz, Nat.le_div_iff_mul_le (gp (by omega) Q), Nat.mul_comm, p_eq]
  omega

end MarkerWindows
