/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Regular

/-! # Signed crossings

In coordinates with first axis d, shoot a ray in the negative second
direction. Each edge contributes 0, 1 or - 1. The triangle identity and
the collinear subdivision identity have the same algebraic proof.
-/
@[expose] public section

namespace FourTranslations
open scoped ComplexConjugate
noncomputable section

/-- The Euclidean scalar product of the direction with the point. -/
def proj (d x : ℂ) := (conj d * x).re

theorem proj_def (d x : ℂ) : proj d x = d.re * x.re + d.im * x.im := by
  classical
  simp [proj, Complex.mul_re]

theorem proj_sub (d x y : ℂ) : proj d (x - y) = proj d x - proj d y := by
  classical
  simp [proj, mul_sub]

theorem proj_add (d x y : ℂ) : proj d (x + y) = proj d x + proj d y := by
  classical
  simp [proj, mul_add]

theorem proj_self (d : ℂ) : proj d d = ‖d‖ ^ 2 := by
  classical
  rw [proj_def, Complex.sq_norm, Complex.normSq_apply]

theorem proj_cross_inj {d x : ℂ} (hd : d ≠ 0) (h : proj d x = 0)
    (g : cross d x = 0) : x = 0 := by
  classical
  exact (mul_eq_zero.mp (show conj d * x = 0 from Complex.ext h g)).resolve_left
    ((map_ne_zero _).mpr hd)

/-- The signed contribution of an oriented segment crossing the chosen ordinate. -/
def pass (a b t : ℝ) : ℤ :=
  if a < 0 ∧ 0 < b ∧ 0 < t then 1 else if b < 0 ∧ 0 < a ∧ t < 0 then - 1 else 0

/-- The winding contribution of an oriented edge to the ray from `x`. -/
def wind (d x a b : ℂ) : ℤ :=
  pass (proj d (a - x)) (proj d (b - x)) (turn a b x)

theorem pass_flip (a b t : ℝ) : pass a b t = -pass b a (-t) := by
  classical
  simp only [pass, neg_lt_zero, neg_pos]
  split_ifs <;> first | rfl | linarith

theorem wind_flip (d x a b : ℂ) : wind d x a b = -wind d x b a := by
  classical
  have e : turn b a x = -turn a b x := by
    simp only [turn, cross_def, Complex.sub_re, Complex.sub_im]; ring
  rw [wind, wind, e, pass_flip]

theorem turns (a b c x : ℂ) :
    turn b c x + turn c a x + turn a b x = turn a b c := by
  classical
  simp only [turn, cross_def, Complex.sub_re, Complex.sub_im]; ring

theorem weights (d x a b c : ℂ) :
    turn b c x * proj d (a - x) + turn c a x * proj d (b - x) + turn a b x * proj d (c - x) = 0 :=
      by
  simp only [turn, cross_def, proj_def, Complex.sub_re, Complex.sub_im]; ring

private theorem split_crossings {a b c A B C : ℝ}
    (h : A * a + B * b + C * c = 0) (ha : a < 0) (hb : 0 < b) (hc : 0 < c)
    (nb : B ≠ 0) (nc : C ≠ 0) (pos : 0 ≤ A + B + C) :
    pass a b C + pass b c A + pass c a B =
      if 0 < A ∧ 0 < B ∧ 0 < C then 1 else 0 := by
  classical
  have na := not_lt.mpr ha.le
  have b' := not_lt.mpr hb.le
  have c' := not_lt.mpr hc.le
  simp only [pass, ha, hb, hc, na, b', c', false_and, true_and, ite_false]
  rcases lt_or_gt_of_ne nb with l | l <;> rcases lt_or_gt_of_ne nc with k | k
  · have j : A ≤ 0 := le_of_not_gt fun e => by
      linarith only [h, mul_neg_of_pos_of_neg e ha, mul_neg_of_neg_of_pos l hb,
        mul_neg_of_neg_of_pos k hc]
    linarith
  · simp [l, k, not_lt.mpr l.le]
  · simp [l, not_lt.mpr l.le, not_lt.mpr k.le]
  have j : 0 < A := lt_of_not_ge fun e => by
    linarith only [h, mul_nonneg_of_nonpos_of_nonpos e ha.le, mul_pos l hb, mul_pos k hc]
  simp [l, k, j, not_lt.mpr l.le]

private theorem one_corner {a b c A B C : ℝ}
    (h : A * a + B * b + C * c = 0) (ha : a * b < 0) (hac : a * c < 0)
    (nb : B ≠ 0) (nc : C ≠ 0) (pos : 0 ≤ A + B + C) :
    pass a b C + pass b c A + pass c a B =
      if 0 < A ∧ 0 < B ∧ 0 < C then 1 else 0 := by
  classical
  rcases mul_neg_iff.mp ha with ⟨s, t⟩|⟨s, t⟩
  · have u := neg_of_mul_neg_right hac s.le
    have k := split_crossings (a := -a) (b := -c) (c := -b) (A := A)
      (B := C) (C := B) (by linarith) (by linarith) (by linarith) (by linarith)
      nc nb (by linarith)
    have swap (x y z : ℝ) : pass (-x) (-y) z = pass y x z := by
      simp [pass, and_left_comm, and_comm, and_assoc]
    simp only [swap] at k
    simpa only [and_comm, and_left_comm, and_assoc, add_comm, add_left_comm, add_assoc] using k
  have u := pos_of_mul_neg_right hac s.le
  exact split_crossings h s t u nb nc pos

private theorem winding_number {a b c A B C : ℝ}
    (h : A * a + B * b + C * c = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (na : A ≠ 0) (nb : B ≠ 0) (nc : C ≠ 0) (pos : 0 ≤ A + B + C) :
    pass a b C + pass b c A + pass c a B =
      if 0 < A ∧ 0 < B ∧ 0 < C then 1 else 0 := by
  classical
  by_cases t : a * b < 0 ∧ a * c < 0
  · exact one_corner h t.1 t.2 nb nc pos
  by_cases u : b * c < 0 ∧ b * a < 0
  · have e := one_corner (show B * b + C * c + A * a = 0 by linarith) u.1 u.2 nc na (by linarith)
    simpa only [and_comm, and_left_comm, and_assoc, add_comm, add_left_comm, add_assoc] using e
  by_cases v : c * a < 0 ∧ c * b < 0
  · have e := one_corner (show C * c + A * a + B * b = 0 by linarith) v.1 v.2 na nb (by linarith)
    simpa only [and_comm, and_left_comm, and_assoc, add_comm, add_left_comm, add_assoc] using e
  have same : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0) := by
    simp only [mul_neg_iff] at t u v
    rcases lt_or_gt_of_ne ha with l | l <;> rcases lt_or_gt_of_ne hb with m | m <;>
      rcases lt_or_gt_of_ne hc with n | n
    · exact .inr ⟨l, m, n⟩
    · exact (v ⟨.inl ⟨n, l⟩,.inl ⟨n, m⟩⟩).elim
    · exact (u ⟨.inl ⟨m, n⟩,.inl ⟨m, l⟩⟩).elim
    · exact (t ⟨.inr ⟨l, m⟩,.inr ⟨l, n⟩⟩).elim
    · exact (t ⟨.inl ⟨l, m⟩,.inl ⟨l, n⟩⟩).elim
    · exact (u ⟨.inr ⟨m, n⟩,.inr ⟨m, l⟩⟩).elim
    · exact (v ⟨.inr ⟨n, l⟩,.inr ⟨n, m⟩⟩).elim
    · exact .inl ⟨l, m, n⟩
  rw [ite_eq_right]
  · rcases same with ⟨l, m, n⟩|⟨l, m, n⟩ <;>
      simp [pass, not_lt.mpr l.le, not_lt.mpr m.le, not_lt.mpr n.le]
  rintro ⟨x, y, z⟩
  rcases same with ⟨l, m, n⟩|⟨l, m, n⟩
  · linarith only [h, mul_pos x l, mul_pos y m, mul_pos z n]
  linarith only [h, mul_neg_of_pos_of_neg x l, mul_neg_of_pos_of_neg y m, mul_neg_of_pos_of_neg z n]

/-- The ray base avoids the endpoint projection lines and the supporting line. -/
def Clear (d x a b : ℂ) := proj d (a - x) ≠ 0 ∧ proj d (b - x) ≠ 0 ∧ turn a b x ≠ 0

open Classical in
theorem wind_triangle {d x a b c : ℂ} (pos : 0 ≤ turn a b c)
    (ab : Clear d x a b) (bc : Clear d x b c) (ca : Clear d x c a) :
    wind d x a b + wind d x b c + wind d x c a =
      if x ∈ core a b c then 1 else 0 := by
  classical
  have g := winding_number (weights d x a b c) ab.1 bc.1 ca.1 bc.2.2 ca.2.2 ab.2.2
    ((turns _ _ _ x).symm ▸ pos)
  have e : (0 < turn b c x ∧ 0 < turn c a x ∧ 0 < turn a b x) ↔ x ∈ core a b c := by
    simp only [core, Set.mem_ofPred_eq]; tauto
  simpa only [e, wind] using g

end
end FourTranslations
