/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Records

/-!
# Boundary data for the responses of a record

A bounded number of labels describes both ends, shared by all tables.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u v

variable {α : Type u} {M : Type v}

theorem borders {W : M → Int → α} {Q : Int} (pos : 0 < Q)
    {a b : Record M} (big : 6 ≤ a.1) (large : 6 ≤ b.1)
    (same : boundary a = boundary b)
    {x y z : Int} (xl : 0 ≤ x) (xu : x < Q) (yl : 0 ≤ y) (yu : y < Q)
    (zl : 0 ≤ z) (zu : z < Q) (ok : answer W Q a x y z)
    (t : Int) (lo : 0 ≤ t) (hi : t < start Q b.1 + z)
    (edge : x + t < 5 * Q ∨ start Q b.1 - 4 * Q ≤ x + t) :
    word W Q b.2.1 (x + t) = word W Q b.2.2 (y + t) := by
  have sa := size_rows pos big
  have sb := size_rows pos large
  simp only [boundary, Prod.mk.injEq] at same
  obtain ⟨hx, hy, bx, by'⟩ := same
  rcases edge with early | late
  · rw [← first_seven W pos hx _ (by omega) (by omega),
        ← first_seven W pos hy _ (by omega) (by omega)]
    exact ok t lo (by omega)
  · let h := t - (start Q b.1 - 5 * Q)
    have l : 0 ≤ h := by unfold h; omega
    have u : h < 5 * Q + z := by unfold h; omega
    have left := block_move W pos bx (x + h) (by omega) (by omega)
    have right := block_move W pos by' (y + h) (by omega) (by omega)
    rw [sa.2.2.2, sb.2.2.2, show x + h + (start Q b.1 - 5 * Q) = x + t by unfold h; omega] at left
    rw [sa.2.2.2, sb.2.2.2, show y + h + (start Q b.1 - 5 * Q) = y + t by unfold h; omega] at right
    rw [← left, ← right, Int.add_assoc x, Int.add_assoc y]
    exact ok _ (by omega) (by omega)

theorem pass_over {W : M → Int → α} {Q : Int} (pos : 0 < Q)
    {a b : Record M} (big : 6 ≤ a.1) (large : 6 ≤ b.1)
    (same : boundary a = boundary b)
    {x y z : Int} (xl : 0 ≤ x) (xu : x < Q) (yl : 0 ≤ y) (yu : y < Q)
    (zl : 0 ≤ z) (zu : z < Q) (ok : answer W Q a x y z)
    (status : middle W Q b (y - x) ∨ twoHits Q (b.1 - 1) (X W Q b) (Y W Q b)) :
    answer W Q b x y z := by
  have ends := borders pos big large same xl xu yl yu zl zu ok
  have size := size_rows pos large
  have all : middle W Q b (y - x) := by
    rcases status with h | double
    · exact h
    · apply end_test Q _ _ _ _ size.1 double (by omega) (by omega)
      intro j l r side
      have k := ends (Q + j - x) (by omega) (by omega) (by omega)
      unfold X Y
      rwa [show x + (Q + j - x) = Q + j by omega,
        show y + (Q + j - x) = Q + (y - x) + j by omega] at k
  intro t lo hi
  by_cases edge : x + t < 5 * Q ∨ start Q b.1 - 4 * Q ≤ x + t
  · exact ends t lo hi edge
  · have h := all.2.2 (x + t - Q) (by omega) (by omega)
    unfold X Y at h
    rwa [show Q + (x + t - Q) = x + t by omega,
      show Q + (y - x) + (x + t - Q) = y + t by omega] at h

theorem short_pass {W : M → Int → α} {Q : Int} (pos : 0 < Q)
    {a b : Record M} (small : a.1 < 6) (eq : a.1 = b.1)
    (left : blockOf a.2.1 0 = blockOf b.2.1 0)
    (right : blockOf a.2.2 0 = blockOf b.2.2 0)
    {x y z : Int} (xl : 0 ≤ x) (xu : x < Q) (yl : 0 ≤ y) (yu : y < Q)
    (zu : z < Q) (ok : answer W Q a x y z) : answer W Q b x y z := by
  have m : start Q a.1 ≤ 5 * Q := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  intro t lo hi
  rw [← eq] at hi
  rw [← first_seven W pos left _ (by omega) (by omega),
      ← first_seven W pos right _ (by omega) (by omega)]
  exact ok _ lo hi

end DiscreteTheory.Rows
