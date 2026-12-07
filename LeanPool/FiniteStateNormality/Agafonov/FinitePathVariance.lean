/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedWordExpectation
public import LeanPool.FiniteStateNormality.Agafonov.Selector

/-! Explicit finite-word second moments for zero-mean transition rewards. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators
namespace Selector
variable {b : ℕ} {Q : Type*}

/-- Sum a real reward along the pre-read state/letter pairs of a finite word. -/
def pathReward (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (q : Q) : List (Fin b) → ℝ
  | [] => 0
  | a :: w => F q a + M.pathReward F (M.step q a) w

@[simp] theorem pathReward_nil (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (q : Q) : M.pathReward F q [] = 0 := rfl

@[simp] theorem pathReward_cons (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (q : Q) (a : Fin b) (w : List (Fin b)) :
    M.pathReward F q (a :: w) = F q a + M.pathReward F (M.step q a) w := rfl

theorem pathReward_append (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (q : Q) (u v : List (Fin b)) :
    M.pathReward F q (u ++ v) = M.pathReward F q u + M.pathReward F (M.run q u) v := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih, run, add_assoc]

theorem pathReward_add (M : Selector (Fin b) Q) (F G : Q → Fin b → ℝ)
    (q : Q) (w : List (Fin b)) :
    M.pathReward (fun q a => F q a + G q a) q w =
      M.pathReward F q w + M.pathReward G q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp only [pathReward_cons, ih]; ring

theorem pathReward_sub (M : Selector (Fin b) Q) (F G : Q → Fin b → ℝ)
    (q : Q) (w : List (Fin b)) :
    M.pathReward (fun q a => F q a - G q a) q w =
      M.pathReward F q w - M.pathReward G q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp only [pathReward_cons, ih]; ring

@[simp] theorem pathReward_const (M : Selector (Fin b) Q) (c : ℝ)
    (q : Q) (w : List (Fin b)) :
    M.pathReward (fun _ _ => c) q w = (w.length : ℝ) * c := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    simp only [pathReward_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Potential differences telescope to the two endpoint states. -/
theorem pathReward_potential (M : Selector (Fin b) Q) (g : Q → ℝ)
    (q : Q) (w : List (Fin b)) :
    M.pathReward (fun q a => g (M.step q a) - g q) q w = g (M.run q w) - g q := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp only [pathReward_cons, ih, run]; ring

/-- Zero one-step conditional means imply zero mean at every finite horizon. -/
theorem expect_pathReward_zero (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (D : Q → Fin b → ℝ) (hD : ∀ q, ∑ a, α.prob a * D q a = 0)
    (n : ℕ) (q : Q) : α.wordExpect n (M.pathReward D q) = 0 := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    simp only [LetterDistribution.wordExpect_succ, pathReward_cons]
    simp_rw [α.wordExpect_add, α.wordExpect_const, ih, add_zero]
    exact hD q

/-- The quadratic moment of bounded martingale differences grows at most linearly. -/
theorem expect_pathReward_sq_le (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (D : Q → Fin b → ℝ) (hD : ∀ q, ∑ a, α.prob a * D q a = 0)
    (C : ℝ) (hC : ∀ q a, (D q a) ^ 2 ≤ C) (n : ℕ) (q : Q) :
    α.wordExpect n (fun w => (M.pathReward D q w) ^ 2) ≤ (n : ℝ) * C := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    simp only [LetterDistribution.wordExpect_succ, pathReward_cons]
    simp_rw [α.wordExpect_sq_add_const, M.expect_pathReward_zero α D hD, mul_zero, add_zero]
    calc
      _ ≤ ∑ a, α.prob a * (C + (n : ℝ) * C) := by
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (add_le_add (hC q a) (ih (M.step q a))) (α.nonneg a)
      _ = _ := by rw [← Finset.sum_mul, α.sum_eq_one]; push_cast; ring

/-- A bounded endpoint correction does not change linear second-moment growth. -/
theorem expect_pathReward_sq_le_of_potential (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (F D : Q → Fin b → ℝ) (g : Q → ℝ)
    (hdecomp : ∀ q a, F q a = D q a + g q - g (M.step q a))
    (hD : ∀ q, ∑ a, α.prob a * D q a = 0)
    (C G : ℝ) (hC : ∀ q a, (D q a) ^ 2 ≤ C) (hG : ∀ q, |g q| ≤ G)
    (n : ℕ) (q : Q) :
    α.wordExpect n (fun w => (M.pathReward F q w) ^ 2) ≤
      2 * (n : ℝ) * C + 8 * G ^ 2 := by
  have hpath (w : List (Fin b)) :
      M.pathReward F q w = M.pathReward D q w + g q - g (M.run q w) := by
    have hfun : F = fun q a => D q a - (g (M.step q a) - g q) := by
      funext q a
      rw [hdecomp]
      ring
    rw [hfun, M.pathReward_sub, M.pathReward_potential]
    ring
  have hb (w : List (Fin b)) : (g q - g (M.run q w)) ^ 2 ≤ 4 * G ^ 2 := by
    have hgq := abs_le.mp (hG q)
    have hgw := abs_le.mp (hG (M.run q w))
    have hGG : 0 ≤ G := (abs_nonneg (g q)).trans (hG q)
    nlinarith [sq_nonneg (g q - g (M.run q w) - 2 * G),
      sq_nonneg (g q - g (M.run q w) + 2 * G)]
  calc
    _ ≤ α.wordExpect n (fun w => 2 * (M.pathReward D q w) ^ 2 + 8 * G ^ 2) := by
      apply α.wordExpect_mono
      intro w _
      rw [hpath]
      have := hb w
      nlinarith [sq_nonneg (M.pathReward D q w - (g q - g (M.run q w)))]
    _ = 2 * α.wordExpect n (fun w => (M.pathReward D q w) ^ 2) + 8 * G ^ 2 := by
      rw [α.wordExpect_add, α.wordExpect_const_mul, α.wordExpect_const]
    _ ≤ _ := by
      have h := M.expect_pathReward_sq_le α D hD C hC n q
      linarith

end Selector
end Agafonov
