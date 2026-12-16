/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerKemperman
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A weighted version of the sumset estimate. Thresholding by the
same proportion of the two maximum weights lets us average a sharp
cardinality inequality. We use integer thresholds throughout. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {α : Type} {c d M N : ℕ}

/-- The part of a finite weighted set above a specified weight threshold. -/
def cut (A : Finset α) (w : α → ℕ) (i : ℕ) := A.filter (fun x => i < w x)

theorem cuts (A : Finset α) (f : α → ℕ) (h : ∀ a ∈ A, f a ≤ M) :
    ∑ i ∈ range M, (cut A f i).card = ∑ a ∈ A, f a := by
  simp only [cut, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have eq : (range M).filter (fun i => i < f a) = range (f a) := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun p => ⟨p.trans_le (h a ha), p⟩⟩
  rw [sum_boole, eq, card_range, Nat.cast_id]

theorem sum_squares (A : Finset α) (u v : α → ℕ)
    (h : ∀ a ∈ A, c * (u a) ^ 2 ≤ M * (v a) ^ 2) :
    c * (∑ a ∈ A, u a) ^ 2 ≤ M * (∑ a ∈ A, v a) ^ 2 := by
  rw [sq, sq, sum_mul_sum, sum_mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro a ha
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro b hb
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = c * (u a) ^ 2 * (c * (u b) ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul (h a ha) (h b hb)
    _ = _ := by ring

/-- The capped square-root rescaling of an integer weight. -/
def scaled (M c x : ℕ) : ℕ := min M (Nat.sqrt (M * x ^ 2 / c))

theorem scaled_le (M c x : ℕ) : c * (scaled M c x) ^ 2 ≤ M * x ^ 2 := by
  rw [mul_comm c, sq]
  apply le_trans _ (Nat.div_mul_le_self (M * x ^ 2) c)
  apply Nat.mul_le_mul_right
  exact Nat.le_sqrt.mp (min_le_right _ _)

theorem lt_scaled {i a b x : ℕ} (cp : 0 < c) (lt : i < M * N)
    (la : i < a * N) (lb : i < M * b) (h : c * a * b ≤ x ^ 2) :
    i < scaled (M * N) c x := by
  apply lt_min lt
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le cp).mpr
  calc
    _ ≤ a * N * (M * b) * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul la lb)
    _ = M * N * (c * a * b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem am (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have v : 4 * (a : ℤ) * b ≤ ((a : ℤ) + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast v

theorem finish {x y w z : ℕ} (mp : 0 < M) (np : 0 < N)
    (l : d * (x * N + M * y) ≤ 2 * w) (r : c * w ^ 2 ≤ M * N * z ^ 2) :
    d ^ 2 * c * x * y ≤ z ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * (M * N) by positivity)
  calc
    _ = c * (d ^ 2 * (4 * (x * N) * (M * y))) := by ring
    _ ≤ c * (d ^ 2 * (x * N + M * y) ^ 2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (am _ _))
    _ = c * (d * (x * N + M * y)) ^ 2 := by rw [mul_pow]
    _ ≤ c * (2 * w) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = 4 * (c * w ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 r
    _ = _ := by ring

theorem average {β γ : Type} (A : Finset α) (B : Finset β) (Z : Finset γ)
    (f : α → ℕ) (g : β → ℕ) (h : γ → ℕ) (mp : 0 < M) (np : 0 < N)
    (ma : ∀ a ∈ A, f a ≤ M) (mb : ∀ b ∈ B, g b ≤ N)
    (l : ∀ i < M * N, d * ((cut A (fun x => f x * N) i).card + (cut B (fun y => M * g y) i).card)
      ≤ 2 * (cut Z (fun z => scaled (M * N) c (h z)) i).card) :
    d ^ 2 * c * (∑ a ∈ A, f a) * (∑ b ∈ B, g b) ≤ (∑ z ∈ Z, h z) ^ 2 := by
  have a := cuts A _ (fun x hx => Nat.mul_le_mul_right N (ma x hx))
  have b := cuts B _ (fun y hy => Nat.mul_le_mul_left M (mb y hy))
  have z := cuts Z (fun t => scaled (M * N) c (h t)) (fun _ _ => min_le_left _ _)
  have lower := sum_le_sum (s := range (M * N)) (fun i hi => l i (mem_range.mp hi))
  rw [← mul_sum, ← mul_sum, sum_add_distrib, a, b, z, ← sum_mul, ← mul_sum] at lower
  exact finish mp np lower (sum_squares Z _ h (fun t _ => scaled_le _ _ _))

end BGT.Layers
