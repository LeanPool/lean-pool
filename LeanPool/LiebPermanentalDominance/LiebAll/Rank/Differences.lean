/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Interpolation
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift

/-! # Forward differences on endpoint products -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The signed forward difference used to extract a strip coefficient before division by its
factorial. -/
@[expose] def diff (q i k : ℕ) (F : ℕ → ℚ) : ℚ :=
  if k ≤ i then
    ∑ t ∈ range (i-k+1), (-1 : ℚ)^(i-k-t) * ((i-k).choose t : ℚ) * F (q+1-i+t)
  else 0

theorem diff_affine (q i k : ℕ) (F : ℕ → ℚ) (l x h : ℕ) :
    ((h : ℚ)-l) * diff q i k (fun a => F a * ((a : ℚ)+x)) =
    ((h : ℚ)-x) * diff q i k (fun a => F a * ((a : ℚ)+l)) +
    ((x : ℚ)-l) * diff q i k (fun a => F a * ((a : ℚ)+h)) := by
  unfold diff
  split
  · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  ring

theorem diff_bound {q i k lo hi a₀ : ℕ} {S : Finset ℕ} {A B C : ℚ}
    (hb : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (hc : ∀ l h : ℕ, l+h = S.card →
      B * endsProd lo hi l h 0 + C * diff q i k (fun a => endsProd lo hi l h a) ≤
        A * endsProd lo hi l h a₀) :
    B * evals S 0 + C * diff q i k (evals S) ≤ A * evals S a₀ := by
  apply of_endpoints (P := fun F => B * F 0 + C * diff q i k F ≤ A * F a₀) _ hb hc
  intro F l x h hl hh h₁ h₂
  have hx : (l : ℚ) < x := by exact_mod_cast hl
  have hy : (x : ℚ) < h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans hy))
  linear_combination ((h : ℚ)-x)*h₁ + ((x : ℚ)-l)*h₂ + C*diff_affine q i k F l x h

theorem diff_eq {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (k : ℕ) :
    diff q S.card k (evals (S.image (shift q))) =
      ((S.card-k).factorial : ℚ) * newtonCoeff q k S := by
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  unfold diff newtonCoeff
  split
  · have hf : ((S.card-k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [← mul_assoc, mul_one_div_cancel hf, one_mul]
    refine sum_congr rfl fun t _ => ?_
    congr 1
    rw [evals, prod_image (shift_inj hr hc hw hs)]
    refine prod_congr rfl fun x hx => ?_
    rw [shift_cast hr hc hw hs x hx, Nat.cast_add, Nat.cast_sub (by omega : S.card ≤ q+1)]
    push_cast
    ring
  rw [mul_zero]

end LiebAll.Rank
