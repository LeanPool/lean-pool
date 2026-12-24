/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Differences

/-! # The three prices for width twelve -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee


/-- The weighted finite-difference charge in the proper width-twelve comparison. -/
@[expose] def cost (i : ℕ) (F : ℕ → ℚ) : ℚ :=
  3025 * (diff 12 i 1 F / ((i-1).factorial : ℚ)) +
    25 * (diff 12 i 2 F / ((i-2).factorial : ℚ)) +
    22 * (diff 12 i 3 F / ((i-3).factorial : ℚ))

/-- Checks the width-twelve cost bound for all proper endpoint strips. -/
@[expose] def checkProper : Bool :=
  (List.range 12).all fun i => (List.range (i+1)).all fun l =>
    let F := fun a => (endsProd (12-10) (2*12-2) l (i-l) a : ℚ)
    decide (cost i F ≤ 16500 * (F (10+12) / up 10 i - (-1)^i * F 0 / down 12 i))

theorem proper_checked : checkProper = true := by decide +kernel

theorem cost_affine (i : ℕ) (F : ℕ → ℚ) (l x h : ℕ) :
    ((h : ℚ)-l) * cost i (fun a => F a * ((a : ℚ)+x)) =
    ((h : ℚ)-x) * cost i (fun a => F a * ((a : ℚ)+l)) +
    ((x : ℚ)-l) * cost i (fun a => F a * ((a : ℚ)+h)) := by
  unfold cost
  linear_combination 3025 * (diff_affine 12 i 1 F l x h / ((i-1).factorial : ℚ)) +
    25 * (diff_affine 12 i 2 F l x h / ((i-2).factorial : ℚ)) +
    22 * (diff_affine 12 i 3 F l x h / ((i-3).factorial : ℚ))

theorem proper_bound {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12) (hs : IsLegalRemoval γ S)
    (hi : S.card < 12) :
    3025 * newtonCoeff 12 1 S + 25 * newtonCoeff 12 2 S + 22 * newtonCoeff 12 3 S ≤
      16500 * mixedGap 12 10 S := by
  have hr : 10 < 12 := by decide
  let i := S.card
  let P := fun F : ℕ → ℚ => cost i F ≤ 16500 * (F (10+12) / up 10 i - (-1)^i * F 0 / down 12 i)
  have hc' := card_image_of_injOn (shift_inj hr hc hw hs)
  have hp : P (evals (S.image (shift 12))) := by
    apply of_endpoints _ (shift_bounds hr hc hw hs)
    · intro l h he
      rw [hc'] at he
      have H := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp proper_checked i (List.mem_range.mpr hi)) l
        (List.mem_range.mpr (by unfold i; omega)))
      rw [show i-l = h by unfold i; omega] at H
      exact H
    intro F l x h hl hh h₁ h₂
    have hx : (l : ℚ) < x := by exact_mod_cast hl
    have hy : (x : ℚ) < h := by exact_mod_cast hh
    unfold P at *
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans hy))
    linear_combination ((h : ℚ)-x)*h₁ + ((x : ℚ)-l)*h₂ + cost_affine i F l x h
  rw [mixedGap_shift hr hc hw hs, hc']
  unfold P cost i at hp
  rw [diff_eq hr hc hw hs, diff_eq hr hc hw hs, diff_eq hr hc hw hs,
    mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)] at hp
  simp only [evals, Nat.cast_zero, zero_add] at hp ⊢
  exact hp

end LiebAll.Rank.Twelve
