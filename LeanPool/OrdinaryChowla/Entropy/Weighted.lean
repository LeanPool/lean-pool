/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite weighted estimates for message selection

All weights are real and may vanish. The posterior is zero at a position
with zero total incidence weight.
-/

@[expose] public section
noncomputable section

open Finset
namespace Chowla.Entropy

variable {D : Type*} [Fintype D]

/-- Minimize a nonnegative potential with a linear penalty for retaining rows.
One subset controls the total cost and the sum of one-row improvements. -/
theorem select_rows [DecidableEq D] (Φ : Finset D → ℝ) (c : D → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hc : ∀ d, 0 ≤ c d) (hΦ : ∀ G, 0 ≤ Φ G)
    (hzero : (∑ d, c d) = 0 → Φ ∅ = 0) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      θ * (∑ d, (Φ G - Φ (insert d G))) ≤ Φ ∅ := by
  by_cases h : Φ ∅ = 0
  · refine ⟨∅, ?_, ?_⟩
    · rw [sum_empty]
      exact mul_nonneg hθ.le (sum_nonneg fun d _ => hc d)
    · rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos hθ.le (sum_nonpos fun d _ => sub_nonpos.mpr (hΦ _))
  have h0 : 0 < Φ ∅ := lt_of_le_of_ne (hΦ _) (Ne.symm h)
  have hK : 0 < ∑ d, c d := lt_of_le_of_ne (sum_nonneg fun d _ => hc d)
    (Ne.symm fun hz => h (hzero hz))
  let F (G : Finset D) := θ * (∑ d, c d) * Φ G + Φ ∅ * ∑ d ∈ G, c d
  obtain ⟨G, _, hmin⟩ := exists_min_image univ F univ_nonempty
  have hmin' : ∀ T, F G ≤ F T := fun T => hmin T (mem_univ T)
  refine ⟨G, ?_, ?_⟩
  · have he := hmin' ∅
    simp only [F, sum_empty, mul_zero, add_zero] at he
    apply le_of_mul_le_mul_left _ h0
    rw [mul_comm (Φ ∅) (θ * _)]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (mul_pos hθ hK).le (hΦ G))) he
  · have hstep (d : D) :
        θ * (∑ j, c j) * (Φ G - Φ (insert d G)) ≤ Φ ∅ * c d := by
      by_cases hd : d ∈ G
      · rw [insert_eq_of_mem hd, sub_self, mul_zero]
        exact mul_nonneg h0.le (hc d)
      have hi := hmin' (insert d G)
      simp only [F, sum_insert hd, mul_add] at hi
      rw [mul_sub]
      linarith only [hi]
    have hs := sum_le_sum (s := univ) (fun d _ => hstep d)
    rw [← mul_sum, ← mul_sum] at hs
    apply le_of_mul_le_mul_right _ hK
    rw [mul_right_comm]
    exact hs

/-- Total incidence mass at one position. -/
def rowMass (w : D → ℝ) : ℝ := ∑ d, w d

/-- Row posterior at one position. -/
def post (w : D → ℝ) (d : D) : ℝ := w d / rowMass w

/-- Average of the predictions at a position. -/
def blend (w a : D → ℝ) : ℝ := ∑ d, post w d * a d

variable {w : D → ℝ}

theorem rowMass_nonneg (hw : ∀ d, 0 ≤ w d) : 0 ≤ rowMass w :=
  sum_nonneg fun d _ => hw d

theorem post_nonneg (hw : ∀ d, 0 ≤ w d) (d : D) : 0 ≤ post w d :=
  div_nonneg (hw d) (rowMass_nonneg hw)

theorem rowMass_mul_post (hw : ∀ d, 0 ≤ w d) (d : D) :
    rowMass w * post w d = w d := by
  unfold post
  by_cases h : rowMass w = 0
  · have hd := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp h d (mem_univ _)
    rw [h, zero_mul, hd]
  · exact mul_div_cancel₀ _ h

theorem sum_post_le_one (w : D → ℝ) : (∑ d, post w d) ≤ 1 := by
  unfold post
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  change rowMass w / rowMass w ≤ 1
  by_cases h : rowMass w = 0
  · simp [h]
  · rw [div_self h]

theorem rowMass_mul_blend (hw : ∀ d, 0 ≤ w d) (a : D → ℝ) :
    rowMass w * blend w a = ∑ d, w d * a d := by
  simp only [blend, mul_sum, ← mul_assoc, rowMass_mul_post hw]

theorem abs_blend_le_one (hw : ∀ d, 0 ≤ w d) {a : D → ℝ} (ha : ∀ d, |a d| ≤ 1) :
    |blend w a| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := post w) ?_).trans (sum_post_le_one w))
  intro d _
  rw [abs_mul, abs_of_nonneg (post_nonneg hw d)]
  exact mul_le_of_le_one_right (post_nonneg hw d) (ha d)

theorem rowMass_mul_blend_sq_le (hw : ∀ d, 0 ≤ w d) (a : D → ℝ) (y : ℝ) :
    rowMass w * (y - blend w a) ^ 2 ≤ ∑ d, w d * (y - a d) ^ 2 := by
  let z := blend w a
  have hz : (∑ d, w d * (z - a d)) = 0 := by
    rw [show (∑ d, w d * (z - a d)) = (∑ d, w d) * z - ∑ d, w d * a d by
      simp only [mul_sub, sum_sub_distrib, sum_mul]]
    exact sub_eq_zero.mpr (rowMass_mul_blend hw a)
  calc
    _ = ∑ d, (w d * (y - z) ^ 2 + 2 * (y - z) * (w d * (z - a d))) := by
      rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, ← sum_mul]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun d _ => ?_
      linarith only [mul_nonneg (hw d) (sq_nonneg (z - a d))]

/-- Pair expansion with a single power of the position mass. -/
theorem rowMass_mul_blend_sub_sq (hw : ∀ d, 0 ≤ w d) (a b : D → ℝ) :
    rowMass w * (blend w a - blend w b) ^ 2 =
      ∑ d, ∑ d', w d * post w d' * ((a d - b d) * (a d' - b d')) := by
  have hs : blend w a - blend w b = blend w (fun d => a d - b d) := by
    simp only [blend, mul_sub, sum_sub_distrib]
  rw [hs, sq, ← mul_assoc, rowMass_mul_blend hw, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [blend, mul_sum]
  exact sum_congr rfl fun d' _ => by ring

/-- Weighted Euclidean triangle inequality with no loss on either input. -/
theorem sqrt_weighted_triangle {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (x y z : ι → ℝ) :
    √(∑ i, p i * (x i - z i) ^ 2) ≤
      √(∑ i, p i * (x i - y i) ^ 2) + √(∑ i, p i * (y i - z i) ^ 2) := by
  let f i := p i * (x i - y i) ^ 2
  let g i := p i * (y i - z i) ^ 2
  let r i := p i * ((x i - y i) * (y i - z i))
  have hf : ∀ i ∈ (univ : Finset ι), 0 ≤ f i := fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hg : ∀ i ∈ (univ : Finset ι), 0 ≤ g i := fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := r) hf hg
    (fun i _ => le_of_eq (by unfold r f g; ring))
  have h := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul (sum_nonneg hf)] at h
  change _ ≤ √(∑ i, f i) + √(∑ i, g i)
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (sum_nonneg hf),
    Real.sq_sqrt (sum_nonneg hg)]
  calc
    _ = (∑ i, f i) + 2 * (∑ i, r i) + ∑ i, g i := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f r g
      ring
    _ ≤ _ := by linarith only [h]

end Chowla.Entropy
