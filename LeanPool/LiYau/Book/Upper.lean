/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Score

/-! # A uniform upper bound for every coefficient above the threshold -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
variable {x y : Page d}

/-- The dimension and page-count bound for the kernel score. -/
def cost (d N : ℕ) (δ : ℝ) := dim d * δ/2 + δ + N - 1

theorem threshold_one (p : 2 ≤ N) : 1 ≤ threshold N := by
  unfold threshold
  nlinarith [pages p]

theorem cost_pos (d : ℕ) (p : 2 ≤ N) (e : threshold N ≤ δ) : 0 < cost d N δ := by
  have b := (threshold_one p).trans e
  have i : 0 < dim d := by unfold dim; positivity
  unfold cost
  linarith [pages p,mul_pos i (zero_lt_one.trans_le b)]

theorem adjust_bounds (same : Bool) (p : 2 ≤ N) (b : 0 ≤ v) :
    0 ≤ adjust N same v ∧ adjust N same v ≤ ((N:ℝ)-2)/2 ∧
    4 * adjust N same v * (1+adjust N same v) ≤ threshold N - 1 ∧ adjust N same v * v ≤ 1 := by
  cases same
  · simp only [adjust,Bool.false_eq_true,ite_false]
    refine ⟨le_rfl,?_,?_,?_⟩
    all_goals linarith [pages p,threshold_one p]
  exact ⟨(q_bounds p b).1,(q_bounds p b).2,q_square p b,q_mul p b⟩

theorem score_bound (d : ℕ) (same : Bool) (p : 2 ≤ N) (e : threshold N ≤ δ) (h : 0 < t)
    (a : 0 ≤ r) (b : 0 ≤ s) (k : 0 ≤ D) :
    score d N same δ t r s D ≤ cost d N δ := by
  let Q := adjust N same (r*s/t)
  let W := D + gap same r s ^ 2
  obtain ⟨i,j,l,w⟩ := adjust_bounds same p (div_nonneg (mul_nonneg a b) h.le)
  change 0 ≤ Q at i
  change Q ≤ _ at j
  change 4*Q*(1+Q) ≤ _ at l
  have u : 0 ≤ W := add_nonneg k (sq_nonneg _)
  have f : r^2 ≤ W + 2*r*s := by
    unfold W gap
    cases same <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
      nlinarith [mul_nonneg a b,sq_nonneg s]
  have z : Q*(1+Q)*r^2/t ≤ (δ-1)*W/(4*t) + 2*(1+Q)*(Q*(r*s/t)) := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left f
      (show 0 ≤ Q*(1+Q) by positivity)) h.le).trans
    field_simp
    linarith [mul_le_mul_of_nonneg_right (l.trans (sub_le_sub_right e 1)) u]
  have o := (threshold_one p).trans e
  have y := mul_le_mul_of_nonneg_left w (show 0 ≤ δ+1+2*Q by linarith)
  change _ * (Q * _) ≤ _ at y
  change dim d * δ/2 - (δ-1)*W/(4*t) + Q*(1+Q)*r^2/t + (δ-1)*Q*(r*s/t) ≤ _
  unfold cost
  linarith only [z,y,j]

end
end LiYau.Book
