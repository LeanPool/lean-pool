/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Transport
public import LeanPool.FourTranslations.Boundary

/-! # From geometric jumps to directional endpoint sums -/
@[expose] public section

namespace FourTranslations
open Finset
noncomputable section

variable {d x a b : ℂ} {n : ℕ} {r : ℂ} {E : Type} [AddCommGroup E]

private def jumpEdge (d x a b : ℂ) (s : ℝ) :=
  crossing d x s 1 a b - crossing d x s (-1) a b

private theorem ahead_order {s : ℝ} (ha : ¬ahead d x s a) (hb : ahead d x s b) :
    0 < proj d (b - a) := by
  classical
  rw [show b - a = (b - x) - (a - x) by abel, proj_sub]
  unfold ahead at ha hb
  by_cases e : proj d (a - x) = 0
  · split_ifs at ha hb <;> linarith
  rw [ite_eq_right e] at ha
  have l := lt_of_le_of_ne (le_of_not_gt ha) e
  split_ifs at hb <;> linarith

open Classical in
private theorem inline_jump (col : turn a b x = 0) (par : cross (b - a) d = 0) (s : ℝ) :
    jumpEdge d x a b s =
    (if ahead d x s b then 1 else 0) - (if ahead d x s a then 1 else 0) := by
  classical
  by_cases h : ahead d x s a <;> by_cases k : ahead d x s b
  · simp [jumpEdge, crossing, h, k]
  · have p := ahead_order k h
    have neg_proj : proj d (-(b - a)) = -proj d (b - a) := by
      simp [proj]; ring
    rw [show a - b = -(b - a) by abel, neg_proj, neg_pos] at p
    simp [jumpEdge, crossing, h, k, leftOf, lead, par, col, p, not_lt.mpr p.le]
  · have p := ahead_order h k
    simp [jumpEdge, crossing, h, k, leftOf, lead, par, col, p, not_lt.mpr p.le]
  simp [jumpEdge, crossing, h, k]

/-- The integer-valued point mass at `a`. -/
def atom (a x : ℂ) : ℤ := if x = a then 1 else 0

open Classical in
private theorem ahead_change (hd : d ≠ 0) (col : cross d (a - x) = 0) :
    (if ahead d x (-1) a then (1 : ℤ) else 0) -
    (if ahead d x 1 a then 1 else 0) = atom a x := by
  classical
  by_cases p : proj d (a - x) = 0
  · have z := sub_eq_zero.mp (proj_cross_inj hd p col)
    subst a
    norm_num [atom, ahead, proj]
  have e : a ≠ x := by intro e; subst a; simp [proj] at p
  simp [atom, ahead, p, e.symm]

theorem edge_change (hd : d ≠ 0) (ab : a ≠ b) (x : ℂ) :
    (crossing d x 1 1 a b - crossing d x 1 (-1) a b) -
    (crossing d x (-1) 1 a b - crossing d x (-1) (-1) a b) =
    if cross d (b - a) = 0 then atom a x - atom b x else 0 := by
  classical
  by_cases col : turn a b x = 0
  · by_cases par : cross (b - a) d = 0
    · have g : cross d (b - a) = 0 := by rw [cross_comm, par, neg_zero]
      have h : cross d (a - x) = 0 := by
        have p : cross (x - a) (b - a) = 0 := by rw [cross_comm]; exact neg_eq_zero.mpr col
        rw [show a - x = -(x - a) by abel, cross_neg,
          common_parallel (sub_ne_zero.mpr ab.symm) g p, neg_zero]
      have k : cross d (b - x) = 0 := by
        rw [show b - x = (b - a) + (a - x) by abel, cross_add, g, h, add_zero]
      change jumpEdge d x a b 1 - jumpEdge d x a b (-1) = _
      rw [ite_eq_left g, inline_jump col par, inline_jump col par,
        ← ahead_change hd h, ← ahead_change hd k]
      abel
    have g : cross d (b - a) ≠ 0 := by rw [cross_comm]; exact neg_ne_zero.mpr par
    simp [crossing, leftOf, lead, col, g, par]
  have p : x ≠ a := by intro h; subst x; simp [turn] at col
  have q : x ≠ b := by intro h; subst x; simp [turn] at col
  simp [crossing, leftOf, lead, col, atom, p, q]

/-- The difference of endpoint masses for an edge parallel to the test direction. -/
def endpoint (d a b x : ℂ) :=
  if cross d (b - a) = 0 then atom a x - atom b x else 0

theorem regular_corner (hn : 3 ≤ n) (hr : r ≠ 0) (hd : d ≠ 0) (o x : ℂ) :
    corner (regular n o r) d x =
    ∑ i ∈ range n, endpoint d (vertex n o r i) (vertex n o r (i + 1)) x := by
  classical
  have neg : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [corner, jump, regular_boundary hn hr hd one_ne_zero one_ne_zero,
    regular_boundary hn hr hd one_ne_zero neg, regular_boundary hn hr hd neg one_ne_zero,
    regular_boundary hn hr hd neg neg, ChainTest.rim, ray,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => edge_change hd (next_ne (fan_pos hn hr o i)) x

private theorem atom_support (f : ℂ → E) (a : ℂ) :
    (Function.support fun x => atom a x • f x) ⊆ ({a} : Set ℂ) := by
  classical
  intro x h
  exact Classical.byContradiction fun e => h (by simp [atom, show x ≠ a from e])

private theorem atom_value (f : ℂ → E) (a : ℂ) : ∑ᶠ x, atom a x • f x = f a := by
  classical
  rw [finsum_eq_single _ a (fun x h => by simp [atom, h])]
  simp [atom]

theorem endpoint_support (f : ℂ → E) (d a b : ℂ) :
    (Function.support fun x => endpoint d a b x • f x).Finite := by
  classical
  refine ((Set.finite_singleton b).insert a).subset ?_
  intro x h
  by_contra p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at p
  exact h (by simp [endpoint, atom, p.1, p.2])

theorem endpoint_value (f : ℂ → E) (d a b : ℂ) :
    ∑ᶠ x, endpoint d a b x • f x = if cross d (b - a) = 0 then f a - f b else 0 := by
  classical
  by_cases e : cross d (b - a) = 0
  · have fin (a) := (Set.finite_singleton a).subset (atom_support f a)
    simp only [endpoint, ite_eq_left e, sub_smul]
    rw [finsum_sub_distrib (fin a) (fin b), atom_value, atom_value]
  simp [endpoint, e]

/-- The bridge from closed triangle - union geometry to the rank argument. -/
theorem regular_weight (hn : 3 ≤ n) (hr : r ≠ 0) (hd : d ≠ 0) (o : ℂ) (f : ℂ → E) :
    weight (regular n o r) d f = trace n o r d f := by
  classical
  simp only [weight, regular_corner hn hr hd, sum_smul]
  rw [finsum_sum_comm _ _ (fun i _ => endpoint_support f _ _ _)]
  simp only [trace, endpoint_value, vertex, add_sub_add_left_eq_sub, side]
  exact Finset.sum_congr rfl fun _ _ => ite_cond_congr rfl

end
end FourTranslations
