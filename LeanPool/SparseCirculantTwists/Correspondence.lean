/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Minimum
public import Mathlib.Analysis.Asymptotics.Defs

/-! # Correspondence -/

@[expose] public section

noncomputable section
namespace Twist
open Filter Asymptotics
variable {n : ℕ} [NeZero n]

theorem sum_sin_twist (k : ZMod n) : ∑ u, Real.sin (twist k u) = 0 := by
  have he : ∑ u, Real.sin (twist k u) = -∑ u, Real.sin (twist k u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' Neg.neg Neg.neg (by simp) (by simp)
      (fun u _ => neg_neg u) (fun u _ => neg_neg u) ?_
    intro u _
    have hz : twist k 0 = 0 := by simp [twist, angle]
    rw [← zero_sub u, ← sin_diff, hz, zero_sub, Real.sin_neg, neg_neg]
  linarith

/-- The actual signed-neighbor Jacobian quantity in TSS equation (5). -/
def jacobianMode (T : Finset (ZMod n)) (p k : ZMod n) : ℝ :=
  ∑ a ∈ (circulant T).neighborFinset 0,
    Real.cos (twist p a) * (-1 + Real.cos (twist k a))

theorem jacobianMode_eq (T : Finset (ZMod n)) (p k : ZMod n) :
    jacobianMode T p k = -modeSum T p k := by
  unfold jacobianMode modeSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem stable_jacobianMode_neg {T : Finset (ZMod n)} {p : ZMod n} (hs : Stable T p)
    {k : ZMod n} (hk : k ≠ 0) : jacobianMode T p k < 0 := by
  have hx : (fun u => Real.cos (twist k u)) ≠ 0 := by
    intro he
    have h := congrFun he 0
    simp [twist, angle] at h
  have hc := hs _ hx (sum_cos_twist hk)
  have hsin : 0 ≤ form (circulant T) (twist p) (fun u => Real.sin (twist k u)) := by
    by_cases h : (fun u => Real.sin (twist k u)) = 0
    · rw [h]; simp [form]
    exact (hs _ h (sum_sin_twist k)).le
  have h := add_pos_of_pos_of_nonneg hc hsin
  rw [form_cos_add_form_sin] at h
  rw [jacobianMode_eq, neg_neg_iff_pos]
  exact pos_of_mul_pos_right h (Nat.cast_nonneg n)

/-- The finite TSS conclusion, with equilibrium and strict Jacobian signs explicit. -/
theorem tss_finite {T : Finset (ZMod n)} (hc : (circulant T).Connected)
    (h : ((circulant T).degree 0 : ℝ) < Real.logb 2 n) :
    ∃ p : ZMod n, p ≠ 0 ∧ field (circulant T) (twist p) = 0 ∧ Stable T p ∧
      ∀ k, k ≠ 0 → jacobianMode T p k < 0 := by
  obtain ⟨p, hp, hs⟩ := exists_stable_log hc h
  exact ⟨p, hp, equilibrium T p, hs, fun _ hk => stable_jacobianMode_neg hs hk⟩

/-- Any sequence of orders tending to infinity, with the little-o
interpretation of the sparseness hypothesis in TSS section IV. -/
theorem tss_asymptotic (N : ℕ → ℕ) [∀ j, NeZero (N j)]
    (T : ∀ j, Finset (ZMod (N j))) (hN : Tendsto N atTop atTop)
    (hc : ∀ᶠ j in atTop, (circulant (T j)).Connected)
    (h : (fun j => ((circulant (T j)).degree 0 : ℝ)) =o[atTop]
      (fun j => Real.logb 2 (N j))) :
    ∀ᶠ j in atTop, ∃ p : ZMod (N j), p ≠ 0 ∧ field (circulant (T j)) (twist p) = 0 ∧
      Stable (T j) p ∧ ∀ k, k ≠ 0 → jacobianMode (T j) p k < 0 := by
  filter_upwards [hc, hN.eventually (eventually_gt_atTop 1),
    h.bound (by norm_num : (0 : ℝ) < 1 / 2)] with j hj hn hb
  have hpos : 0 < Real.logb 2 (N j) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  simp only [Real.norm_eq_abs, abs_of_pos hpos, Nat.abs_cast] at hb
  apply tss_finite hj
  linarith

end Twist
