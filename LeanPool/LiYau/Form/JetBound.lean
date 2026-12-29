/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Jet

/-! # Factorial bounds for time derivatives of global heat pairings -/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped ContDiff
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {t s r : ℝ} {u v : Lp ℝ 2 μ}

theorem jet_iteration (n : ℕ) (hr : 0 < r) (ht : n * r < t) (v : Lp ℝ 2 μ) :
    ‖h.jet n t v‖ ≤ (1/r)^n * ‖v‖ := by
  induction n generalizing t v with
  | zero => simpa using h.heat_contract t v
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have j := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ)*r)) ht
    rw [h.jet_shift n hr j,pow_succ,mul_assoc]
    refine (ih (by linarith : (n:ℝ)*r < t-r) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    obtain ⟨g,_,d,q⟩ := h.heat_equation hr v
    rw [h.jet_one,d.deriv,norm_neg,div_mul_eq_mul_div,one_mul,le_div_iff₀ hr,mul_comm]
    exact q

theorem jet_factorial (n : ℕ) (hs : 0 < s) (j : s ≤ t) (v : Lp ℝ 2 μ) :
    ‖h.jet n t v‖ ≤ (2*exp 1/s)^n * (n.factorial:ℝ) * ‖v‖ := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using h.heat_contract t v
  let r := s/(2*n)
  have p : 0 < r := by unfold r; positivity
  have e : (n:ℝ)*r = s/2 := by unfold r; field_simp
  refine (h.jet_iteration n p (e.trans_lt ((half_lt_self hs).trans_le j)) v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have H := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp n (by positivity) n)
  rw [show exp (n:ℝ) = exp 1 ^ n by rw [← Real.exp_natCast_mul,mul_one]] at H
  rw [show 1/r = (2/s)*n by unfold r;field_simp,mul_pow]
  refine (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (2/s)^n)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,div_mul_eq_mul_div]

theorem jet_pair_eq (n : ℕ) (ht : 0 < t) (u v : Lp ℝ 2 μ) :
    iteratedDeriv n (fun s => inner ℝ (h.heat s u) v) t = inner ℝ (h.jet n t u) v := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have j := (h.jet_deriv n ht u).inner ℝ (hasDerivAt_const t v)
    rw [inner_zero_right,zero_add] at j
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply j.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    exact ih hx

end
end LiYau.FormData.IsDirichlet
