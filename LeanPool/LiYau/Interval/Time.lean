/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import LeanPool.LiYau.Interval.Kernel

/-! # Time derivatives of all orders for the Neumann cosine series -/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace LiYau.Interval
noncomputable section

/-- The k-th time derivative of a single cosine-mode kernel term. -/
def timeTerm (k n : ℕ) (t : ℝ) (x y : X) := (-rate n)^k * term n t x y

/-- The series of k-th time derivatives of the cosine-mode kernel terms. -/
def timeSeries (k : ℕ) (t : ℝ) (x y : X) := ∑' n, timeTerm k n t x y

@[simp] theorem timeSeries_zero : timeSeries 0 = kernel := by
  funext t x y
  simp [timeSeries,timeTerm,kernel]

lemma timeTerm_deriv (k n : ℕ) (t : ℝ) (x y : X) :
    HasDerivAt (fun s => timeTerm k n s x y) (timeTerm (k+1) n t x y) t := by
  unfold timeTerm term
  convert (((wave_deriv n t x).const_mul (weight n)).mul_const (cosine n y)).const_mul
    ((-rate n)^k) using 1
  ring

/-- Uniform in both spatial variables and in t ≥ a. -/
def timeBound (k : ℕ) (a : ℝ) (n : ℕ) := rate n ^ k * (2 * exp (-a)^n)

lemma timeBound_summable (k : ℕ) {a : ℝ} (ha : 0 < a) : Summable (timeBound k a) := by
  have h : ‖exp (-a)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    linarith
  refine ((summable_pow_mul_geometric_of_norm_lt_one (2*k) h).mul_left
    (2 * (π^2)^k)).congr ?_
  intro n
  unfold timeBound rate freq
  rw [mul_pow,pow_mul,mul_pow]
  ring

lemma timeTerm_bound (k n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (x y : X) :
    ‖timeTerm k n t x y‖ ≤ timeBound k a n := by
  have hr : 0 ≤ rate n := sq_nonneg _
  rw [timeTerm,norm_mul,norm_pow,norm_neg,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (term_bound n ha ht x y) (pow_nonneg hr k)

theorem timeSeries_summable (k : ℕ) {t : ℝ} (ht : 0 < t) (x y : X) :
    Summable (fun n => timeTerm k n t x y) :=
  (timeBound_summable k ht).of_norm_bounded (fun n => timeTerm_bound k n ht le_rfl x y)

theorem timeSeries_bound (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (x y : X) :
    ‖timeSeries k t x y‖ ≤ ∑' n, timeBound k a n := by
  have hs := (timeSeries_summable k (ha.trans_le ht) x y).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun n => timeTerm_bound k n ha ht x y) (timeBound_summable k ha))

theorem timeSeries_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x y : X) :
    HasDerivAt (fun s => timeSeries k s x y) (timeSeries (k+1) t x y) t := by
  have ha := half_pos ht
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n s => timeTerm k n s x y) (g' := fun n s => timeTerm (k+1) n s x y)
    (timeBound_summable (k+1) ha) isOpen_Ioi isPreconnected_Ioi
    (fun n s _ => timeTerm_deriv k n s x y)
    (fun n s hs => timeTerm_bound _ _ ha (le_of_lt hs) x y)
    (half_lt_self ht) (timeSeries_summable k ht x y) (half_lt_self ht)

theorem kernel_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : X) :
    HasDerivAt (fun s => kernel s x y) (timeSeries 1 t x y) t := by
  simpa only [timeSeries_zero] using timeSeries_deriv 0 ht x y

theorem kernel_iteratedDeriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x y : X) :
    iteratedDeriv k (fun s => kernel s x y) t = timeSeries k t x y := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (timeSeries_deriv k ht x y).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ih hs

theorem timeSeries_continuous (k : ℕ) :
    ContinuousOn (fun q : ℝ × X × X => timeSeries k q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  intro q hq
  have ht : 0 < q.1 := hq.1
  let V : Set (ℝ × X × X) := Ioi (q.1/2) ×ˢ univ
  have ha := half_pos ht
  have hc : ContinuousOn (fun p : ℝ × X × X => timeSeries k p.1 p.2.1 p.2.2) V := by
    apply continuousOn_tsum (s := V) (f := fun n (p : ℝ × X × X) => timeTerm k n p.1 p.2.1 p.2.2)
      _ (timeBound_summable k ha) (fun n p hp => timeTerm_bound k n ha (le_of_lt hp.1) _ _)
    intro n
    exact (show Continuous (fun p : ℝ × X × X => timeTerm k n p.1 p.2.1 p.2.2) by
      unfold timeTerm term wave decay cosine
      fun_prop).continuousOn
  exact (hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show q ∈ V from ⟨half_lt_self ht,mem_univ _⟩))).continuousWithinAt

end
end LiYau.Interval
