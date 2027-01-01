/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Circle
public import LeanPool.LiYau.Interval.Evolution

/-! # The cosine series for the Neumann heat kernel -/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace LiYau.Interval
noncomputable section

/-- The reciprocal squared norm of a Neumann cosine mode. -/
def weight (n : ℕ) : ℝ := if n = 0 then 1 else 2
/-- One cosine-mode term in the Neumann heat-kernel expansion. -/
def term (n : ℕ) (t : ℝ) (x y : X) := weight n * wave n t x * cosine n y
/-- The Neumann heat kernel defined by its cosine expansion. -/
def kernel (t : ℝ) (x y : X) := ∑' n, term n t x y

lemma decay_bound (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    decay n t ≤ exp (-a) ^ n := by
  rw [← exp_natCast_mul]
  apply exp_le_exp.mpr
  have hn : (n : ℝ) ≤ rate n := by
    have h : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    unfold rate freq
    exact h.trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])) _)
  have := mul_le_mul hn ht ha.le (show 0 ≤ rate n from sq_nonneg _)
  linarith

lemma term_bound (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (x y : X) :
    ‖term n t x y‖ ≤ 2 * exp (-a) ^ n := by
  have hw : |weight n| ≤ 2 := by unfold weight; split <;> norm_num
  have h : 0 < decay n t := exp_pos _
  rw [term,wave,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos h]
  calc
    _ ≤ 2 * (exp (-a) ^ n * 1) * 1 := by
      exact mul_le_mul (mul_le_mul hw (mul_le_mul (decay_bound n ha ht)
        (abs_cos_le_one _) (abs_nonneg _) (by positivity)) (by positivity) (by norm_num))
        (abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma majorant {a : ℝ} (ha : 0 < a) : Summable (fun n : ℕ => 2 * exp (-a)^n) :=
  (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))).mul_left _

theorem kernel_summable {t : ℝ} (ht : 0 < t) (x y : X) :
    Summable (fun n => term n t x y) :=
  (majorant ht).of_norm_bounded (fun n => term_bound n ht le_rfl x y)

theorem kernel_symm (t : ℝ) (x y : X) : kernel t x y = kernel t y x := by
  apply tsum_congr
  intro n
  unfold term wave
  ring

theorem kernel_continuous : ContinuousOn (fun q : ℝ × X × X => kernel q.1 q.2.1 q.2.2)
    (Ioi 0 ×ˢ univ) := by
  intro q hq
  have ht : 0 < q.1 := hq.1
  let V : Set (ℝ × X × X) := Ioi (q.1/2) ×ˢ univ
  have ha : 0 < q.1/2 := by positivity
  have hc : ContinuousOn (fun p : ℝ × X × X => kernel p.1 p.2.1 p.2.2) V := by
    apply continuousOn_tsum (s := V) (f := fun n (p : ℝ × X × X) => term n p.1 p.2.1 p.2.2)
      _ (majorant ha) (fun n p hp => term_bound n ha (le_of_lt hp.1) _ _)
    intro n
    unfold term wave decay cosine
    have continuousTerm : Continuous (fun p : ℝ × X × X => term n p.1 p.2.1 p.2.2) := by
      unfold term wave decay cosine
      fun_prop
    exact continuousTerm.continuousOn
  exact (hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show q ∈ V from ⟨half_lt_self ht,mem_univ _⟩))).continuousWithinAt

lemma kernel_slice {t : ℝ} (ht : 0 < t) (x : X) : Continuous (kernel t x) :=
  kernel_continuous.comp_continuous (f := fun z : X => (t,x,z)) (by fun_prop)
    (fun z => ⟨ht,mem_univ _⟩)

/-- Integrate a kernel row against a continuous test by integrating each mode. -/
theorem kernel_integral {t : ℝ} (ht : 0 < t) (x : X) {f : X → ℝ} (hf : Continuous f) :
    (∫ y, kernel t x y * f y) =
      ∑' n, weight n * wave n t x * ∫ y : X, cosine n y * f y := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let g := fun n (y : X) => term n t x y * f y
  have hi (n) : Integrable (g n) volume := by
    have hc : Continuous (g n) := by unfold g term cosine; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun n => ∫ y, ‖g n y‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      _ ((majorant ht).mul_right B)
    intro n
    have h := integral_mono (hi n).norm (integrable_const (2 * exp (-t)^n * B))
      (show (fun y => ‖g n y‖) ≤ fun _ => 2 * exp (-t)^n * B from fun y => by
        unfold g
        simp only [norm_mul]
        exact mul_le_mul (term_bound n ht le_rfl x y) (hB y (mem_univ _)) (norm_nonneg _)
          (by positivity))
    simpa using h
  calc
    _ = ∫ y, ∑' n, g n y := by simp only [kernel,g,tsum_mul_right]
    _ = ∑' n, ∫ y, g n y := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := tsum_congr fun n => by simp only [g,term,mul_assoc,integral_const_mul]

end
end LiYau.Interval
