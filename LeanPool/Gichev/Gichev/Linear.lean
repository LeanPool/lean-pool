/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Winding

/-!
# Winding of linear maps about a center
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real
open scoped ComplexConjugate

/-- One counterclockwise circuit of the complex unit circle beginning at one. -/
def turn (t : I) := Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)
theorem turn_cont : Continuous turn := by unfold turn; fun_prop
theorem turn_winds : Winds turn 1 := by
  refine ⟨fun _ => Complex.exp_ne_zero _, fun t => 2 * π * t, by fun_prop, by simp, fun t => ?_⟩
  rw [turn, Complex.arg_exp_mul_I, Angle.coe_toIocMod]

theorem turn_closed : turn 1 = turn 0 := by
  simp only [turn, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [cos_two_pi, sin_two_pi]

theorem around_closed (c : Point) (r : ℝ) : around c r 1 = around c r 0 := by
  simp [around, cos_two_pi, sin_two_pi]

theorem on_circle (c : Point) (r : ℝ) (t : I) :
    distanceSq c (around c r t) = r ^ 2 := by
  simp only [distanceSq, around, add_sub_cancel_left, mul_pow, ← mul_add,
    cos_sq_add_sin_sq, mul_one]

theorem unit_sq (s : I) : (s : ℝ) ^ 2 ≤ 1 := by nlinarith [s.property.1, s.property.2]

/-- The real-linear map from the plane to the complex numbers with columns `a` and `b`. -/
def lin (a b : ℂ) (v : Point) := a * (v.1 : ℂ) + b * (v.2 : ℂ)
/-- Signed area of the parallelogram spanned by the two complex column vectors. -/
def cross (a b : ℂ) := a.re * b.im - a.im * b.re

theorem lin_ne_zero {a b : ℂ} {v : Point} (h : cross a b ≠ 0) (hv : v ≠ 0) :
    lin a b v ≠ 0 := by
  intro he
  have he₁ := congrArg Complex.re he
  have he₂ := congrArg Complex.im he
  simp only [lin, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, zero_add,
      Complex.zero_im] at he₁ he₂
  apply hv
  apply Prod.ext
  · apply (mul_eq_zero.mp (show cross a b * v.1 = 0 by
      unfold cross; linear_combination b.im * he₁ - b.re * he₂)).resolve_left h
  · apply (mul_eq_zero.mp (show cross a b * v.2 = 0 by
      unfold cross; linear_combination a.re * he₂ - a.im * he₁)).resolve_left h

theorem lin_pos {a b : ℂ} {r : ℝ} (h : 0 < cross a b) (hr : 0 < r) :
    Winds (fun t => lin a b (around 0 r t)) 1 := by
  have ha : a ≠ 0 := by intro he; simp [he, cross] at h
  have h₀ : 0 < cross a (a * Complex.I) := by
    simpa [cross, Complex.normSq_apply] using Complex.normSq_pos.mpr ha
  let B (s : I) := ((1 - s : ℝ) : ℂ) * (a * Complex.I) + ((s : ℝ) : ℂ) * b
  have hb (s : I) : 0 < cross a (B s) := by
    have hh : cross a (B s) = (1 - s) * cross a (a * Complex.I) + s * cross a b := by
      simp [cross, B]; ring
    rw [hh]
    by_cases hz : (s : ℝ) = 0
    · simpa [hz] using h₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.property.2) h₀.le)
      (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hz)) h)
  let F (s t : I) := lin a (B s) (around 0 r t)
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F lin B around; fun_prop
  have hn (s t : I) : F s t ≠ 0 := by
    apply lin_ne_zero (hb s).ne'
    intro he
    have := on_circle 0 r t
    rw [he] at this
    simp only [distanceSq, Prod.fst_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Prod.snd_zero, add_zero] at this
    exact (sq_pos_of_pos hr).ne this
  have he : F 0 = fun t => (a * r) * turn t := by
    funext t
    simp only [F, lin, around, B, turn, Complex.exp_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos]
    simp; ring
  have he' : F 1 = fun t => lin a b (around 0 r t) := by simp [F, B]
  rw [← he', ← winds_homotopy F hc (by intro s; unfold F; rw [around_closed]) hn, he]
  simpa only [zero_add] using
    (Winds.const (mul_ne_zero ha (Complex.ofReal_ne_zero.mpr hr.ne'))).mul turn_winds

theorem lin_center {a b : ℂ} {r : ℝ} (h : cross a b ≠ 0) (hr : 0 < r) :
    Winds (fun t => lin a b (around 0 r t)) (sgn (cross a b)) := by
  rcases h.lt_or_gt with h|h
  · have hh : 0 < cross (conj a) (conj b) := by
      simp only [cross, Complex.conj_re, Complex.conj_im]; unfold cross at h; linarith
    simpa [sgn, h, not_lt.mpr h.le, lin] using (lin_pos hh hr).conj
  · simpa [sgn, h] using lin_pos h hr

theorem lin_winds {a b : ℂ} {r : ℝ} {c p : Point} (h : cross a b ≠ 0)
    (hr : 0 < r) (hp : distanceSq c p < r ^ 2) :
    Winds (fun t => lin a b (around c r t - p)) (sgn (cross a b)) := by
  let P (s : I) := (s : ℝ) • (p - c)
  let F (s t : I) := lin a b (around 0 r t - P s)
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F lin P around; fun_prop
  have hn (s t : I) : F s t ≠ 0 := by
    apply lin_ne_zero h
    intro he
    have hh := on_circle 0 r t
    rw [sub_eq_zero.mp he] at hh
    have heq : distanceSq 0 (P s) = (s : ℝ) ^ 2 * distanceSq c p := by
      simp [distanceSq, P, mul_pow, mul_add]
    rw [heq] at hh
    have hnn : 0 ≤ distanceSq c p := by unfold distanceSq; positivity
    nlinarith [mul_le_mul_of_nonneg_right (unit_sq s) hnn]
  have he : F 1 = fun t => lin a b (around c r t - p) := by
    funext t; simp [F, around, P, lin]; ring
  rw [← he, ← winds_homotopy F hc (by intro s; unfold F; rw [around_closed]) hn]
  simpa [F, P] using lin_center h hr

end ForgetDB.Harmonics.Signed.Gichev
