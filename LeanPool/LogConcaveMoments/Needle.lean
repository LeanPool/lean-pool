/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import LeanPool.LogConcaveMoments.Defs
public import LeanPool.LogConcaveMoments.ExpLC

/-! The moment inequality for exponential densities on an interval. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set

lemma aff (p q : ℝ) : ConvexOn ℝ (Ici (0 : ℝ)) fun s => s * p + q :=
  ⟨convex_Ici _, fun x _ y _ c d _ _ h => le_of_eq (by
    simp only [smul_eq_mul]; linear_combination (-q) * h)⟩

lemma cont_abs_rpow {s : ℝ} (hs : 0 ≤ s) : Continuous fun x : ℝ => |x| ^ s :=
  (continuous_rpow_const hs).comp continuous_abs

lemma J_pos {a b l s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    0 < (1 + s) * ∫ u in (-a)..b, |u| ^ s * exp (l * u) := by
  have := cont_abs_rpow hs
  have : 0 < ∫ u in (-a)..b, |u| ^ s * exp (l * u) := by
    refine intervalIntegral.integral_pos (by linarith) (by fun_prop)
      (fun x _ => by positivity) ⟨b, right_mem_Icc.2 (by linarith), ?_⟩
    have : 0 < |b| := abs_pos.2 hb.ne'
    positivity
  positivity

lemma centered_neg {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hm : ∫ u in (-a)..b, u * exp (-L * u) = 0) :
    ConvexOn ℝ (Ici 0) fun s => log ((1 + s) * ∫ u in (-a)..b, |u| ^ s * exp (-L * u)) := by
  have h1 : ∫ x in (-(L * a))..(L * b), x * exp (-x) = 0 := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := -a) (b := b) (c := L)
      (f := fun x => x * exp (-x))
    rw [mul_neg] at this
    rw [← this]
    have e : ∀ x, L * x * exp (-(L * x)) = L * (x * exp (-L * x)) := fun x => by
      rw [neg_mul]; ring
    simp only [e, intervalIntegral.integral_const_mul, hm, mul_zero]
  have main := (expLC (mul_pos hL ha) (mul_pos hL hb) h1).add (aff (-log L) (-log L))
  refine main.congr fun s hs => ?_
  have hs : (0 : ℝ) ≤ s := hs
  have e2 : ∫ x in (-(L * a))..(L * b), |x| ^ s * exp (-x) =
      L * (L ^ s * ∫ u in (-a)..b, |u| ^ s * exp (-L * u)) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := -a) (b := b) (c := L)
      (f := fun x => |x| ^ s * exp (-x))
    rw [mul_neg] at this
    rw [← this, ← intervalIntegral.integral_const_mul (L ^ s)]
    refine congrArg (L * ·) ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [abs_mul, abs_of_pos hL, mul_rpow hL.le (abs_nonneg x), neg_mul]; ring
  have hJ := J_pos (l := -L) ha hb hs
  simp only [Pi.add_apply]
  rw [e2, show (1 + s) * (L * (L ^ s * ∫ u in (-a)..b, |u| ^ s * exp (-L * u))) =
    (L * L ^ s) * ((1 + s) * ∫ u in (-a)..b, |u| ^ s * exp (-L * u)) by ring,
    log_mul (by positivity) hJ.ne', log_mul hL.ne' (by positivity), log_rpow hL]
  ring

lemma reflect_int (g : ℝ → ℝ) (a b : ℝ) : ∫ u in (-a)..b, g u = ∫ u in (-b)..a, g (-u) := by
  rw [intervalIntegral.integral_comp_neg, neg_neg]

theorem centered {a b l : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : ∫ u in (-a)..b, u * exp (l * u) = 0) :
    ConvexOn ℝ (Ici 0) fun s => log ((1 + s) * ∫ u in (-a)..b, |u| ^ s * exp (l * u)) := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · have := centered_neg (L := -l) ha hb (by linarith) (by simpa using hm)
    simpa using this
  · have hab : a = b := by
      simp only [zero_mul, exp_zero, mul_one, integral_id] at hm
      nlinarith
    subst hab
    refine (aff (log a) (log a + log 2)).congr fun s hs => ?_
    have hs : (0 : ℝ) ≤ s := hs
    have c := cont_abs_rpow hs
    have e : ∫ u in (-a)..a, |u| ^ s * exp (0 * u) = 2 * (a ^ (s + 1) / (s + 1)) := by
      simp only [zero_mul, exp_zero, mul_one]
      have e1 : ∫ u in (0 : ℝ)..a, |u| ^ s = a ^ (s + 1) / (s + 1) := by
        rw [intervalIntegral.integral_congr (g := fun u => u ^ s) fun x hx => by
          rw [uIcc_of_le ha.le] at hx; simp [abs_of_nonneg hx.1],
          integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (c.intervalIntegrable _ _)
        (c.intervalIntegrable _ _), e1, ← neg_zero, ← intervalIntegral.integral_comp_neg]
      simp only [abs_neg, e1]; ring
    simp only
    rw [e, show (1 + s) * (2 * (a ^ (s + 1) / (s + 1))) = 2 * a ^ (s + 1) by field_simp; ring,
      log_mul two_ne_zero (by positivity), log_rpow ha]
    ring
  · have := centered_neg (L := l) hb ha hl (by
      rw [reflect_int] at hm
      have e : ∀ u, -u * exp (l * -u) = -(u * exp (-l * u)) := fun u => by ring_nf
      simp only [e, intervalIntegral.integral_neg] at hm
      linarith)
    refine this.congr fun s _ => ?_
    simp only
    rw [reflect_int _ a b]
    simp only [abs_neg, mul_neg, neg_mul]

lemma mult_of_convex {F : ℝ → ℝ} (hF : ∀ s, 0 ≤ s → 0 < F s)
    (hc : ConvexOn ℝ (Ici 0) fun s => log (F s)) {r t p q : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    F (p * r + q * t) ≤ F r ^ p * F t ^ q := by
  have := hc.2 (mem_Ici.2 hr) (mem_Ici.2 ht) hp hq h
  simp only [smul_eq_mul] at this
  rw [← exp_log (hF _ (by positivity)), rpow_def_of_pos (hF r hr), rpow_def_of_pos (hF t ht),
    ← exp_add, exp_le_exp]
  linarith

theorem needle_ineq {α β l m r t p q : ℝ} (hαβ : α < β)
    (hm : ∫ y in α..β, (y - m) * exp (l * y) = 0) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    (1 + (p * r + q * t)) * (∫ y in α..β, |y - m| ^ (p * r + q * t) * exp (l * y)) ≤
      ((1 + r) * ∫ y in α..β, |y - m| ^ r * exp (l * y)) ^ p *
      ((1 + t) * ∫ y in α..β, |y - m| ^ t * exp (l * y)) ^ q := by
  have hma : α < m := by
    by_contra hc
    have : 0 < ∫ y in α..β, (y - m) * exp (l * y) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun y hy => mul_pos (by linarith [hy.1]) (exp_pos _)) hαβ
    linarith
  have hmb : m < β := by
    by_contra hc
    have : 0 < ∫ y in α..β, -((y - m) * exp (l * y)) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun y hy => by
          have := mul_pos (show 0 < m - y by linarith [hy.2]) (exp_pos (l * y))
          linarith) hαβ
    rw [intervalIntegral.integral_neg] at this
    linarith
  have sh : ∀ g : ℝ → ℝ, ∫ y in α..β, g (y - m) * exp (l * y) =
      exp (l * m) * ∫ u in (-(m - α))..(β - m), g u * exp (l * u) := by
    intro g
    have := intervalIntegral.integral_comp_sub_right (a := α) (b := β)
      (fun u => g u * exp (l * u)) m
    rw [neg_sub, ← this, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [mul_left_comm, ← exp_add]; ring_nf
  have ha : 0 < m - α := by linarith
  have hb : 0 < β - m := by linarith
  rw [sh fun u => u] at hm
  have hm' := (mul_eq_zero.1 hm).resolve_left (exp_pos _).ne'
  have main := mult_of_convex (fun s hs => J_pos (l := l) ha hb hs) (centered ha hb hm')
    hr ht hp hq h
  have E := (exp_pos (l * m)).le
  rw [sh fun u => |u| ^ (p * r + q * t), sh fun u => |u| ^ r, sh fun u => |u| ^ t,
    mul_left_comm, mul_left_comm (1 + r), mul_left_comm (1 + t),
    mul_rpow E (J_pos ha hb hr).le, mul_rpow E (J_pos ha hb ht).le]
  calc _ ≤ exp (l * m) * _ := mul_le_mul_of_nonneg_left main E
    _ = (exp (l * m) ^ p * exp (l * m) ^ q) * _ := by rw [rpow_split E hp hq h]
    _ = _ := by ring

end LogConcaveMoments
