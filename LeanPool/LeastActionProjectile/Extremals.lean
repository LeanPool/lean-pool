/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LeastActionProjectile.Curve
public import LeanPool.LeastActionProjectile.Gluing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The broken line, the parabolas, and curves made of two parabolas

Each is given as a `Curve`, with its action.
-/

@[expose] public section

open Real Set

namespace LeastActionProjectile

/-! ### The broken line -/

theorem vertical_integral {c m a b : ℝ} :
    ∫ t in a..b, √(c + m * t) * m =
      2 / 3 * (c + m * b) ^ (3 / 2 : ℝ) - 2 / 3 * (c + m * a) ^ (3 / 2 : ℝ) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ 2 / 3 * (c + m * t) ^ (3 / 2 : ℝ)) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have := ((((hasDerivAt_id t).const_mul m).const_add c).rpow_const (p := 3 / 2)
    (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)
  refine this.congr_deriv ?_
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  simp only [id]
  ring

/-- The horizontal distance along the broken line. -/
noncomputable def brokenLineY (g : ℝ) : ℝ → ℝ :=
  glue (1 / 3) (fun _ ↦ 0) (glue (2 / 3) (fun t ↦ -(2 * g) + 6 * g * t) (fun _ ↦ 2 * g))

/-- The depth along the broken line. -/
noncomputable def brokenLineX (f h : ℝ) : ℝ → ℝ :=
  glue (1 / 3) (fun t ↦ f + -(3 * f) * t)
    (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ -(2 * h) + 3 * h * t))

/-- The derivative of `brokenLineY` on the right. -/
noncomputable def brokenLineYDeriv (g : ℝ) : ℝ → ℝ :=
  glue (1 / 3) (fun _ ↦ 0) (glue (2 / 3) (fun _ ↦ 6 * g) (fun _ ↦ 0))

/-- The derivative of `brokenLineX` on the right. -/
noncomputable def brokenLineXDeriv (f h : ℝ) : ℝ → ℝ :=
  glue (1 / 3) (fun _ ↦ -(3 * f)) (glue (2 / 3) (fun _ ↦ 0) (fun _ ↦ 3 * h))

/-- The weight of the broken line, on each of its three segments. -/
noncomputable def brokenLineWeight (f h : ℝ) : ℝ → ℝ :=
  glue (1 / 3) (fun t ↦ -(√(f + -(3 * f) * t) * -(3 * f)))
    (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ √(-(2 * h) + 3 * h * t) * (3 * h)))

/-- `brokenLineWeight` is the weight `√x ds/dt` of the broken line. -/
theorem brokenLine_weight {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) :
    (fun t ↦ √(brokenLineX f h t) * √(brokenLineYDeriv g t ^ 2 + brokenLineXDeriv f h t ^ 2)) =
      brokenLineWeight f h := by
  have e1 : √(0 ^ 2 + (-(3 * f)) ^ 2) = 3 * f := by
    rw [show (0 : ℝ) ^ 2 + (-(3 * f)) ^ 2 = (3 * f) ^ 2 by ring, sqrt_sq (by positivity)]
  have e2 : √(0 ^ 2 + (3 * h) ^ 2) = 3 * h := by
    rw [show (0 : ℝ) ^ 2 + (3 * h) ^ 2 = (3 * h) ^ 2 by ring, sqrt_sq (by positivity)]
  ext t
  unfold brokenLineX brokenLineYDeriv brokenLineXDeriv brokenLineWeight glue
  split_ifs
  · rw [e1]; ring
  · rw [sqrt_zero, zero_mul]
  · rw [e2]

theorem brokenLine_integral {f h : ℝ} :
    IntervalIntegrable (brokenLineWeight f h) MeasureTheory.volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, brokenLineWeight f h t = brokenAction f h := by
  obtain ⟨i2, e2⟩ := glue_integral (a := 1 / 3) (T := 2 / 3) (b := 1) (u := fun _ ↦ 0)
    (v := fun t ↦ √(-(2 * h) + 3 * h * t) * (3 * h)) (by norm_num) (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  obtain ⟨i1, e1⟩ := glue_integral (a := 0) (T := 1 / 3) (b := 1)
    (u := fun t ↦ -(√(f + -(3 * f) * t) * -(3 * f))) (by norm_num) (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) i2
  refine ⟨i1, ?_⟩
  rw [brokenLineWeight, e1, e2, intervalIntegral.integral_neg, vertical_integral, vertical_integral,
    intervalIntegral.integral_zero, brokenAction, show f + -(3 * f) * (1 / 3) = 0 by ring,
    show f + -(3 * f) * 0 = f by ring, show -(2 * h) + 3 * h * 1 = h by ring,
    show -(2 * h) + 3 * h * (2 / 3) = 0 by ring, zero_rpow (by norm_num)]
  ring

/-- **The broken line**: straight up, along the horizontal, straight down. -/
noncomputable def brokenLine {f h : ℝ} (g : ℝ) (hf : 0 < f) (hh : 0 < h) : Curve f h g where
  y := brokenLineY g
  x := brokenLineX f h
  y' := brokenLineYDeriv g
  x' := brokenLineXDeriv f h
  cont_y := (glue_continuous (by fun_prop)
    (glue_continuous (by fun_prop) (by fun_prop) (by ring))
    (by rw [glue_left (by norm_num)]; ring)).continuousOn
  cont_x := (glue_continuous (by fun_prop)
    (glue_continuous (by fun_prop) (by fun_prop) (by ring))
    (by rw [glue_left (by norm_num)]; ring)).continuousOn
  deriv_y t _ := by
    refine glue_deriv (hasDerivWithinAt_const _ _ _)
      (glue_deriv ?_ (hasDerivWithinAt_const _ _ _))
    simpa using (((hasDerivAt_id t).const_mul (6 * g)).const_add (-(2 * g))).hasDerivWithinAt
  deriv_x t _ := by
    refine glue_deriv ?_ (glue_deriv (hasDerivWithinAt_const _ _ _) ?_)
    · simpa using (((hasDerivAt_id t).const_mul (-(3 * f))).const_add f).hasDerivWithinAt
    · simpa using (((hasDerivAt_id t).const_mul (3 * h)).const_add (-(2 * h))).hasDerivWithinAt
  integrable := by
    rw [brokenLine_weight hf hh]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 brokenLine_integral.1
  depth t ht := by
    unfold brokenLineX glue
    split_ifs with h1 h2
    · nlinarith
    · exact le_rfl
    · nlinarith [not_lt.1 h2]
  start_y := glue_left (by norm_num)
  start_x := by rw [brokenLineX, glue_left (by norm_num)]; ring
  end_y := by rw [brokenLineY, glue_right (by norm_num), glue_right (by norm_num)]
  end_x := by rw [brokenLineX, glue_right (by norm_num), glue_right (by norm_num)]; ring

/-- The action of the broken line. -/
theorem brokenLine_action {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) :
    (brokenLine g hf hh).action = brokenAction f h := by
  rw [← (brokenLine_integral (f := f) (h := h)).2, ← brokenLine_weight (g := g) hf hh]
  rfl

/-! ### The parabolas -/

/-- The depth of the parabola from `F` to `H`, at the horizontal distance `2gt` from `F`; the
number `r` is `√(fh - gg)` for the lower parabola and `-√(fh - gg)` for the upper one. -/
def arc (f h r t : ℝ) : ℝ := f - 2 * (f - r) * t + (f + h - 2 * r) * t ^ 2

/-- The derivative of `arc`. -/
def arcDeriv (f h r t : ℝ) : ℝ := -(2 * (f - r)) + 2 * (f + h - 2 * r) * t

/-- The action of a parabola (`parabola_action`). -/
noncomputable def arcAction (f h r : ℝ) : ℝ := 2 / 3 * (f + h + r) * √(f + h - 2 * r)

theorem arc_mul {f h g r : ℝ} (hr : r ^ 2 = f * h - g ^ 2) (t : ℝ) :
    4 * (f + h - 2 * r) * arc f h r t = (2 * g) ^ 2 + arcDeriv f h r t ^ 2 := by
  unfold arc arcDeriv
  linear_combination -4 * hr

theorem arc_pos {f h g r : ℝ} (hg : 0 < g) (hr : r ^ 2 = f * h - g ^ 2)
    (hs : 0 < f + h - 2 * r) (t : ℝ) : 0 < arc f h r t := by
  have h1 := arc_mul hr t
  have h2 : 0 < (2 * g) ^ 2 + arcDeriv f h r t ^ 2 := by positivity
  rw [← h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- With `4aa(1 + x'x') = 4ax`, the weight `√x ds` of a parabola is a polynomial. -/
theorem arc_weight {f h g r l : ℝ} (hg : 0 < g) (hl : 0 < l) (hr : r ^ 2 = f * h - (g * l) ^ 2)
    (hs : 0 < f + h - 2 * r) (t : ℝ) :
    √(arc f h r t) * √((2 * g) ^ 2 + (arcDeriv f h r t / l) ^ 2) =
      2 * √(f + h - 2 * r) * arc f h r t / l := by
  have h0 := arc_pos (mul_pos hg hl) hr hs t
  have h1 := arc_mul hr t
  rw [show (2 * g) ^ 2 + (arcDeriv f h r t / l) ^ 2 =
    (2 * √(f + h - 2 * r) * √(arc f h r t) / l) ^ 2 by
      rw [div_pow, div_pow, mul_pow _ √(arc f h r t), mul_pow 2 √(f + h - 2 * r), sq_sqrt hs.le,
        sq_sqrt h0.le]
      field_simp
      linear_combination -h1, sqrt_sq (by positivity)]
  have := mul_self_sqrt h0.le
  field_simp
  linear_combination this

theorem hasDerivAt_arc (f h r a l t : ℝ) :
    HasDerivAt (fun t ↦ arc f h r ((t - a) / l)) (arcDeriv f h r ((t - a) / l) / l) t := by
  have h1 : HasDerivAt (fun t ↦ (t - a) / l) (1 / l) t :=
    ((hasDerivAt_id t).sub_const a).div_const l
  have h2 := ((h1.const_mul (2 * (f - r))).const_sub f).add
    ((h1.pow 2).const_mul (f + h - 2 * r))
  refine h2.congr_deriv ?_
  unfold arcDeriv
  push_cast
  ring

theorem arc_continuous (f h r a l : ℝ) : Continuous fun t ↦ arc f h r ((t - a) / l) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_arc f h r a l t).continuousAt

theorem arc_weight_continuous (f h r a l : ℝ) :
    Continuous fun t ↦ 2 * √(f + h - 2 * r) * arc f h r ((t - a) / l) / l :=
  (continuous_const.mul (arc_continuous f h r a l)).div_const _

/-- The action of a parabola described between the times `a` and `b`. -/
theorem arc_integral {f h r a b : ℝ} (hab : a < b) :
    ∫ t in a..b, 2 * √(f + h - 2 * r) * arc f h r ((t - a) / (b - a)) / (b - a) =
      arcAction f h r := by
  have hl : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ 2 * √(f + h - 2 * r) * (f * ((t - a) / (b - a)) -
      (f - r) * ((t - a) / (b - a)) ^ 2 + (f + h - 2 * r) / 3 * ((t - a) / (b - a)) ^ 3))
    (fun t _ ↦ ?_) ((arc_weight_continuous f h r a (b - a)).intervalIntegrable _ _)]
  · rw [div_self hl, sub_self, zero_div, arcAction]
    ring
  · have h1 : HasDerivAt (fun t ↦ (t - a) / (b - a)) (1 / (b - a)) t :=
      ((hasDerivAt_id t).sub_const a).div_const _
    have h2 := (((h1.const_mul f).sub ((h1.pow 2).const_mul (f - r))).add
      ((h1.pow 3).const_mul ((f + h - 2 * r) / 3))).const_mul (2 * √(f + h - 2 * r))
    refine h2.congr_deriv ?_
    unfold arc
    push_cast
    ring

/-- **A parabola from `F` to `H`**, for `r = ±√(fh - gg)`: the possible
trajectories of the projectile. -/
noncomputable def parabola {f h g r : ℝ} (hg : 0 < g) (hr : r ^ 2 = f * h - g ^ 2)
    (hs : 0 < f + h - 2 * r) : Curve f h g where
  y t := 2 * g * t
  x t := arc f h r ((t - 0) / (1 - 0))
  y' _ := 2 * g
  x' t := arcDeriv f h r ((t - 0) / (1 - 0)) / (1 - 0)
  cont_y := by fun_prop
  cont_x := (arc_continuous f h r 0 (1 - 0)).continuousOn
  deriv_y t _ := by simpa using ((hasDerivAt_id t).const_mul (2 * g)).hasDerivWithinAt
  deriv_x t _ := (hasDerivAt_arc f h r 0 (1 - 0) t).hasDerivWithinAt
  integrable := by
    simp_rw [arc_weight (l := 1 - 0) hg (by norm_num) (by rw [hr]; ring) hs]
    exact (arc_weight_continuous f h r 0 (1 - 0)).continuousOn.integrableOn_Icc
  depth t _ := (arc_pos hg hr hs _).le
  start_y := by ring
  start_x := by unfold arc; ring
  end_y := by ring
  end_x := by unfold arc; ring

/-- The action of the parabola. -/
theorem parabola_action {f h g r : ℝ} (hg : 0 < g) (hr : r ^ 2 = f * h - g ^ 2)
    (hs : 0 < f + h - 2 * r) : (parabola hg hr hs).action = arcAction f h r := by
  rw [← arc_integral (f := f) (h := h) (r := r) (zero_lt_one' ℝ)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact arc_weight (l := 1 - 0) hg (by norm_num) (by rw [hr]; ring) hs _

/-- Two parabolas, from `F` to a point at the depth `k` and from there to `H`. -/
structure TwoArcs (f h g T k r₁ r₂ : ℝ) : Prop where
  hg : 0 < g
  hT0 : 0 < T
  hT1 : T < 1
  h₁ : r₁ ^ 2 = f * k - (g * T) ^ 2
  h₂ : r₂ ^ 2 = k * h - (g * (1 - T)) ^ 2
  s₁ : 0 < f + k - 2 * r₁
  s₂ : 0 < k + h - 2 * r₂

/-- The depth along the two parabolas, the first before the time `T` and the second after. -/
noncomputable def joinedArcs (f h T k r₁ r₂ : ℝ) : ℝ → ℝ :=
  glue T (fun t ↦ arc f k r₁ ((t - 0) / (T - 0))) (fun t ↦ arc k h r₂ ((t - T) / (1 - T)))

/-- The derivative of `joinedArcs` on the right. -/
noncomputable def joinedArcsDeriv (f h T k r₁ r₂ : ℝ) : ℝ → ℝ :=
  glue T (fun t ↦ arcDeriv f k r₁ ((t - 0) / (T - 0)) / (T - 0))
    (fun t ↦ arcDeriv k h r₂ ((t - T) / (1 - T)) / (1 - T))

/-- The weight of the two parabolas, on each of them. -/
noncomputable def joinedArcsWeight (f h T k r₁ r₂ : ℝ) : ℝ → ℝ :=
  glue T (fun t ↦ 2 * √(f + k - 2 * r₁) * arc f k r₁ ((t - 0) / (T - 0)) / (T - 0))
    (fun t ↦ 2 * √(k + h - 2 * r₂) * arc k h r₂ ((t - T) / (1 - T)) / (1 - T))

/-- `joinedArcsWeight` is the weight `√x ds/dt` of the two parabolas. -/
theorem TwoArcs.weight {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    (fun t ↦ √(joinedArcs f h T k r₁ r₂ t) *
      √((2 * g) ^ 2 + joinedArcsDeriv f h T k r₁ r₂ t ^ 2)) =
      joinedArcsWeight f h T k r₁ r₂ := by
  ext t
  unfold joinedArcs joinedArcsDeriv joinedArcsWeight glue
  split_ifs
  · exact arc_weight H.hg (by linarith [H.hT0]) (by rw [H.h₁, sub_zero]) H.s₁ _
  · exact arc_weight H.hg (by linarith [H.hT1]) H.h₂ H.s₂ _

theorem TwoArcs.integral {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    IntervalIntegrable (joinedArcsWeight f h T k r₁ r₂) MeasureTheory.volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, joinedArcsWeight f h T k r₁ r₂ t =
        arcAction f k r₁ + arcAction k h r₂ := by
  have := glue_integral H.hT0.le H.hT1.le
    ((arc_weight_continuous f k r₁ 0 (T - 0)).intervalIntegrable 0 T)
    ((arc_weight_continuous k h r₂ T (1 - T)).intervalIntegrable T 1)
  rwa [arc_integral H.hT0, arc_integral H.hT1] at this

/-- The curve made of the two parabolas. -/
noncomputable def TwoArcs.path {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    Curve f h g where
  y t := 2 * g * t
  x := joinedArcs f h T k r₁ r₂
  y' _ := 2 * g
  x' := joinedArcsDeriv f h T k r₁ r₂
  cont_y := by fun_prop
  cont_x := (glue_continuous (arc_continuous _ _ _ _ _) (arc_continuous _ _ _ _ _) (by
    have := H.hT0.ne'
    rw [sub_zero, div_self this, sub_self, zero_div]
    unfold arc
    ring)).continuousOn
  deriv_y t _ := by simpa using ((hasDerivAt_id t).const_mul (2 * g)).hasDerivWithinAt
  deriv_x t _ := glue_deriv (hasDerivAt_arc _ _ _ _ _ t).hasDerivWithinAt
    (hasDerivAt_arc _ _ _ _ _ t).hasDerivWithinAt
  integrable := by
    rw [H.weight]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 H.integral.1
  depth t _ := by
    unfold joinedArcs glue
    split_ifs
    · exact (arc_pos (mul_pos H.hg H.hT0) H.h₁ H.s₁ _).le
    · exact (arc_pos (mul_pos H.hg (sub_pos.2 H.hT1)) H.h₂ H.s₂ _).le
  start_y := by ring
  start_x := by rw [joinedArcs, glue_left H.hT0]; unfold arc; ring
  end_y := by ring
  end_x := by
    rw [joinedArcs, glue_right H.hT1.le, div_self (sub_pos.2 H.hT1).ne']
    unfold arc
    ring

theorem TwoArcs.action {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    H.path.action = arcAction f k r₁ + arcAction k h r₂ := by
  rw [← H.integral.2, ← H.weight]
  rfl

/-- `f + h > 2r` when `rr = fh - gg` and `g ≠ 0`. -/
theorem add_sub_two_mul_pos {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g)
    (hr : r ^ 2 = f * h - g ^ 2) : 0 < f + h - 2 * r := by
  have : 2 * r < f + h := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by nlinarith [sq_nonneg (f - h), pow_pos hg 2])
  linarith

/-- The action of the parabola with `r = √(fh - gg)` is the lower one. -/
theorem arcAction_eq_lowerAction {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hr0 : 0 ≤ r)
    (hr : r ^ 2 = f * h - g ^ 2) : arcAction f h r = lowerAction f (2 * g) h := by
  rw [lowerAction_eq hf hh (by nlinarith [sq_nonneg r]), ← hr, sqrt_sq hr0, arcAction]

/-- The action of the parabola with `r = -√(fh - gg)` is the upper one. -/
theorem arcAction_eq_upperAction {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hr0 : r ≤ 0)
    (hr : r ^ 2 = f * h - g ^ 2) : arcAction f h r = upperAction f (2 * g) h := by
  rw [upperAction_eq hf hh (by nlinarith [sq_nonneg r]), ← hr, sqrt_sq_eq_abs,
    abs_of_nonpos hr0, arcAction]
  ring_nf

end LeastActionProjectile
