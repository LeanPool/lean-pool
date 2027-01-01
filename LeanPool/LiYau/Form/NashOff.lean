/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashRow
public import LeanPool.LiYau.Nash.Exponential

/-! # Exponential off-diagonal decay from weighted row estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

theorem nash_off {l : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (j : r ≤ R) (x y : X) :
    exp (l*(dist x y/r)) * p (r^2+r^2) x y ≤ nashCost hc hC hl *
      ((μ (ball x r)).toReal⁻¹ + (μ (ball y r)).toReal⁻¹) := by
  have a := pow_pos hr 2
  obtain ⟨i,u⟩ := K.nash_row h d m hc Dbl hC P hl hr j x
  obtain ⟨k,v⟩ := K.nash_row h d m hc Dbl hC P hl hr j y
  rw [K.ck _ a _ a,mul_add,← div_eq_mul_inv,← div_eq_mul_inv]
  have z : (fun b => p (r^2) x b * p (r^2) b y) =
      fun b => p (r^2) x b * p (r^2) y b := by
    ext b
    rw [K.symm _ a b y]
  rw [z,← integral_const_mul]
  refine le_trans ?_ (add_le_add u v)
  rw [← integral_add i k]
  apply integral_mono (((K.mem a x).integrable_mul (K.mem a y)).const_mul _) (i.add k)
  intro b
  simp only [Pi.mul_apply,Pi.add_apply]
  have e : exp (l*(dist x y/r)) ≤ exp (l/r*dist b x) * exp (l/r*dist b y) := by
    rw [← exp_add,exp_le_exp,← mul_add,show l*(dist x y/r) = l/r*dist x y by ring,dist_comm b x]
    exact mul_le_mul_of_nonneg_left (dist_triangle x b y) (by positivity)
  refine (mul_le_mul_of_nonneg_right e (mul_nonneg (K.pos _ a x b).le
    (K.pos _ a y b).le)).trans ?_
  rw [mul_assoc 2,mul_assoc 2,two_mul,two_mul,exp_add,exp_add]
  nlinarith only [sq_nonneg (exp (l/r*dist b x)*p (r^2) x b -
    exp (l/r*dist b y)*p (r^2) y b), mul_nonneg
      (mul_nonneg (exp_pos (l/r*dist b x)).le (exp_pos (l/r*dist b y)).le)
      (mul_nonneg (K.pos _ a x b).le (K.pos _ a y b).le)]

end Kernel
end
end LiYau.FormData.IsDirichlet
