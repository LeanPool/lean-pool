/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashOff
public import LeanPool.LiYau.Form.GaussianTime

/-! # Time derivatives from two weighted square bounds -/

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

omit K m Dbl hC P in
theorem four_growth : 1 ≤ 4*growthRate c := by linarith [growthRate_one hc]

/-- The time-derivative cost derived from the Nash estimate. -/
def nashTime (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  (2+32*c)*nashCost hc hC (four_growth hc)

omit K m Dbl P in
theorem nashTime_pos : 0 < nashTime hc hC := by
  have := nashCost_pos hc hC (four_growth hc)
  unfold nashTime
  positivity

theorem nash_quarter {l : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (j : r ≤ R) (x : X) :
    p ((r^2+r^2)/4) x x ≤ nashCost hc hC hl * c * (μ (ball x r)).toReal⁻¹ := by
  let G := K.intrinsicShort h d m
  have e := (half_le_self hr.le).trans j
  have q := G.volume_double hc Dbl (half_pos hr) e x
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at q
  rw [show (r^2+r^2)/4 = (r/2)^2+(r/2)^2 by ring]
  refine (K.nash_diagonal h d m hc Dbl hC P hl (half_pos hr) e x).trans ?_
  erw [← div_eq_mul_inv,div_le_div_iff₀ (G.V_pos x (half_pos hr)) (G.V_pos x hr),mul_assoc]
  exact mul_le_mul_of_nonneg_left q (nashCost_pos hc hC hl).le

theorem nash_time (hr : 0 < r) (j : r ≤ R) (x y : X) :
    |iteratedDeriv 1 (fun s => p s x y) (r^2+r^2)| ≤ nashTime hc hC / (r^2+r^2) *
      ((μ (ball x r)).toReal⁻¹ + (μ (ball y r)).toReal⁻¹) *
        exp (-(2*(growthRate c*(dist x y/r)))) := by
  let t := r^2+r^2
  let w := 2*(growthRate c*(dist x y/r))
  let V := (μ (ball x r)).toReal⁻¹ + (μ (ball y r)).toReal⁻¹
  let H := nashCost hc hC (four_growth hc)
  have ht : 0 < t := by unfold t; positivity
  have g : 0 < growthRate c := by linarith [growthRate_one hc]
  have hw : 0 ≤ w := by unfold w; positivity
  have q := K.nash_off h d m hc Dbl hC P (four_growth hc) hr j x y
  rw [show 4*growthRate c*(dist x y/r) = w+w by unfold w; ring,exp_add] at q
  have a : p t x y ≤ H*V*(exp (-w)*exp (-w)) := by
    rw [exp_neg,← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact q
  have b : p (t/4) x x + p (t/4) y y ≤ H*c*V := by
    unfold V
    rw [mul_add]
    exact add_le_add (K.nash_quarter h d m hc Dbl hC P (four_growth hc) hr j x)
      (K.nash_quarter h d m hc Dbl hC P (four_growth hc) hr j y)
  refine (K.time_from_diagonal h ht x y hw).trans ((add_le_add
    (div_le_div_of_nonneg_right a (show 0 ≤ t/2 * exp (-w) by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
      (show 0 ≤ 64/t^2 by positivity)) (show 0 ≤ t/2 * exp (-w) by positivity))).trans_eq ?_)
  change _ = (2+32*c)*H/t*V*exp (-w)
  have := exp_pos (-w)
  field_simp
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
