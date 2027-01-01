/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashLimit

/-! # The weighted row estimate and the on-diagonal heat bound -/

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

variable {l : ℝ} (hl : 1 ≤ l)
include hl

/-- The Nash estimate constant from the parameters selected for the volume bound. -/
def nashCost (hc : 1 ≤ c) (hC : 0 ≤ C) (hl : 1 ≤ l) :=
  nashBase c l (nash_parameters hc hC hl).choose_spec.choose
    (nash_parameters hc hC hl).choose

omit K m Dbl P in
theorem nashCost_pos : 0 < nashCost hc hC hl :=
  nashBase_pos hc (nash_parameters hc hC hl).choose_spec.choose_spec.2.1 _ _

variable (J : HeatNash h R c C)
include J in
omit P in
theorem nash_row_from_heat (hr : 0 < r) (j : r ≤ R) (o : X) :
    Integrable (fun x => exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2) μ ∧
    (∫ x, exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2 ∂μ) ≤
      nashCost hc hC hl / (μ (ball o r)).toReal := by
  obtain ⟨_,i,u,q⟩ := (nash_parameters hc hC hl).choose_spec.choose_spec
  have H := K.nash_weighted_from_heat h d m hc Dbl hC J i u hl q hr j o
  have y : Continuous (p (r^2) o) := (K.spatial _ (pow_pos hr 2)).comp
    (continuous_const.prodMk continuous_id)
  have f : Integrable (fun x => exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2) μ := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop),?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (exp_pos _).le (sq_nonneg _))]
    exact H.trans_lt ENNReal.ofReal_lt_top
  refine ⟨f,?_⟩
  have Z := nashCost_pos hc hC hl
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ nashCost hc hC hl /
      (μ (ball o r)).toReal),
    ofReal_integral_eq_lintegral_ofReal f (Eventually.of_forall fun _ =>
      mul_nonneg (exp_pos _).le (sq_nonneg _))]
  exact H

theorem nash_row (hr : 0 < r) (j : r ≤ R) (o : X) :
    Integrable (fun x => exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2) μ ∧
    (∫ x, exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2 ∂μ) ≤
      nashCost hc hC hl / (μ (ball o r)).toReal :=
  K.nash_row_from_heat h d m hc Dbl hC hl (heat_nash_of_pi h d m hc Dbl hC P) hr j o

theorem nash_diagonal (hr : 0 < r) (j : r ≤ R) (o : X) :
    p (r^2+r^2) o o ≤ nashCost hc hC hl / (μ (ball o r)).toReal := by
  have a := pow_pos hr 2
  obtain ⟨i,u⟩ := K.nash_row h d m hc Dbl hC P hl hr j o
  rw [K.ck _ a _ a]
  have z : (fun y => p (r^2) o y * p (r^2) y o) = fun y => p (r^2) o y ^ 2 := by
    ext y
    rw [K.symm _ a y o,sq (p _ _ _)]
  rw [z]
  exact (integral_mono (K.square a o) i (fun y =>
    le_mul_of_one_le_left (sq_nonneg _) (one_le_exp (by positivity)))).trans u

end Kernel
end
end LiYau.FormData.IsDirichlet
