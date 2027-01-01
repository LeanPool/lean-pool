/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Nash.GradientLimit

/-! # L¹ control of the spatial gradient of a heat kernel row -/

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
    (J : HeatNash h R c 1)
include hc Dbl J
open ShortTimeKernel

/-- The gradient L¹ cost combining the row-energy and radial estimates. -/
def gradL1Cost (hc : 1 ≤ c) := gradRowCost hc + radialCost c

omit K m Dbl J in
theorem gradL1Cost_pos : 0 < gradL1Cost hc :=
  add_pos_of_pos_of_nonneg (gradRowCost_pos hc) (radialCost_nonneg _)

omit K m hc Dbl J in
theorem gradient_young {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (ha : 0 ≤ a) :
    √u ≤ v * (exp (2*a)*u) + exp (-a)/v := by
  have q := sq_nonneg (v*exp a*√u-1)
  rw [sub_sq,mul_pow,sq_sqrt hu,one_pow] at q
  rw [two_mul,exp_add,exp_neg,← one_div,div_div]
  have p := exp_pos a
  field_simp
  nlinarith [show 0 ≤ v*exp a*√u by positivity,one_le_exp ha,
    show 0 ≤ v^2 * exp a * u * (exp a-1) by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp ha))]

theorem nash_gradient_L1 (hr : 0 < r) (j : r ≤ R) (o : X) :
    Integrable (fun x => √(h.localGamma d (p (r^2) o) x)) μ ∧
    (∫ x, √(h.localGamma d (p (r^2) o) x) ∂μ) ≤ gradL1Cost hc / r := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  obtain ⟨i,u⟩ := K.gradient_weight h d m hc Dbl J hr j o
  obtain ⟨k,q⟩ := G.radial_integral hc Dbl hr j o
  let V := (μ (ball o r)).toReal
  have v : 0 < V := G.V_pos o hr
  let F' := fun x => exp (2*(growthRate c/r)*dist x o) * h.localGamma d (p (r^2) o) x
  let f := fun x => exp (-(growthRate c*(dist o x/r)))
  have k' : Integrable f μ := k
  have B := (i.const_mul (r*V)).add (k'.div_const (r*V))
  have g : 0 < growthRate c := by linarith [growthRate_one hc]
  have e (x) : √(h.localGamma d (p (r^2) o) x) ≤ r*V*F' x + f x/(r*V) := by
    unfold F' f
    rw [dist_comm o x,show 2*(growthRate c/r)*dist x o =
      2*(growthRate c*(dist x o/r)) by ring]
    exact gradient_young (h.localGamma_nonneg d _ _) (by positivity) (by positivity)
  have I : Integrable (fun x => √(h.localGamma d (p (r^2) o) x)) μ := by
    apply B.mono' (h.localGamma_measurable d _).sqrt.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact e x
  refine ⟨I,(integral_mono I B e).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul _) (k'.div_const _),integral_const_mul,integral_div]
  refine (add_le_add (mul_le_mul_of_nonneg_left u (mul_pos hr v).le)
    (div_le_div_of_nonneg_right q (mul_pos hr v).le)).trans_eq ?_
  change r*V*(gradRowCost hc/(r^2*V)) + radialCost c*V/(r*V) = _
  unfold gradL1Cost
  field_simp

end Kernel
end
end LiYau.FormData.IsDirichlet
