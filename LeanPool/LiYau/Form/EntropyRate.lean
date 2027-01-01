/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicA

/-! # The squared asymptotic volume entropy is bounded by the Li–Yau defect -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ]
  [μ.IsOpenPosMeasure] {A Λ δ T : ℝ}

/-- The upper exponential growth rate of the measure of metric balls. -/
def entropyRate (μ : Measure X) (x : X) : ℝ :=
  limsup (fun R : ℝ => log (μ.real (ball x R))/R) atTop

/-- Polynomial upper volume growth for balls of radius at least one. -/
def PolynomialGrowth (μ : Measure X) (x : X) : Prop :=
  ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ R ≥ 1, μ.real (ball x R) ≤ C * R ^ d

namespace Kernel
variable (h : D.IsDirichlet) (d : h.EnergyDominant) (m : h.Intrinsic d)
  [CompleteSpace X] (K : h.Kernel p)
include K m

theorem entropy_sq (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) :
    0 ≤ entropyRate μ x ∧ (entropyRate μ x)^2 ≤ Λ := by
  let : ProperSpace X := h.intrinsic_proper d m
  let f := fun r : ℝ => log (μ.real (ball x r)) / r
  let g := fun r : ℝ => log (μ.real (ball x 1)) / r
  have t : Tendsto g atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have b : g ≤ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have i : 0 < μ.real (ball x 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ x one_pos).ne' measure_ball_lt_top.ne
    exact div_le_div_of_nonneg_right (log_le_log i
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hr))))
      (zero_le_one.trans hr)
  have e (ε : ℝ) (q : 0 < ε) : ∀ᶠ r in atTop, f r ≤ √Λ + ε := by
    filter_upwards [K.volume_entropy h d m hA hΛ hδ L x q,eventually_gt_atTop (0:ℝ)]
      with r hr j
    exact (div_le_iff₀ j).mpr hr
  have z : 0 ≤ entropyRate μ x :=
    le_limsup_of_le (isBoundedUnder_of_eventually_le (e 1 one_pos))
      (fun _ j => le_of_tendsto t (b.trans j))
  have a : entropyRate μ x ≤ √Λ := by
    have l : ∀ᶠ r in atTop, -1 ≤ f r :=
      by
        filter_upwards [t.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),b] with r i j
        exact i.le.trans j
    exact le_of_forall_pos_le_add fun ε q =>
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop l) (e ε q)
  exact ⟨z,(sq_le_sq₀ z (sqrt_nonneg _)).mpr a |>.trans_eq (sq_sqrt hΛ)⟩

theorem polynomial (hA : 0 < A) (hδ : 0 < δ) (L : h.HasLY d p A 0 δ) (x : X) :
    PolynomialGrowth μ x := by
  let C := vg A δ (thetaA A) 1 0 * μ.real (ball x 1)
  refine ⟨max 1 C,2*A/δ,zero_lt_one.trans_le (le_max_left _ _),by positivity,fun R i => ?_⟩
  have b := K.volume_growth h d m hA le_rfl hδ L x one_pos i
  simp only [div_one,sqrt_zero,zero_mul,exp_zero,mul_one] at b
  rw [mul_right_comm] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_max_right _ C)
    (Real.rpow_nonneg (zero_le_one.trans i) _))

end Kernel
end
end LiYau.FormData.IsDirichlet
