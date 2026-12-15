/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringOriginalFinitePair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Polynomial Bound -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

/-- A polynomial envelope with no independence premise on its four
arguments. Only one-dimensional absolute moments are needed for the
two-bridge paired physical time-integrals. -/
theorem spring_bridge_polynomial_abs_le
    (u v x y nu nv : ℝ) (p q : ℕ) :
    ‖(u ^ 2-nu) * (v ^ 2-nv) * (x ^ p * y ^ q)‖ ≤
      ((1+‖nu‖) * (1+‖nv‖)) *
        (1+‖u‖^(4 + p + q)+‖v‖^(4 + p + q)+‖x‖^(4 + p + q)+‖y‖^(4 + p + q)) := by
  let m : ℝ := max (max (max (max 1 ‖u‖) ‖v‖) ‖x‖) ‖y‖
  have cm {z : ℝ} (hz : z ≤ max 1 ‖u‖) : z ≤ m :=
    (((hz.trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  have h1 : 1 ≤ m := cm (le_max_left _ _)
  have hu : ‖u‖ ≤ m := cm (le_max_right _ _)
  have hv : ‖v‖ ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hx : ‖x‖ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hy : ‖y‖ ≤ m := le_max_right _ _
  have hm : 0 ≤ m := zero_le_one.trans h1
  have hm2 : 1 ≤ m ^ 2 := one_le_pow₀ h1
  have sb {z n : ℝ} (hz : ‖z‖ ≤ m) : ‖z ^ 2-n‖ ≤ (1+‖n‖) * m ^ 2 := by
    have e := norm_sub_le (z ^ 2) n
    rw [norm_pow] at e
    calc
      _ ≤ m ^ 2+‖n‖ := e.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz _) le_rfl)
      _ ≤ m ^ 2+‖n‖*m ^ 2 := add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) hm2)
      _ = _ := by ring
  let N := 4 + p + q
  have hmax : m ^ N ≤ 1+‖u‖^N+‖v‖^N+‖x‖^N+‖y‖^N := by
    have max_bdd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        (max a b) ^ N ≤ a ^ N + b ^ N := by
      by_cases h : a ≤ b
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg ha _)
      · rw [max_eq_left (le_of_not_ge h)]
        exact le_add_of_nonneg_right (pow_nonneg hb _)
    unfold m
    have hY := max_bdd (max (max (max 1 ‖u‖) ‖v‖) ‖x‖) ‖y‖ (by positivity) (norm_nonneg _)
    have hX := max_bdd (max (max 1 ‖u‖) ‖v‖) ‖x‖ (by positivity) (norm_nonneg _)
    have hV := max_bdd (max 1 ‖u‖) ‖v‖ (by positivity) (norm_nonneg _)
    have hU := max_bdd 1 ‖u‖ zero_le_one (norm_nonneg _)
    rw [one_pow] at hU
    exact hY.trans (add_le_add (hX.trans (add_le_add
      (hV.trans (add_le_add hU le_rfl)) le_rfl)) le_rfl)
  simp only [norm_mul, norm_pow]
  calc
    _ ≤ (((1+‖nu‖) * m ^ 2) * ((1+‖nv‖) * m ^ 2)) * (m ^ p * m ^ q) := by
      apply mul_le_mul
      · exact mul_le_mul (sb hu) (sb hv) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_le_pow_left₀
          (norm_nonneg _) hy _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hm _)
      · positivity
      · positivity
    _ = ((1+‖nu‖) * (1+‖nv‖)) * m ^ N := by simp only [N, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- At each original physical time the exact unweighted observation has
the same stationary scalar Gaussian marginal. -/
theorem actual_bright_window_stationary_marginal
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (t : Horizon (H : ℝ)) :
    HasLaw (fun w => Call34.observe (path.stateSegment H w) t)
      (gaussianReal 0 (Real.toNNReal (16 * T/α))) P := by
  let d : Unit → Horizon (H : ℝ) := fun _ => t
  let Y (w : Ω) := Call34.observe (path.stateSegment H w) t
  obtain ⟨h, cv⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have hY : HasGaussianLaw Y P := h.eval ()
  have hz : (∫ w, Y w ∂P) = 0 :=
    actual_bright_finite_window_mean_zero G h16 hα hκ hT path hind hH d ()
  have hv : Var[Y;P] = 16 * T/α := by
    rw [← covariance_self hY.aemeasurable]
    have e := cv () ()
    change cov[Y, Y;P] = brightOUCovariance α T (t : ℝ) (t : ℝ) at e
    calc
      _ = brightOUCovariance α T (t : ℝ) (t : ℝ) := e
      _ = _ := by
        simp only [brightOUCovariance, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
        ring
  refine ⟨hY.aemeasurable, ?_⟩
  rw [hY.map_eq_gaussianReal, hv]
  exact congrArg (fun m => gaussianReal m (Real.toNNReal (16 * T/α))) hz

/-- The original path observation is jointly measurable on the genuine
product of the harmonic experiment and any finite native time index
measure. The dates need only be a measurable selection of the original
closed physical horizon. -/
theorem actual_bright_window_joint_aemeasurable
    {Ω ι S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {G : SimpleGraph ι} [DecidableRel G.Adj] {α κ T : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    {H : ℝ≥0} (hH : 0 < H) {ν : Measure S}
    (t : S → Horizon (H : ℝ)) (ht : Measurable t) :
    AEMeasurable (fun z : Ω × S => Call34.observe (path.stateSegment H z.1) (t z.2))
      (P.prod ν) := by
  let E (z : StatePath ι H × Horizon (H : ℝ)) := Call34.observe z.1 z.2
  have hC : Continuous E := by
    change Continuous (fun z : StatePath ι H × Horizon (H : ℝ) =>
      C173.Pathwise.unweightedReadout (z.1 z.2))
    exact C173.Pathwise.unweightedReadout.continuous.comp (continuous_fst.eval continuous_snd)
  exact hC.measurable.comp_aemeasurable
    ((path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)).prodMap ht.aemeasurable)

end C173.SpringBridge
