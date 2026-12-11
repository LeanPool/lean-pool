/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringPolynomialBound
public import LeanPool.C173.C173NativeSpringTwoTimeFubini
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FunProp

/-! # C173 Native Spring Actual Fubini Moments -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

variable {Ω ι S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Absolute moments on the joint sample/time space, from the exact
stationary one-time marginal at each true physical date. -/
theorem actual_bright_window_joint_norm_pow_integrable
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    {ν : Measure S} [IsFiniteMeasure ν]
    (t : S → Horizon (H : ℝ)) (ht : Measurable t) (N : ℕ) :
    Integrable (fun z : Ω × S => ‖Call34.observe (path.stateSegment H z.1) (t z.2)‖^N)
      (P.prod ν) := by
  let f (z : Ω × S) := ‖Call34.observe (path.stateSegment H z.1) (t z.2)‖^N
  let γ := gaussianReal 0 (Real.toNNReal (16 * T/α))
  let φ (x : ℝ) := ‖x‖^N
  have hMom : Integrable φ γ := (memLp_id_gaussianReal' (N : ℝ≥0∞) (by simp)).integrable_norm_pow'
  have hLaw (s : S) : HasLaw (fun w => Call34.observe (path.stateSegment H w) (t s)) γ P :=
    actual_bright_window_stationary_marginal G h16 hα hκ hT path hind hH (t s)
  have hm : AEStronglyMeasurable f (P.prod ν) :=
    ((actual_bright_window_joint_aemeasurable path hH t ht).norm.pow_const N).aestronglyMeasurable
  refine (integrable_prod_iff' hm).mpr ⟨Filter.Eventually.of_forall fun s =>
    (hLaw s).integrable_comp hMom, ?_⟩
  suffices E : (fun s ↦ ∫ w, ‖f (w, s)‖ ∂P) = fun _ => ∫ x, φ x ∂γ by
    rw [E]
    exact integrable_const _
  funext s
  calc
    _ = ∫ w, f (w, s) ∂P := by
      apply integral_congr_ae
      filter_upwards with w
      exact Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)
    _ = _ := (hLaw s).integral_comp hMom.aestronglyMeasurable

/-- Every native one- or two-slot monomial times the genuine centered
bridge-square witness is integrable on the harmonic sample/time
product. In particular no joint integrability premise is needed for
the surviving E6 polynomial. -/
theorem actual_bright_bridge_joint_monomial_integrable
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    {ν : Measure S} [IsFiniteMeasure ν]
    (t₁ t₂ : S → Horizon (H : ℝ)) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
    (m n : ℕ) :
    let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    Integrable (fun z : Ω × S => W z.1 * (Y (t₁ z.2) z.1 ^ m * Y (t₂ z.2) z.1 ^ n)) (P.prod ν) := by
  let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let d : Fin 6 → Horizon (H : ℝ) := ![a, b, c, p, q, r]
  let E (z : Ω × S) := Y (t₁ z.2) z.1
  let Z (z : Ω × S) := Y (t₂ z.2) z.1
  let N := 4 + m + n
  obtain ⟨g, _⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have gUV := actual_bright_bridge_augmented_gaussian α (fun j => (d j : ℝ))
    (fun j w => Y (d j) w) 0 1 2 3 4 5 g
  have gU : HasGaussianLaw U P := by
    refine (gUV.eval (Sum.inl (0 : Fin 2))).congr ?_
    filter_upwards with w
    rfl
  have gV : HasGaussianLaw V P := by
    refine (gUV.eval (Sum.inl (1 : Fin 2))).congr ?_
    filter_upwards with w
    rfl
  have uI : Integrable (fun z : Ω × S => ‖U z.1‖^N) (P.prod ν) :=
    ((gU.memLp (p := (N : ℝ≥0∞)) (by simp)).integrable_norm_pow').comp_fst ν
  have vI : Integrable (fun z : Ω × S => ‖V z.1‖^N) (P.prod ν) :=
    ((gV.memLp (p := (N : ℝ≥0∞)) (by simp)).integrable_norm_pow').comp_fst ν
  have eI : Integrable (fun z => ‖E z‖^N) (P.prod ν) :=
    actual_bright_window_joint_norm_pow_integrable G h16 hα hκ hT path hind hH t₁ ht₁ N
  have zI : Integrable (fun z => ‖Z z‖^N) (P.prod ν) :=
    actual_bright_window_joint_norm_pow_integrable G h16 hα hκ hT path hind hH t₂ ht₂ N
  have uM : AEMeasurable (fun z : Ω × S => U z.1) (P.prod ν) := gU.aemeasurable.comp_fst
  have vM : AEMeasurable (fun z : Ω × S => V z.1) (P.prod ν) := gV.aemeasurable.comp_fst
  have wM : AEMeasurable (fun z : Ω × S => W z.1) (P.prod ν) :=
    ((uM.pow_const (2 : ℕ)).sub aemeasurable_const).mul ((vM.pow_const (2 : ℕ)).sub
      aemeasurable_const)
  have eM : AEMeasurable E (P.prod ν) := actual_bright_window_joint_aemeasurable path hH t₁ ht₁
  have zM : AEMeasurable Z (P.prod ν) := actual_bright_window_joint_aemeasurable path hH t₂ ht₂
  have bd : Integrable (fun z : Ω × S =>
      ((1+‖Var[U;P]‖) * (1+‖Var[V;P]‖)) * (1+‖U z.1‖^N+‖V z.1‖^N+‖E z‖^N+‖Z z‖^N))
      (P.prod ν) :=
    (((((integrable_const (1 : ℝ)).add uI).add vI).add eI).add zI).const_mul _
  exact bd.mono' (wM.mul ((eM.pow_const m).mul (zM.pow_const n))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z =>
      spring_bridge_polynomial_abs_le (U z.1) (V z.1) (E z) (Z z) Var[U;P] Var[V;P] m n)

end C173.SpringBridge
