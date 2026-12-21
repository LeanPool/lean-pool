/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Mixture aux -/

@[expose] public section

/-!
# Differentiation of bounded exponential integrands

Routine dominated-differentiation ingredients for C0 in Z,
`lem:mollified-ibp`, and pinned ZH-E6 §8.
-/

open MeasureTheory Filter
open scoped Topology

namespace GaussianAnalysis.ExponentialMixture

/-- A bounded measurable factor preserves integrability of a scalar exponential;
C0 in Z, `lem:mollified-ibp`. -/
theorem integrable_bounded_mul_exp {T : Type*} [MeasurableSpace T]
    {ν : Measure T} {k f : T → ℝ} (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ t, |f t| ≤ C) (c : ℝ)
    (he : Integrable (fun t => Real.exp (c * k t)) ν) :
    Integrable (fun t => f t * Real.exp (c * k t)) ν := by
  obtain ⟨C, hC⟩ := hfb
  exact he.bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (hC t))

/-- Differentiate a bounded-kernel exponential integral by a locally uniform
integrable bound; C0 in Z, `lem:mollified-ibp`. -/
theorem bounded_exp_integral_hasDerivAt {T : Type*} [MeasurableSpace T]
    {ν : Measure T} {k f : T → ℝ} (hk : Measurable k) (hf : Measurable f)
    (hkb : ∃ C : ℝ, ∀ t, |k t| ≤ C)
    (hfb : ∃ C : ℝ, ∀ t, |f t| ≤ C)
    (he : ∀ c : ℝ, Integrable (fun t => Real.exp (c * k t)) ν) (b : ℝ) :
    Integrable (fun t => f t * k t * Real.exp (b * k t)) ν ∧
    HasDerivAt (fun c => ∫ t, f t * Real.exp (c * k t) ∂ν)
      (∫ t, f t * k t * Real.exp (b * k t) ∂ν) b := by
  obtain ⟨C, hC⟩ := hkb
  obtain ⟨A, hA⟩ := hfb
  -- The bounded insertion supplies the integrable derivative majorant.
  have hmajor : Integrable
      (fun t => (|A| * |C| * Real.exp |C|) * Real.exp (b * k t)) ν :=
    (he b).const_mul _
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (s := Metric.ball b 1)
    (F := fun c t => f t * Real.exp (c * k t))
    (F' := fun c t => f t * k t * Real.exp (c * k t))
    (bound := fun t => (|A| * |C| * Real.exp |C|) * Real.exp (b * k t))
    (Metric.ball_mem_nhds b zero_lt_one)
  · exact Eventually.of_forall fun c =>
      (hf.mul ((measurable_const.mul hk).exp)).aestronglyMeasurable
  · exact integrable_bounded_mul_exp hf ⟨A, hA⟩ b (he b)
  · exact ((hf.mul hk).mul ((measurable_const.mul hk).exp)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t c hc
    have hcb : |c - b| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hc
    have hkt : |k t| ≤ |C| := (hC t).trans (le_abs_self C)
    have hft : |f t| ≤ |A| := (hA t).trans (le_abs_self A)
    have hdiff : (c - b) * k t ≤ |C| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        ((mul_le_mul_of_nonneg_right hcb.le (abs_nonneg _)).trans
          (by simpa only [one_mul] using hkt)))
    have hexp : Real.exp (c * k t) ≤ Real.exp |C| * Real.exp (b * k t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hdiff]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |f t| * |k t| * Real.exp (c * k t) ≤
          (|A| * |C|) * (Real.exp |C| * Real.exp (b * k t)) :=
        mul_le_mul (mul_le_mul hft hkt (abs_nonneg _) (abs_nonneg _)) hexp
          (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  · exact hmajor
  · exact Eventually.of_forall fun t c _ => by
      simpa only [id_eq, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id c).mul_const (k t)).exp.const_mul (f t))

end GaussianAnalysis.ExponentialMixture

namespace GaussianAnalysis.OneJumpLocalization

/-- The squared norm of the two orthogonal noise components is their sum;
pinned ZH-E6 §7.3, (12), (18). -/
theorem two_component_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ‖PiLp.single (β := fun _ : Fin 2 => E) 2 (0 : Fin 2) a + PiLp.single 2 (1 : Fin 2) b‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.single_eq_same,
    PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
    PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero]

/-- Pairing the two orthogonal noise components is componentwise;
pinned ZH-E6 §7.7, (24). -/
theorem two_component_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b c d : E) :
    inner ℝ (PiLp.single (β := fun _ : Fin 2 => E) 2 (0 : Fin 2) a + PiLp.single 2 (1 : Fin 2) b)
      (PiLp.single (β := fun _ : Fin 2 => E) 2 (0 : Fin 2) c + PiLp.single 2 (1 : Fin 2) d) =
      inner ℝ a c + inner ℝ b d := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.single_eq_same,
    PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
    PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero]

/-- Mollification contracts the squared norm of an interval increment;
pinned ZH-E6 §7.3, (12), using BI-3.3. -/
theorem interval_increment_norm_sq (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x t : ℝ) : ‖φ.intervalTest ε (x + t) - φ.intervalTest ε x‖ ^ 2 ≤ |t| := by
  have hp := φ.covariancePrimitive_properties_provider ε
  have hz : φ.covariancePrimitive ε 0 = 0 := intervalIntegral.integral_same
  have hd (t : ℝ) : HasDerivAt
      (fun t => φ.intervalTest ε (x + t) - φ.intervalTest ε x)
      (φ.slopeTest ε (x + t)) t := by
    have hshift : HasDerivAt (fun t : ℝ => x + t) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).const_add x
    have hchain := ((φ.intervalTest_properties_provider ε).2.1 (x + t)).scomp t hshift
    simpa only [Function.comp_def, id_eq, one_smul] using!
      hchain.sub_const (φ.intervalTest ε x)
  have hb (t : ℝ) : |inner ℝ
      (φ.intervalTest ε (x + t) - φ.intervalTest ε x)
      (φ.slopeTest ε (x + t))| ≤ 1 / 2 := by
    rw [real_inner_comm, inner_sub_right,
      (φ.slope_interval_contraction_provider ε (x + t) (x + t)).2.2.1,
      (φ.slope_interval_contraction_provider ε (x + t) x).2.2.1,
      sub_self, hz, add_zero, show x - (x + t) = -t by ring, hp.2.2.1 t]
    convert hp.2.2.2.2.1 t using 1
    congr 1
    ring
  exact norm_sq_primitive_le_abs hd (by simp only [add_zero, sub_self]) hb t

/-- The section-growth condition in pinned ZH-E6 §7.6 implies the three
absolute-integrability premises of scalar Gaussian integration by parts. -/
theorem scalar_growth_integrable (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∃ C A : ℝ, ∀ r, |f r| + |deriv f r| ≤ C * (1 + |r|) * Real.exp (A * |r|)) :
    Integrable f (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (deriv f) (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (fun r => r * f r) (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨C, A, hCA⟩ := hb
  -- Gaussian exponential moments absorb each of the polynomial factors.
  have hmoment (n : ℕ) : Integrable
      (fun r : ℝ => |r| ^ n * Real.exp (|A| * |r|))
      (ProbabilityTheory.gaussianReal 0 1) := by
    simpa only [zero_add, zero_sub, zero_mul, id_eq] using
      ProbabilityTheory.integrable_pow_abs_mul_exp_add_of_integrable_exp_mul
        (v := 0) (t := |A| + 1) (X := fun r : ℝ => r)
        (ProbabilityTheory.integrable_exp_mul_gaussianReal _)
        (ProbabilityTheory.integrable_exp_mul_gaussianReal _)
        (abs_nonneg A) (by rw [abs_of_pos (by positivity : 0 < |A| + 1)]; linarith) n
  have hzero : Integrable (fun r => Real.exp (|A| * |r|))
      (ProbabilityTheory.gaussianReal 0 1) := by
    simpa only [pow_zero, one_mul] using hmoment 0
  have hone : Integrable (fun r => |r| * Real.exp (|A| * |r|))
      (ProbabilityTheory.gaussianReal 0 1) := by
    simpa only [pow_one] using hmoment 1
  have hmajor := (hzero.add hone).const_mul |C|
  have hprod := (hone.add (hmoment 2)).const_mul |C|
  -- Replace the growth constants by their absolute values before domination.
  have hbound (r : ℝ) : |f r| + |deriv f r| ≤
      |C| * (Real.exp (|A| * |r|) + |r| * Real.exp (|A| * |r|)) := by
    calc
      _ ≤ C * (1 + |r|) * Real.exp (A * |r|) := hCA r
      _ ≤ |C| * (1 + |r|) * Real.exp (|A| * |r|) := by
        gcongr
        · exact le_abs_self C
        · exact le_abs_self A
      _ = _ := by ring
  have hfi : Integrable f (ProbabilityTheory.gaussianReal 0 1) :=
    hmajor.mono' hf.continuous.aestronglyMeasurable (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound r))
  have hdi : Integrable (deriv f) (ProbabilityTheory.gaussianReal 0 1) :=
    hmajor.mono' (hf.continuous_deriv le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound r))
  refine ⟨hfi, hdi, hprod.mono'
    (continuous_id.mul hf.continuous).aestronglyMeasurable ?_⟩
  apply Eventually.of_forall
  intro r
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |r| * |f r| ≤ |r| * (|C| *
        (Real.exp (|A| * |r|) + |r| * Real.exp (|A| * |r|))) :=
      mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hbound r)) (abs_nonneg _)
    _ = _ := by dsimp only [Pi.add_apply]; ring

end GaussianAnalysis.OneJumpLocalization
