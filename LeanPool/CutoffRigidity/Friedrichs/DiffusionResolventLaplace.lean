/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapts the Laplace integral argument of CutoffRigidity/Riemann/DiffKer11.lean.

module

public import LeanPool.CutoffRigidity.Friedrichs.DiffusionDynkin
public import LeanPool.CutoffRigidity.Friedrichs.ResolventLaplace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Pointwise Laplace formula for the weighted diffusion resolvent -/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (regular : HasContinuousDiffusion F hV hμ)

/-- A test orbit at fixed time is continuous in its starting point. -/
theorem continuous_diffusionTestOrbit_space (f : testSub F M) (t : ℝ≥0) :
    Continuous (fun x => diffusionTestOrbit F hV hμ regular f x t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa only [diffusionTestOrbit_zero] using testSub_continuous F f
  · simp only [diffusionTestOrbit_eq_representative F hV hμ regular ht]
    exact (L2Kernel.HasContinuousRepresentatives.representative _ _).continuous

variable [IsRiemannianManifold 𝓘(ℝ, F) M] [ConnectedSpace M] [CompleteSpace M]

/-- The Laplace integral of the weighted transition orbit is continuous and represents the
Friedrichs resolvent of the test function in L². -/
theorem diffusion_resolvent_laplace {parameter : ℝ} (hParameter : 0 < parameter)
    (f : testSub F M) :
    let integral : M → ℝ := fun x => ∫ t in Ioi (0 : ℝ),
      Real.exp (-parameter * t) * diffusionTestOrbit F hV hμ regular f x t.toNNReal
    Continuous integral ∧
      ((diffFormData F hV hμ).resolvent parameter (testToL2 F μ f) : M → ℝ) =ᵐ[μ] integral := by
  intro integral
  let orbit (x : M) (t : ℝ) := diffusionTestOrbit F hV hμ regular f x t.toNNReal
  let weight (t : ℝ) := Real.exp (-parameter * t)
  obtain ⟨bound, hBound⟩ := f.property.2.exists_bound_of_continuous (testSub_continuous F f)
  have hWeight : Continuous weight := by dsimp [weight]; fun_prop
  have hTime (x : M) : Continuous (orbit x) := continuous_diffusionTestOrbit F hV hμ regular f x
  have hSpace (t : ℝ) : Continuous (fun x => orbit x t) :=
    continuous_diffusionTestOrbit_space F hV hμ regular f t.toNNReal
  have hDominant : IntegrableOn (fun t => weight t * bound) (Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 hParameter).mul_const bound
  have hNorm (x : M) (t : ℝ) : ‖weight t * orbit x t‖ ≤ weight t * bound := by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_diffusionTestOrbit_le F hV hμ regular f hBound x _)
      (Real.exp_pos _).le
  have hContinuous : Continuous integral := continuous_of_dominated
    (fun x => (hWeight.mul (hTime x)).aestronglyMeasurable)
    (fun x => ae_of_all _ (hNorm x)) hDominant
    (ae_of_all _ (fun t => continuous_const.mul (hSpace t)))
  have hLp : MemLp integral 2 μ := MemLp.of_bound hContinuous.aestronglyMeasurable _
    (ae_of_all _ (fun x => norm_integral_le_of_norm_le hDominant (ae_of_all _ (hNorm x))))
  refine ⟨hContinuous, ?_⟩
  suffices h : (diffFormData F hV hμ).resolvent parameter (testToL2 F μ f) =
      hLp.toLp integral from h ▸ MemLp.coeFn_toLp hLp
  have hJoint : Measurable (fun z : M × ℝ => weight z.2 * orbit z.1 z.2) := by
    have hOrbit := measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ) (x : M) => orbit x t) hTime (fun t => (hSpace t).measurable)
    exact (hWeight.measurable.comp measurable_snd).mul (hOrbit.comp measurable_swap)
  refine ext_inner_right ℝ fun test => ?_
  rw [FormData.inner_resolvent_eq_laplace _ hParameter, MeasureTheory.L2.inner_def]
  have hProduct : Integrable (fun z : M × ℝ => (weight z.2 * orbit z.1 z.2) * test z.1)
      (μ.prod (volume.restrict (Ioi 0))) := by
    have hTest := ((Lp.memLp test).integrable one_le_two).norm
    refine (hTest.mul_prod hDominant).mono'
      (hJoint.mul
        ((Lp.stronglyMeasurable test).measurable.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    simpa only [norm_mul, mul_comm _ ‖test z.1‖] using
      mul_le_mul_of_nonneg_left (hNorm z.1 z.2) (norm_nonneg (test z.1))
  have hPairing : ∫ x, inner ℝ (hLp.toLp integral x) (test x) ∂μ =
      ∫ x, (∫ t in Ioi (0 : ℝ), (weight t * orbit x t) * test x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hLp] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm (test x), integral_mul_const]
  rw [hPairing, integral_integral_swap hProduct]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hPositive : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(regular t.toNNReal hPositive).ae_representative (testToL2 F μ f)]
    with x hx
  change weight t * inner ℝ _ _ = _
  rw [hx, ← diffusionTestOrbit_eq_representative F hV hμ regular hPositive]
  simp only [RCLike.inner_apply, conj_trivial]
  change weight t * (test x * orbit x t) = weight t * orbit x t * test x
  rw [mul_comm (test x), mul_assoc]

end CutoffRigidity.Riemann.Diff
