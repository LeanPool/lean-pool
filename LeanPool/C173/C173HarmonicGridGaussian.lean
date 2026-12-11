/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicInitialGaussian
public import LeanPool.C173.C173Call28NativeStepKernel
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Joint Gaussian law for native harmonic finite-mesh approximations -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C173

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω}

omit [DecidableEq ι] in
private theorem native_start_indep_noise {K : ι → ι → ℝ} {T : ℝ}
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent) :
    IndepFun (path.state 0) (fun w i t ↦ path.noise i t w) P := by
  have h0 : (fun w ↦ path.shifted w 0) =ᵐ[P] path.state 0 := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ (path.brownian i).eval_zero_ae_eq_zero)] with w hw
    ext i
    simp [GibbsQuarticPath.state, additiveNoise, hw]
  exact hind.congr h0 Filter.EventuallyEq.rfl

omit [DecidableEq ι] in
/-- The actual initial vector and every increment of the same native
Brownian mesh form a joint Gaussian vector. Repeated mesh endpoints are
permitted. The initial state is the actual equilibrium draw. -/
theorem harmonic_start_grid_hasGaussianLaw [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    (t : ℕ → ℝ≥0) (n : ℕ) :
    HasGaussianLaw
      (fun w ↦ (path.state 0 w, fun (i : ι) (j : Fin n) ↦
        Call28.coordinateStep path t j i w)) P := by
  classical
  let z : ι → Ω → Fin n → ℝ := fun i w j ↦ Call28.coordinateStep path t j i w
  let x := fun w ↦ path.state 0 w
  let restrictGrid : (ℝ≥0 → ℝ) → (Fin n → ℝ) :=
    fun b j ↦ b (t (j.val + 1)) - b (t j.val)
  have hr : Measurable restrictGrid := Measurable.of_eval fun j ↦
    (measurable_pi_apply (t (j.val + 1))).sub (measurable_pi_apply (t j.val))
  have hz (i : ι) : HasGaussianLaw (z i) P := by
    exact (path.brownian i).isGaussianProcess.hasGaussianLaw_increments
      (t := fun j : Fin (n + 1) ↦ t j.val)
  have hInd : iIndepFun z P := path.independentCoordinates.comp (fun _ ↦ restrictGrid) (fun _ ↦ hr)
  have hNoise := hInd.hasGaussianLaw hz
  have hc : Measurable (fun b : ι → (ℝ≥0 → ℝ) ↦ fun i ↦ restrictGrid (b i)) :=
    Measurable.of_eval fun i ↦ hr.comp (measurable_pi_apply i)
  have hInd' : IndepFun x (fun w i ↦ z i w) P :=
    (native_start_indep_noise path hind).comp measurable_id hc
  have hX := (RootDensity.harmonic_native_initial_hasLaw_multivariate K hK hT path).hasGaussianLaw
  have hX' : HasGaussianLaw x P :=
    hX.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ))
  exact hInd'.hasGaussianLaw hX' hNoise

omit [DecidableEq ι] in
/-- Arbitrary finite labels may select different linear combinations of
the native equilibrium draw and mesh increments. No distinctness
condition is imposed on rows, sites, or dates. -/
theorem harmonic_grid_rows_hasGaussianLaw [IsProbabilityMeasure P]
    {J : Type*} [Finite J] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    {T : ℝ} (hT : 0 < T) (path : GibbsQuarticPath P K 0 0 T)
    (hind : path.InitialNoiseIndependent) (t : ℕ → ℝ≥0) {n : ℕ}
    (a : J → ι → ℝ) (b : J → Fin n × ι → ℝ) :
    HasGaussianLaw (fun w j ↦ (∑ i, a j i * path.state 0 w i) +
      Call28.stepSum path t (b j) w) P := by
  let : Fintype J := Fintype.ofFinite J
  classical
  let first : J → (ι → ℝ) →L[ℝ] ℝ := fun j ↦
    ∑ i, a j i • ContinuousLinearMap.proj i
  let second : J → (ι → Fin n → ℝ) →L[ℝ] ℝ := fun j ↦
    ∑ ij : Fin n × ι,
      let getSite : (ι → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.proj ij.2
      let getCell : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ij.1
      b j ij • (getCell.comp getSite)
  let mapRows : ((ι → ℝ) × (ι → Fin n → ℝ)) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      (first j).comp (ContinuousLinearMap.fst ℝ _ _) +
      (second j).comp (ContinuousLinearMap.snd ℝ _ _)
  have h := (harmonic_start_grid_hasGaussianLaw K hK hT path hind t n).map_fun mapRows
  have hEval (w : Ω) :
      mapRows (path.state 0 w, fun i j ↦ Call28.coordinateStep path t j i w) =
        fun j ↦ (∑ i, a j i * path.state 0 w i) + Call28.stepSum path t (b j) w := by
    ext j
    simp [mapRows, first, second, Call28.stepSum]
  exact h.congr (Filter.Eventually.of_forall hEval)

/-- Exact mean and variance of a native scalar mesh row. The two
variance contributions use the actual equilibrium and Brownian laws. -/
theorem harmonic_grid_row_moments [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ}
    (a : ι → ℝ) (b : Fin n × ι → ℝ) :
    let F := fun w ↦ dotProduct a (path.state 0 w) + Call28.stepSum path t b w
    (∫ w, F w ∂P) = 0 ∧
    Var[F; P] = T * dotProduct a (K⁻¹.mulVec a) +
      ∑ j, b j * b j * ((t (j.1.val + 1) : ℝ) - t j.1.val) := by
  let A := fun w ↦ dotProduct a (path.state 0 w)
  let B := Call28.stepSum path t b
  let : IsProbabilityMeasure (gibbsMeasure 0 0 K T) := by
    rw [← path.state_initial.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff path.state_initial.aemeasurable).2 inferInstance
  have hlaw : HasLaw A (gaussianReal 0 (Real.toNNReal (T * dotProduct a (K⁻¹.mulVec a)))) P :=
    (RootDensity.harmonic_linear_gibbs_hasLaw K hK a hT).comp path.state_initial
  have hA : MemLp A 2 P := hlaw.hasGaussianLaw.memLp_two
  have hB : MemLp B 2 P := Call28.stepSum_memLp path t b
  have hAmean : (∫ w, A w ∂P) = 0 := by
    rw [hlaw.integral_eq]
    exact integral_id_gaussianReal
  have hBmean : (∫ w, B w ∂P) = 0 := Call28.stepSum_mean path t b
  have hAcross : IndepFun A B P := by
    let noiseRow (f : ι → ℝ≥0 → ℝ) := ∑ j : Fin n × ι,
      b j * (f j.2 (t (j.1.val + 1)) - f j.2 (t j.1.val))
    have hm : Measurable noiseRow := Finset.univ.measurable_fun_sum fun j _ ↦ by
      have he (s : ℝ≥0) : Measurable (fun f : ι → ℝ≥0 → ℝ ↦ f j.2 s) :=
        (measurable_pi_apply s).comp (measurable_pi_apply j.2)
      exact measurable_const.mul ((he _).sub (he _))
    exact (native_start_indep_noise path hind).comp
      (Finset.univ.measurable_fun_sum fun i _ ↦ measurable_const.mul (measurable_pi_apply i)) hm
  have hVarA : Var[A; P] = T * dotProduct a (K⁻¹.mulVec a) := by
    rw [hlaw.variance_eq]
    rw [show (id : ℝ → ℝ) = (fun x ↦ x) from rfl, variance_fun_id_gaussianReal]
    exact Real.coe_toNNReal _ (mul_nonneg hT.le
      (by simpa only [star_trivial] using hK.inv.posSemidef.dotProduct_mulVec_nonneg a))
  have hVarB := Call28.stepSum_bilinear_isometry path ht b b
  change cov[B, B; P] = _ at hVarB
  rw [covariance_self hB.aemeasurable] at hVarB
  change (∫ w, A w + B w ∂P) = 0 ∧ Var[fun w ↦ A w + B w; P] = _
  constructor
  · simp only [integral_add (hA.integrable (by norm_num)) (hB.integrable (by norm_num)),
      hAmean, hBmean, add_zero]
  · rw [variance_fun_add hA hB, hAcross.covariance_eq_zero hA hB, mul_zero, add_zero,
      hVarA, hVarB]

end
end C173
