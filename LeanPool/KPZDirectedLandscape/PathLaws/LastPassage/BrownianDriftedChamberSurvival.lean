/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBridge
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDriftTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianOrderedDriftLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEquispacedDrift
import Mathlib.Tactic

/-! # Drifted Brownian chamber survival -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PathLaws

private theorem gaussianPDFReal_drift_shift (T : ℝ≥0) (hT : (0 : ℝ) < T) (m a z : ℝ) :
    Real.exp (a * (z - m) - a ^ 2 * (T : ℝ) / 2) * gaussianPDFReal m T z =
      gaussianPDFReal (m + a * (T : ℝ)) T z := by
  -- Complete the square in the Gaussian exponent.
  unfold gaussianPDFReal
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp [ne_of_gt hT]
  ring

private theorem drifted_chamber_determinant_expansion {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x ξ y : Fin n → ℝ) :
    Real.exp (∑ i, (ξ i * (y i - x i) - ξ i ^ 2 * (T : ℝ) / 2)) *
      Matrix.det (Matrix.of fun i j => gaussianPDFReal (x i) T (y j)) =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      (Real.exp (∑ i, ξ i * (x (σ i) - x i)) *
        ∏ i, gaussianPDFReal (x (σ i) + ξ i * (T : ℝ)) T (y i)) := by
  classical
  -- Expand the determinant and complete the square coordinate by coordinate.
  rw [Matrix.det_apply', Finset.mul_sum]
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_left_comm]
  congr 1
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← gaussianPDFReal_drift_shift T hT (x (σ i)) (ξ i) (y i), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The tilted determinant is integrable by the Gaussian product expansion
`drifted_chamber_determinant_expansion`. -/
theorem integrable_drifted_chamber_determinant {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x ξ : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ =>
      Real.exp (∑ i, (ξ i * (y i - x i) - ξ i ^ 2 * (T : ℝ) / 2)) *
        Matrix.det (Matrix.of fun i j => gaussianPDFReal (x i) T (y j))) volume := by
  classical
  -- Each summand is a constant multiple of a product of Gaussian densities.
  simp_rw [drifted_chamber_determinant_expansion T hT]
  apply integrable_finsetSum
  intro σ _
  exact ((Integrable.fintype_prod (fun i =>
    integrable_gaussianPDFReal (x (σ i) + ξ i * (T : ℝ)) T)).const_mul _).const_mul _

private theorem drifted_coefficient_sum {n : ℕ} (x ξ : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      Real.exp (∑ i, ξ i * (x (σ i) - x i))) =
    Real.exp (-(∑ i, ξ i * x i)) *
      Matrix.det (Matrix.of fun i j => Real.exp (x i * ξ j)) := by
  classical
  -- Factor the initial-position exponential from the determinant expansion.
  rw [Matrix.det_apply', Finset.mul_sum]
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have he : Real.exp (∑ i, ξ i * (x (σ i) - x i)) =
      Real.exp (-(∑ i, ξ i * x i)) * Real.exp (∑ i, x (σ i) * ξ i) := by
    rw [← Real.exp_add]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    have hs : (∑ i, ξ i * x (σ i)) = ∑ i, x (σ i) * ξ i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    ring
  rw [← Real.exp_sum, he]
  ring

/-- The finite-horizon drifted path survival mass is the tilted killed
endpoint integral, by `brownianChamberPathsKernel_map_drift` and
`brownian_chamber_killed_transition_density`. -/
theorem drifted_chamber_survival_integral {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x ξ : Fin n → ℝ) (hx : StrictMono x) :
    ((brownianChamberPathsKernel n T x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩)
      (brownianChamberSurvival T)).toReal =
    ∫ y in {y : Fin n → ℝ | StrictMono y},
      Real.exp (∑ i, (ξ i * (y i - x i) - ξ i ^ 2 * (T : ℝ) / 2)) *
        Matrix.det (Matrix.of fun i j => gaussianPDFReal (x i) T (y j)) := by
  classical
  let A := brownianChamberSurvival (n := n) T
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  let e := brownianChamberEndpoint (n := n) T
  let w : (Fin n → ℝ) → ℝ := fun y =>
    Real.exp (∑ i, (ξ i * (y i - x i) - ξ i ^ 2 * (T : ℝ) / 2))
  let d : (Fin n → ℝ) → ℝ := fun y =>
    Matrix.det (Matrix.of fun i j => gaussianPDFReal (x i) T (y j))
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hw : Measurable (fun y => ENNReal.ofReal (w y)) := by
    dsimp [w]
    fun_prop
  have hwpos (y : Fin n → ℝ) : 0 ≤ w y := Real.exp_nonneg _
  have hd : Measurable (fun y => ENNReal.ofReal (d y)) :=
    ENNReal.measurable_ofReal.comp (continuous_brownian_chamber_det T x).measurable
  have hkernel : (((brownianChamberPathsKernel n T x).restrict A).map e) =
      brownianChamberKernel n T x := by
    rw [brownianChamberKernel_apply, ← brownianChamberPathsKernel_apply]
  have hk : brownianChamberKernel n T x =
      (volume.withDensity (fun y => ENNReal.ofReal (d y))).restrict C := by
    rw [brownianChamberKernel_apply]
    exact brownian_chamber_killed_transition_density (fun _ => DL.standardWienerPathLaw)
      (fun _ => DL.standardWienerPathLaw_isBrownian) T (by exact_mod_cast hT) x hx
  have hnonneg : 0 ≤ᵐ[volume.restrict C] (fun y => w y * d y) := by
    filter_upwards [ae_restrict_mem hC] with y hy
    exact mul_nonneg (Real.exp_nonneg _) (brownian_chamber_det_nonneg
      (fun _ => DL.standardWienerPathLaw) (fun _ => DL.standardWienerPathLaw_isBrownian)
      T (by exact_mod_cast hT) x hx y hy)
  have hi : IntegrableOn (fun y => w y * d y) C :=
    (integrable_drifted_chamber_determinant T hT x ξ).integrableOn
  -- Transfer the terminal weight through the killed endpoint map.
  have hmass : ((brownianChamberPathsKernel n T x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩)) A =
      ENNReal.ofReal (∫ y in C, w y * d y) := by
    rw [brownianChamberPathsKernel_map_drift T hT x ξ, withDensity_apply _ hA]
    change (∫⁻ p, ENNReal.ofReal (w (e p)) ∂(brownianChamberPathsKernel n T x).restrict A) = _
    rw [← lintegral_map hw he]
    rw [hkernel]
    rw [hk, restrict_withDensity hC,
      lintegral_withDensity_eq_lintegral_mul _ hd hw]
    simp_rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (d _)), ← ENNReal.ofReal_mul (hwpos _)]
    exact (ofReal_integral_eq_lintegral_ofReal hi hnonneg).symm
  -- Convert the finite nonnegative mass to a real integral.
  rw [hmass, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

private theorem gaussian_product_chamber_integral {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (m : Fin n → ℝ) :
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      ∏ i, gaussianPDFReal (m i) T (y i)) =
      (Measure.pi (fun i => gaussianReal (m i) T) {y | StrictMono y}).toReal := by
  classical
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hi : IntegrableOn (fun y : Fin n → ℝ => ∏ i, gaussianPDFReal (m i) T (y i)) C :=
    (Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) T)).integrableOn
  have hn : 0 ≤ᵐ[volume.restrict C] (fun y : Fin n → ℝ =>
      ∏ i, gaussianPDFReal (m i) T (y i)) :=
    ae_of_all _ fun y => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  -- The accepted Gaussian product density identifies the nonnegative integral.
  rw [DL.brownian_endpoint_gaussian_product_density T hT m, withDensity_apply _ hC,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

/-- The drifted survival mass is a finite signed sum of ordered Gaussian
probabilities, by `drifted_chamber_survival_integral` and
`brownian_endpoint_gaussian_product_density`. -/
theorem drifted_chamber_survival_gaussian_sum {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x ξ : Fin n → ℝ) (hx : StrictMono x) :
    ((brownianChamberPathsKernel n T x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩)
      (brownianChamberSurvival T)).toReal =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      Real.exp (∑ i, ξ i * (x (σ i) - x i)) *
      (Measure.pi (fun i => gaussianReal (x (σ i) + ξ i * (T : ℝ)) T)
        {y | StrictMono y}).toReal := by
  classical
  rw [drifted_chamber_survival_integral T hT x ξ hx]
  -- Expand only after the nonnegative mass has become a real integral.
  simp_rw [drifted_chamber_determinant_expansion T hT]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul, integral_const_mul, gaussian_product_chamber_integral T hT]
    ring
  · intro σ _
    exact (((Integrable.fintype_prod (fun i =>
      integrable_gaussianPDFReal (x (σ i) + ξ i * (T : ℝ)) T)).const_mul _).const_mul
        _).integrableOn

/-- Finite-horizon drifted survival masses converge to the exponential
determinant, by `drifted_chamber_survival_gaussian_sum` and
`gaussian_ordered_drift_limit`. -/
theorem drifted_chamber_survival_limit {n : ℕ} (x ξ : Fin n → ℝ)
    (hx : StrictMono x) (hξ : StrictMono ξ) :
    Tendsto (fun T : ℝ≥0 =>
      ((brownianChamberPathsKernel n T x).map
        (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩)
        (brownianChamberSurvival T)).toReal) atTop
      (𝓝 (Real.exp (-(∑ i, ξ i * x i)) *
        Matrix.det (Matrix.of fun i j => Real.exp (x i * ξ j)))) := by
  classical
  -- Each ordered Gaussian probability tends to one under ordered drifts.
  have ht (σ : Equiv.Perm (Fin n)) :
      Tendsto (fun T : ℝ≥0 =>
        (Measure.pi (fun i => gaussianReal (x (σ i) + ξ i * (T : ℝ)) T)
          {y | StrictMono y}).toReal) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (show (1 : ℝ≥0∞) ≠ ⊤ by simp)).comp
      (gaussian_ordered_drift_limit (fun i => x (σ i)) ξ hξ)
    simpa only [Function.comp_def, ENNReal.toReal_one] using h
  have hs := tendsto_finsetSum Finset.univ (fun σ (_ : σ ∈ Finset.univ) =>
    (ht σ).const_mul ((Equiv.Perm.sign σ : ℝ) *
      Real.exp (∑ i, ξ i * (x (σ i) - x i))))
  rw [show (∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i, ξ i * (x (σ i) - x i))) * 1) =
      Real.exp (-(∑ i, ξ i * x i)) *
        Matrix.det (Matrix.of fun i j => Real.exp (x i * ξ j)) by
          simpa using drifted_coefficient_sum x ξ] at hs
  -- Positive horizons satisfy the exact finite-horizon formula.
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  exact (drifted_chamber_survival_gaussian_sum T (by exact_mod_cast hT) x ξ hx).symm

/-- Independent Brownian rows with ordered starting points and strictly
ordered drifts survive forever with the determinant probability, by
`drifted_chamber_survival_limit` and continuity from above. -/
theorem drifted_brownian_chamber_survival {n : ℕ} (x ξ : Fin n → ℝ)
    (hx : StrictMono x) (hξ : StrictMono ξ) :
    ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}).toReal =
    Real.exp (-(∑ i, ξ i * x i)) *
      Matrix.det (Matrix.of fun i j => Real.exp (x i * ξ j)) := by
  classical
  let P : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  let E : ℕ → Set (Fin n → C(ℝ≥0, ℝ)) := fun k =>
    {w | ∀ t : ℝ≥0, t ≤ k → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}
  let F := fun (T : ℝ≥0) (w : Fin n → C(ℝ≥0, ℝ)) i =>
    brownianChamberPath T (x i) (w i) +
      ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩
  have hF (T : ℝ≥0) : Measurable (F T) := by
    apply measurable_pi_iff.mpr
    intro i
    have hp : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) => brownianChamberPath T (x i) (w i)) :=
      ((continuous_brownianChamberPath_joint T).measurable.comp
        (measurable_const.prodMk (measurable_pi_apply i)))
    exact hp.add_const _
  have hEeq (k : ℕ) : E k = F k ⁻¹' brownianChamberSurvival k := by
    ext w
    constructor
    · intro hw u
      exact hw ⟨u.val, u.property.1⟩ u.property.2
    · intro hw t ht
      exact hw ⟨t, t.val_nonneg, ht⟩
  have hE (k : ℕ) : MeasurableSet (E k) := by
    rw [hEeq]
    exact measurableSet_ordered_paths.preimage (hF k)
  have hanti : Antitone E := by
    intro a b hab w hw t ht
    exact hw t (ht.trans (by exact_mod_cast hab))
  have hinter : (⋂ k, E k) =
      {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hw t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact hw k t hk
    · intro hw k t _
      exact hw t
  -- Each finite event is the compact drifted path survival event.
  have hmass (k : ℕ) : P (E k) =
      ((brownianChamberPathsKernel n k x).map
        (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩))
          (brownianChamberSurvival k) := by
    have hshift : Measurable (fun p : Fin n → C(Set.Icc (0 : ℝ) (k : ℝ≥0), ℝ) =>
        fun i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩) := by
      fun_prop
    have hbase : (P.map (fun w i => brownianChamberPath (k : ℝ≥0) (x i) (w i))) =
        brownianChamberPathsKernel n k x := by
      rw [brownianChamberPathsKernel_apply]
      exact Measure.pi_map_pi (fun i => (((continuous_brownianChamberPath_joint k).measurable.comp
        (measurable_const.prodMk measurable_id))).aemeasurable)
    have hB : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) =>
        fun i => brownianChamberPath (k : ℝ≥0) (x i) (w i)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (continuous_brownianChamberPath_joint k).measurable.comp
        (measurable_const.prodMk (measurable_pi_apply i))
    rw [hEeq, ← Measure.map_apply (hF k)
      (show MeasurableSet (brownianChamberSurvival (n := n) k) from measurableSet_ordered_paths),
      ← hbase, Measure.map_map hshift hB]
    rfl
  -- Continuity from above identifies the limit with the all-time event.
  have hcont := tendsto_measure_iInter_atTop (μ := P) (fun k => (hE k).nullMeasurableSet)
    hanti ⟨0, measure_ne_top P _⟩
  have hcontR := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hcont
  have hlim := (drifted_chamber_survival_limit x ξ hx hξ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop)
  apply tendsto_nhds_unique _ hlim
  simpa only [Function.comp_def, hinter, hmass] using hcontR

/-- For equally spaced positive drifts, `drifted_brownian_chamber_survival`
factors into the gap product of `equispaced_drift_det`. -/
theorem equispaced_drift_brownian_chamber_survival {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (r : ℝ) (hr : 0 < r) :
    ((DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + (r * (i : ℝ)) * (t : ℝ))}).toReal =
    ∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))) := by
  have hξ : StrictMono (fun i : Fin n => r * (i : ℝ)) := by
    intro i j hij
    apply mul_lt_mul_of_pos_left _ hr
    exact_mod_cast hij
  -- Apply the general survival formula and factor its determinant.
  rw [drifted_brownian_chamber_survival x (fun i => r * (i : ℝ)) hx hξ]
  exact equispaced_drift_det x r

end PathLaws
