/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided

/-! # Brownian difference path -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- The normalized difference of two continuous half-line paths. -/
noncomputable def brownianDifferencePath (B D : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  (Real.sqrt 2)⁻¹ • (B - D)

/-- The normalized difference evaluates pointwise. Brownian tail route, Step 4. -/
theorem brownianDifferencePath_apply (B D : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    brownianDifferencePath B D t = (B t - D t) / Real.sqrt 2 := by
  simp only [brownianDifferencePath, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The normalized difference of independent standard Brownian paths is standard
Brownian on the same probability space. Brownian tail route, Step 4. -/
theorem brownianDifferencePath_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B D : Ω → C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun t ω => B ω t) P)
    (hD : IsBrownianReal (fun t ω => D ω t) P) (hi : IndepFun B D P) :
    IsBrownianReal (fun t ω => brownianDifferencePath (B ω) (D ω) t) P := by
  classical
  -- Independent finite evaluation vectors are jointly Gaussian.
  have hg : IsGaussianProcess (fun t ω => brownianDifferencePath (B ω) (D ω) t) P := by
    constructor
    intro I
    let e : C(ℝ≥0, ℝ) → I → ℝ := fun w i => w i.1
    have hm : Measurable e := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    have hj := (hi.comp hm hm).hasGaussianLaw
      (has_gaussian_law_finite_family hB.isGaussianProcess (fun i : I => i.1))
      (has_gaussian_law_finite_family hD.isGaussianProcess (fun i : I => i.1))
    let L : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun f i := (Real.sqrt 2)⁻¹ * (f.1 i - f.2 i)
        map_add' f g := by ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        map_smul' c f := by ext i; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring
        cont := continuous_pi fun i => by fun_prop }
    convert hj.map L using 1
    funext ω i
    change (Real.sqrt 2)⁻¹ * (B ω i.1 - D ω i.1) = _
    rfl
  have hLpB (t : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hLpD (t : ℝ≥0) := (hD.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  -- Both means vanish, and independence kills both cross-covariances.
  have hm (t : ℝ≥0) : ∫ ω, brownianDifferencePath (B ω) (D ω) t ∂P = 0 := by
    simp_rw [brownianDifferencePath_apply, div_eq_mul_inv, mul_comm _ (Real.sqrt 2)⁻¹]
    rw [integral_const_mul, integral_sub (hB.integrable_eval t) (hD.integrable_eval t),
      hB.integral_eval, hD.integral_eval]
    ring
  have hc (s t : ℝ≥0) : cov[fun ω => brownianDifferencePath (B ω) (D ω) s,
      fun ω => brownianDifferencePath (B ω) (D ω) t; P] = min (s : ℝ) (t : ℝ) := by
    have hBD := (hi.comp (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval
      t)).covariance_eq_zero (hLpB s) (hLpD t)
    have hDB := (hi.symm.comp (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval
      t)).covariance_eq_zero (hLpD s) (hLpB t)
    change cov[fun ω => B ω s, fun ω => D ω t; P] = 0 at hBD
    change cov[fun ω => D ω s, fun ω => B ω t; P] = 0 at hDB
    simp_rw [brownianDifferencePath_apply, div_eq_mul_inv, mul_comm _ (Real.sqrt 2)⁻¹]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sub_fun_sub (hLpB s) (hLpD s) (hLpB t) (hLpD t),
      hB.covariance_fun_eval, hD.covariance_fun_eval, hBD, hDB]
    rw [NNReal.coe_min]
    have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp
    rw [hs]
    ring
  -- The Gaussian covariance characterization and path continuity complete the proof.
  refine { toIsPreBrownianReal := hg.isPreBrownianReal_of_covariance hm ?_
           cont := Filter.Eventually.of_forall fun ω => (brownianDifferencePath (B ω) (D
             ω)).continuous }
  intro s t hst
  rw [hc, min_eq_left (NNReal.coe_le_coe.mpr hst)]

end PathLaws

end
