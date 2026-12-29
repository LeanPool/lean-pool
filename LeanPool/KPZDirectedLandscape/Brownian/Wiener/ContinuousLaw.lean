/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Brownian/Existence/OneSided.lean at commit
-- 83ea996 (statement only; the proof is independent).
module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
import LeanPool.KPZDirectedLandscape.Brownian.Modification.Glue
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Distributions.Gaussian.Real
import LeanPool.KPZDirectedLandscape.Brownian.Extension.ProjectiveLimit

/-! The standard one-sided Wiener probability on continuous real paths. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

/-! ## The coordinate Brownian law and its fourth increment moment. -/

private theorem wiener_exists_coordinate_law :
    ∃ P : ProbabilityMeasure (ℝ≥0 → ℝ),
      IsPreBrownianReal (fun t x => x t) (P : Measure (ℝ≥0 → ℝ)) := by
  obtain ⟨P, hP, _⟩ := existsUnique_projective_limit_probability_measure (E := fun _ : ℝ≥0 => ℝ)
    BrownianReal.projectiveFamily BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  refine ⟨P, ⟨fun I => ⟨?_, hP I⟩⟩⟩
  exact (Measurable.of_eval fun i : I => measurable_pi_apply (i : ℝ≥0)).aemeasurable

private def wienerFourthPower (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|x| ^ 4)

private theorem measurable_wienerFourthPower : Measurable wienerFourthPower := by
  unfold wienerFourthPower
  fun_prop

private theorem wiener_standard_fourth_moment_lt_top :
    (∫⁻ x, wienerFourthPower x ∂gaussianReal 0 1) < ∞ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (p := 4) (by norm_num) (by simp) (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
  have hp (x : ℝ) : wienerFourthPower x = ‖id x‖ₑ ^ (4 : ℝ≥0∞).toReal := by
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [wienerFourthPower, ENNReal.ofReal_pow (abs_nonneg x), ← Real.norm_eq_abs, ofReal_norm]
    rfl
  simpa only [← hp] using h

private theorem wiener_gaussian_fourth_moment (v : ℝ≥0) :
    (∫⁻ x, wienerFourthPower x ∂gaussianReal 0 v) =
      ENNReal.ofReal ((v : ℝ) ^ 2) * (∫⁻ x, wienerFourthPower x ∂gaussianReal 0 1) := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var, lintegral_dirac, wienerFourthPower]
  let c := Real.sqrt (v : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = (v : ℝ) := Real.sq_sqrt v.val_nonneg
  have hvar : (NNReal.mk (c ^ 2) (sq_nonneg c)) = v := NNReal.eq hc2
  have hlaw : HasLaw (fun x : ℝ => c * x) (gaussianReal 0 v) (gaussianReal 0 1) :=
    ⟨(measurable_const.mul measurable_id).aemeasurable, by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, hvar]⟩
  have hscale (x : ℝ) :
      wienerFourthPower (c * x) = ENNReal.ofReal ((v : ℝ) ^ 2) * wienerFourthPower x := by
    have hc4 : c ^ 4 = (v : ℝ) ^ 2 := by rw [← hc2]; ring
    simp only [wienerFourthPower, abs_mul, abs_of_nonneg hc, mul_pow, hc4,
      ENNReal.ofReal_mul (sq_nonneg (v : ℝ))]
  rw [← hlaw.lintegral_comp measurable_wienerFourthPower.aemeasurable]
  simp_rw [hscale]
  exact lintegral_const_mul _ measurable_wienerFourthPower

private theorem wiener_exists_fourth_increment_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) :
    ∃ A : ℝ≥0, ∀ s t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (|X t ω - X s ω| ^ 4) ∂P) ≤
        ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2) := by
  let M := ∫⁻ x, wienerFourthPower x ∂gaussianReal 0 1
  refine ⟨M.toNNReal, fun s t => le_of_eq ?_⟩
  change (∫⁻ ω, wienerFourthPower (X t ω - X s ω) ∂P) = _
  have hincrement := (hX.hasLaw_sub t s).lintegral_comp measurable_wienerFourthPower.aemeasurable
  rw [Pi.sub_def] at hincrement
  rw [hincrement, wiener_gaussian_fourth_moment]
  change ENNReal.ofReal ((dist (t : ℝ) (s : ℝ)) ^ 2) * M =
    ENNReal.ofReal (M.toReal * ((t : ℝ) - (s : ℝ)) ^ 2)
  have hM : M ≠ ∞ := wiener_standard_fourth_moment_lt_top.ne
  rw [Real.dist_eq, sq_abs, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]
  exact mul_comm _ _

private theorem wiener_isBrownianReal_eval_map {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {f : Ω → C(ℝ≥0, ℝ)} (hf : Measurable f)
    (h : IsPreBrownianReal (fun t ω => f ω t) (P : Measure Ω)) :
    IsBrownianReal (fun t g => g t) (P.map f : Measure C(ℝ≥0, ℝ)) where
  hasLaw I := by
    have hEval : Measurable (fun (g : C(ℝ≥0, ℝ)) => I.restrict (fun t => g t)) :=
      .of_eval fun i : I => ContinuousMap.measurable_eval (i : ℝ≥0)
    refine ⟨hEval.aemeasurable, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hEval hf]
    exact (h.hasLaw I).map_eq
  cont := Eventually.of_forall fun g => g.continuous

private theorem wiener_exists_isBrownianReal_eval :
    ∃ W : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)) := by
  obtain ⟨P, hP⟩ := wiener_exists_coordinate_law
  obtain ⟨A, hA⟩ := wiener_exists_fourth_increment_bound hP
  obtain ⟨f, hf, heval⟩ :=
    exists_glued_window_modification (P : Measure (ℝ≥0 → ℝ)) (fun t x => x t)
      (fun t => measurable_pi_apply t) A hA
  exact ⟨P.map f, wiener_isBrownianReal_eval_map P hf (hP.congr fun t => (heval t).symm)⟩

private theorem wiener_fieldMarginal_eq {W V : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsPreBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    (hV : IsPreBrownianReal (fun t f => f t) (V : Measure C(ℝ≥0, ℝ)))
    {m : ℕ} (a : Fin m → ℝ≥0) :
    FieldProbability.fieldMarginal a W = FieldProbability.fieldMarginal a V := by
  classical
  let I := Finset.univ.image a
  let site (i : Fin m) : I := ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let read (v : I → ℝ) (i : Fin m) := v (site i)
  let eval (f : C(ℝ≥0, ℝ)) := I.restrict (fun t => f t)
  have hRead : Measurable read := .of_eval fun i => measurable_pi_apply (site i)
  have hEval : Measurable eval := .of_eval fun i : I => ContinuousMap.measurable_eval (i : ℝ≥0)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [FieldProbability.toMeasure_fieldMarginal]
  change (W : Measure C(ℝ≥0, ℝ)).map (read ∘ eval) =
    (V : Measure C(ℝ≥0, ℝ)).map (read ∘ eval)
  rw [← Measure.map_map hRead hEval, ← Measure.map_map hRead hEval,
    (hW.hasLaw I).map_eq, (hV.hasLaw I).map_eq]

/-- There is a unique probability on the continuous half-line paths
under which evaluation is standard Brownian motion. -/
theorem existsUnique_isBrownianReal_eval :
    ∃! W : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)) := by
  obtain ⟨W, hW⟩ := wiener_exists_isBrownianReal_eval
  refine ⟨W, hW, fun V hV => ?_⟩
  apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
  intro m a
  exact wiener_fieldMarginal_eq hV.toIsPreBrownianReal hW.toIsPreBrownianReal
    (fun i => (a i : ℝ≥0))

end KPZDirectedLandscape.Brownian
