/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import all LeanPool.KPZDirectedLandscape.Brownian.Glue.Halves
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.GridLaw
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt

/-! Existence and uniqueness of the two-sided Brownian law for every diffusion and drift. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

private noncomputable def driftPath (m : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => m * t, continuous_const.mul continuous_id⟩

private theorem dirac_drift_is_two_sided_brownian (m : ℝ) :
    is_two_sided_brownian 0 m (⟨Measure.dirac (driftPath m), inferInstance⟩ : PathLaw) := by
  let f := driftPath m
  have hm (s t : ℝ) : Measurable (fun g : C(ℝ, ℝ) => g t - g s) :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_dirac_iff ((ContinuousMap.measurable_eval (0 : ℝ))
      (measurableSet_singleton (0 : ℝ)))).2 (mul_zero m)
  · intro s t _
    change (Measure.dirac f).map (fun g => g t - g s) = _
    rw [Measure.map_dirac' (hm s t), zero_mul, gaussianReal_zero_var]
    exact congrArg Measure.dirac (mul_sub m t s).symm
  · intro k s t _ _
    change iIndepFun (fun i (g : C(ℝ, ℝ)) => g (t i) - g (s i)) (Measure.dirac f)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    have hmeas (i : Fin k) (hi : i ∈ S) :
        MeasurableSet ((fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i) :=
      hm (s i) (t i) (hA i hi)
    have hInter := S.measurableSet_biInter hmeas
    rw [Measure.dirac_apply' _ hInter]
    by_cases h : ∀ i ∈ S, f (t i) - f (s i) ∈ A i
    · have hmem : f ∈ ⋂ i ∈ S, (fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i := by
        simpa only [mem_iInter, mem_preimage] using h
      rw [indicator_of_mem hmem]
      symm
      apply Finset.prod_eq_one
      intro i hi
      exact Measure.dirac_apply_of_mem (h i hi)
    · push Not at h
      obtain ⟨i, hi, hnot⟩ := h
      have hmem : f ∉ ⋂ i ∈ S, (fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i :=
        fun hf => hnot (mem_iInter.1 (mem_iInter.1 hf i) hi)
      rw [indicator_of_notMem hmem, Finset.prod_eq_zero hi]
      have hpre : f ∉ (fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i := hnot
      rw [Measure.dirac_apply' _ (hmeas i hi), indicator_of_notMem hpre]

private theorem brownian_fieldMarginal_eq {d : ℝ≥0} {m : ℝ} {W V : PathLaw}
    (hW : is_two_sided_brownian d m W) (hV : is_two_sided_brownian d m V)
    {k : ℕ} (a : Fin k → ℝ) :
    FieldProbability.fieldMarginal a W = FieldProbability.fieldMarginal a V := by
  classical
  let J := Finset.univ.image a
  let site (i : Fin k) : J := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  let read (w : J → ℝ) (i : Fin k) := w (site i)
  let eval (f : C(ℝ, ℝ)) (x : J) := f x
  have hRead : Measurable read := .of_eval fun i => measurable_pi_apply (site i)
  have hEval : Measurable eval := .of_eval fun x : J => ContinuousMap.measurable_eval (x : ℝ)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [FieldProbability.toMeasure_fieldMarginal]
  change (W : Measure C(ℝ, ℝ)).map (read ∘ eval) = (V : Measure C(ℝ, ℝ)).map (read ∘ eval)
  rw [← Measure.map_map hRead hEval, ← Measure.map_map hRead hEval,
    (is_two_sided_brownian_iff_gridLaw d m W).1 hW J,
    (is_two_sided_brownian_iff_gridLaw d m V).1 hV J]

theorem existsUnique_is_two_sided_brownian (d : ℝ≥0) (m : ℝ) :
    ∃! W : PathLaw, is_two_sided_brownian d m W := by
  have hex : ∃ W : PathLaw, is_two_sided_brownian d m W := by
    rcases eq_or_lt_of_le (show 0 ≤ d from zero_le) with hd | hd
    · subst d
      exact ⟨_, dirac_drift_is_two_sided_brownian m⟩
    · exact exists_glued_brownian_law d hd m
  obtain ⟨W, hW⟩ := hex
  refine ⟨W, hW, fun V hV => ?_⟩
  apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
  intro k a
  exact brownian_fieldMarginal_eq hV hW (fun i => (a i : ℝ))

/-- The continuous Brownian probability selected from the proved unique law. -/
@[expose] noncomputable def brownianLaw (d : ℝ≥0) (m : ℝ) : PathLaw :=
  Classical.choose (existsUnique_is_two_sided_brownian d m).exists

theorem is_two_sided_brownian_brownianLaw (d : ℝ≥0) (m : ℝ) :
    is_two_sided_brownian d m (brownianLaw d m) :=
  Classical.choose_spec (existsUnique_is_two_sided_brownian d m).exists

theorem eq_brownianLaw_of_is_two_sided_brownian {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) :
    W = brownianLaw d m :=
  (existsUnique_is_two_sided_brownian d m).unique hW (is_two_sided_brownian_brownianLaw d m)

end KPZDirectedLandscape.Brownian
