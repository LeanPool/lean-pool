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
import all LeanPool.KPZDirectedLandscape.Brownian.Wiener.GaussianMoment
import LeanPool.KPZDirectedLandscape.Brownian.Modification.Glue
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt

/-! The standard one-sided Wiener probability on continuous real paths. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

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
