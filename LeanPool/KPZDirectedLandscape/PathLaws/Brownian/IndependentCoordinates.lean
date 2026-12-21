/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsExistence
public import Mathlib.Probability.Independence.InfinitePi

/-! # Independent two-sided Brownian coordinates

The countable product of a standard two-sided Brownian path law gives independent
continuous-path coordinates, each with the same standard Brownian law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

/-- The auxiliary-law construction in the Brownian input step of H `thm:ocy`:
a countable product carries independent standard two-sided Brownian paths. -/
theorem exists_independent_two_sided_brownian_coordinates_aux :
    ∃ Q : Measure (ℕ → C(ℝ, ℝ)),
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      ∀ n : ℕ,
        PathLaws.IsTwoSidedBrownianReal
          (fun b : ℕ → C(ℝ, ℝ) => b n) Q := by
  -- Choose the accepted standard two-sided continuous-path law.
  obtain ⟨μ, ⟨hμ, hBrownian⟩, _⟩ :=
    existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure μ := hμ
  let Q : Measure (ℕ → C(ℝ, ℝ)) := Measure.infinitePi (fun _ : ℕ => μ)
  have hQ : IsProbabilityMeasure Q := inferInstance
  -- Product coordinates are independent and have marginal law μ.
  have hIndep : iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q :=
    iIndepFun_infinitePi (X := fun _ : ℕ => id) (fun _ => measurable_id)
  have hMarginal (n : ℕ) :
      MeasurePreserving (fun b : ℕ → C(ℝ, ℝ) => b n) Q μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n
  -- Transfer the accepted Brownian characterization along each marginal law.
  have hCoordinate (n : ℕ) :
      IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q := by
    have hLaw : IdentDistrib id (fun b : ℕ → C(ℝ, ℝ) => b n) μ Q :=
      ⟨aemeasurable_id, (hMarginal n).measurable.aemeasurable, by
        rw [Measure.map_id, (hMarginal n).map_eq]⟩
    exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider Q _).mpr
      (brownian_drift_of_identDistrib hBrownian hLaw)
  exact ⟨Q, hQ, hIndep, hCoordinate⟩

end PathLaws
