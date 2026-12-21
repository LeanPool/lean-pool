/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.OneSided

/-! # Drifted laws existence -/

@[expose] public section

/-! # Existence of drifted two-sided Brownian laws

The independent half-line construction supplies H `thm:ocy`'s Brownian inputs.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- There is exactly one pinned path law of each positive diffusivity and
drift. This is existence and uniqueness before any canonical law is named;
H `def:2BMcmu` specifies this law, and the Brownian input-law construction
in H `thm:ocy` supplies `d > 0`. -/
theorem existsUnique_two_sided_brownian_with_drift_law_provider
    (d m : ℝ) (hd : 0 < d) :
    ∃! P : Measure C(ℝ, ℝ),
      IsProbabilityMeasure P ∧ is_two_sided_brownian_with_drift id P d m := by
  -- Take two independent copies of the continuous one-sided coordinate law.
  obtain ⟨W, hW, _⟩ := existsUnique_isBrownianReal_eval
  let μ : Measure C(ℝ≥0, ℝ) := W
  let P := μ.prod μ
  have hp : IsBrownianReal (fun t (z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => z.1 t) P := by
    refine ⟨⟨fun I => (hW.hasLaw I).comp measurePreserving_fst.hasLaw⟩,
      Filter.Eventually.of_forall fun z => z.1.continuous⟩
  have hn : IsBrownianReal (fun t (z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => z.2 t) P := by
    refine ⟨⟨fun I => (hW.hasLaw I).comp measurePreserving_snd.hasLaw⟩,
      Filter.Eventually.of_forall fun z => z.2.continuous⟩
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  -- Glue the halves at zero to obtain a standard two-sided Brownian motion.
  let G : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ, ℝ) :=
    fun z => glueBrownianHalves z.1 z.2
  have hG : IsTwoSidedBrownianReal G P :=
    isTwoSidedBrownianReal_glue_provider P Prod.fst Prod.snd hp hn hi
  have hm := hG.aemeasurable_and_zero_provider.1
  have hid : IdentDistrib G id P (P.map G) :=
    ⟨hm, aemeasurable_id, by rw [Measure.map_id]⟩
  -- Transfer to the continuous-path law, then apply the affine-law construction.
  have hstd := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P G).mp hG
  have hnew := brownian_drift_of_identDistrib hstd hid
  have h₀ := (isTwoSidedBrownianReal_iff_drift_one_zero_provider (P.map G) id).mpr hnew
  exact existsUnique_drifted_law_of_standard_law (P.map G) h₀ d m hd

end PathLaws
