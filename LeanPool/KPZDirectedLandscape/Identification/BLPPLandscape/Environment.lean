/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.UnitField
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport
import Mathlib.Probability.Independence.InfinitePi

/-! # The law of a Brownian row environment

A family `W : ℤ → Ω → C(ℝ, ℝ)` of independent two-sided Brownian motions induces a law on
the canonical environment space `ℤ → C(ℝ, ℝ)` whose coordinates are again independent
two-sided Brownian motions. This is the form in which the DOV package states the Airy-sheet
limit (DOV Theorem 8.3). -/

public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL

namespace KPZIdentification.BLPPLandscape

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (W : ℤ → Ω → C(ℝ, ℝ))

omit [IsProbabilityMeasure μ] in
/-- The environment map is almost everywhere measurable. -/
theorem aemeasurable_environmentOf (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) :
    AEMeasurable (environmentOf W) μ :=
  AEMeasurable.of_eval fun j => (hW j).aemeasurable_and_zero_provider.1

/-- The law of the environment as a probability measure. -/
@[expose] noncomputable def environmentLaw (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) :
    ProbabilityMeasure SheetBrownianEnvironment :=
  ⟨μ.map (environmentOf W), (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_environmentOf μ W hW)).2 inferInstance⟩

/-- Coordinates of the environment law have the law of the original rows. -/
theorem environmentLaw_map_eval (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (j : ℤ) :
    (environmentLaw μ W hW).toMeasure.map (fun B : SheetBrownianEnvironment => B j) =
      μ.map (W j) := by
  change (μ.map (environmentOf W)).map _ = _
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
    (aemeasurable_environmentOf μ W hW)]
  rfl

/-- The coordinates of the environment law are two-sided Brownian motions. -/
theorem environmentLaw_brownian (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (j : ℤ) :
    IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
      (environmentLaw μ W hW).toMeasure := by
  apply (hW j).of_identDistrib
  refine ⟨(hW j).aemeasurable_and_zero_provider.1,
    (measurable_pi_apply j).aemeasurable, ?_⟩
  exact (environmentLaw_map_eval μ W hW j).symm

/-- The coordinates of the environment law are independent. -/
theorem environmentLaw_iIndepFun (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) :
    iIndepFun (fun j (B : SheetBrownianEnvironment) => B j)
      (environmentLaw μ W hW).toMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => measurable_pi_apply j)]
  have hprod := hind.map_fun_eq_infinitePi_map₀ (aemeasurable_environmentOf μ W hW)
  simp only [environmentLaw_map_eval]
  change (μ.map (environmentOf W)).map (fun B j => B j) = _
  rw [Measure.map_id' (μ := μ.map (environmentOf W))]
  exact hprod

end KPZIdentification.BLPPLandscape

end
