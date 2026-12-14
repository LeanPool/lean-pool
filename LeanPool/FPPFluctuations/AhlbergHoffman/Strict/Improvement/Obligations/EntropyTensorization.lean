/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EntropyTensorizationAux
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tensorization of entropy for finite products (Part V, Lemma 2.2)

Source: Part V, Section 2 ("For independent coordinates, entropy tensorization says
`Ent(Z) ≤ E ∑_e Ent_e(Z)` ... Induction proves tensorization for finitely many coordinates").
Generic: a finite product
of probability measures on `ℝ` and a bounded measurable `Z` bounded away from zero. `Ent(Z) = E[Z
log Z] - E Z log E Z`,
and `Ent_e` integrates only the coordinate `e` (the other coordinates are kept fixed through
`Function.update`).
Used by `minPath_entropy_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Subadditivity of entropy for finite product measures (Part V, Section 2). -/
theorem entropy_tensorization
    (E : Type) [Fintype E] [DecidableEq E] (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (Z : (E → ℝ) → ℝ) (hZ : Measurable Z) (a b : ℝ) (ha : 0 < a) (hZab : ∀ w, a ≤ Z w ∧ Z w ≤ b) :
    (∫ w, Z w * Real.log (Z w) ∂(Measure.pi ν)) -
        (∫ w, Z w ∂(Measure.pi ν)) * Real.log (∫ w, Z w ∂(Measure.pi ν)) ≤
      ∑ e : E, ∫ w,
        ((∫ y, Z (Function.update w e y) * Real.log (Z (Function.update w e y)) ∂(ν e)) -
          (∫ y, Z (Function.update w e y) ∂(ν e)) *
            Real.log (∫ y, Z (Function.update w e y) ∂(ν e))) ∂(Measure.pi ν) := by
  exact EntropyTensorization.tensorization ν Z
    (EntropyTensorization.BM.of_bounds hZ hZab) a b ha hZab

end AhlbergHoffman.Strict.Improvement
