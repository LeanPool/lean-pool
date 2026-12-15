/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.HasLaw
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Config

/-!
# Independent identically distributed weights.

Frozen statement-surface definition. Source: AH-tex 372-385 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- The weights are independent with common law `F`. -/
def IsIIDWeights (P : Measure Config) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge) (ω : Config) => ω e) P ∧ ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P

end AhlbergHoffman
