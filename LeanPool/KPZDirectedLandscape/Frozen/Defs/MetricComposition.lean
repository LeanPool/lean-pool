/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.Field
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- Almost-sure metric composition, with a finite supremum and one event for all arguments
(landscape.tex lines 182–184). -/
def metric_composition (μ : FieldLaw) : Prop :=
  ∀ᵐ K ∂(μ : Measure Field), ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
    IsLUB (range fun z => fieldAt K s u hsu x z + fieldAt K u t hut z y)
      (fieldAt K s t (hsu.trans hut) x y)

end KPZDirectedLandscape

end
