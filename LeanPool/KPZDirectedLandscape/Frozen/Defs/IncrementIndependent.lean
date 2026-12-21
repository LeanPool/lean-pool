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

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KPZDirectedLandscape

/-- Independence of the two-time spatial slices on disjoint closed intervals
(landscape.tex lines 221–229, 741, and Dauvergne–Zhang Definition 2.1(I)). -/
def increment_independent (μ : FieldLaw) : Prop :=
  ∀ (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i),
    Pairwise (fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j))) →
    iIndepFun (β := fun _ => C(ℝ × ℝ, ℝ))
      (fun i K => K.comp ⟨fun z => ⟨(z.1, s i, z.2, t i), hst i⟩, by fun_prop⟩)
      (μ : Measure Field)

end KPZDirectedLandscape

end
