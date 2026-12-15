/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Statements.IsRay

/-!
# Bigeodesics.

Frozen statement-surface definition. Source: AH-tex 266-268 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- A bigeodesic: a bi-infinite nearest-neighbour path each of whose finite segments is a
geodesic, i.e. every forward shift of it is a semi-infinite geodesic. -/
def IsBigeodesic (ω : Config) (g : ℤ → ℤ × ℤ) : Prop :=
  ∀ i : ℤ, IsRay ω (fun k : ℕ => g (i + k))

end AhlbergHoffman
