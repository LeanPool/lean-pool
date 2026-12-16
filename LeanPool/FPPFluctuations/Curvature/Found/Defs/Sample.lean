/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import Mathlib.Tactic.NormNum

/-! Primary, secondary and auxiliary weights for the response problem. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance

/-- The three kinds of edge weights of the response problem: primary weights (law `F`),
secondary uniform `[1,2]` tie-breaking weights (pl:314), auxiliary weights filling the vacancies of
modified layers (law `F`, pl:3379). -/
inductive WeightKind
  | primary
  | secondary
  | auxiliary
  deriving DecidableEq

/-- A coordinate of the response sample: a kind and an edge of `ℤ²`. -/
abbrev RCoord : Type := WeightKind × Edge 1

/-- The response sample: one weight per coordinate. -/
abbrev RSample : Type := RCoord → ℝ≥0

/-- The uniform law on `[1, 2]`, as a law on `ℝ≥0`. -/
noncomputable def secondaryLaw : Measure ℝ≥0 :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).map Real.toNNReal

instance : IsProbabilityMeasure secondaryLaw := by
  refine ⟨?_⟩
  rw [secondaryLaw, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- The law of a coordinate of kind `k`. -/
noncomputable def coordLaw (F : Measure ℝ≥0) : WeightKind → Measure ℝ≥0
  | .primary => F
  | .secondary => secondaryLaw
  | .auxiliary => F

instance (F : Measure ℝ≥0) [IsProbabilityMeasure F] (k : WeightKind) :
    IsProbabilityMeasure (coordLaw F k) := by
  cases k <;> unfold coordLaw <;> infer_instance

/-- The law of the response sample: independent coordinates. -/
noncomputable def sampleLaw (F : Measure ℝ≥0) : Measure RSample :=
  Measure.infinitePi fun c : RCoord => coordLaw F c.1

/-- The primary field. -/
def primaryField (ω : RSample) : Config 1 := fun e => ω (.primary, e)

/-- The secondary field. -/
def secondaryField (ω : RSample) : Config 1 := fun e => ω (.secondary, e)

/-- The auxiliary field. -/
def auxField (ω : RSample) : Config 1 := fun e => ω (.auxiliary, e)

/-- The law of a secondary field. -/
noncomputable def secondaryFieldLaw : Measure (Config 1) :=
  Measure.infinitePi fun _ : Edge 1 => secondaryLaw

/-- Two independent samples: `false` is the problem's sample, `true` the reference sample
(pl:3531). -/
abbrev PairSample : Type := Bool × RCoord → ℝ≥0

/-- The law of two independent samples. -/
noncomputable def pairLaw (F : Measure ℝ≥0) : Measure PairSample :=
  Measure.infinitePi fun c : Bool × RCoord => coordLaw F c.2.1

/-- One of the two samples. -/
def sampleOf (b : Bool) (x : PairSample) : RSample := fun c => x (b, c)

/-- Translation of edges by a vertex. -/
def edgeShift (a : Vertex 1) : Edge 1 ≃ Edge 1 :=
  (CurvatureVariance.Infra.Percolation.latticeShift a).mapEdgeSet

/-- Translation of coordinates, kind by kind. -/
def coordShift (a : Vertex 1) : RCoord ≃ RCoord :=
  Equiv.prodCongr (Equiv.refl _) (edgeShift a)

theorem measurable_primaryField : Measurable primaryField := by
  exact Measurable.of_eval fun e => measurable_pi_apply (WeightKind.primary, e)

theorem measurable_secondaryField : Measurable secondaryField := by
  exact Measurable.of_eval fun e => measurable_pi_apply (WeightKind.secondary, e)

theorem measurable_auxField : Measurable auxField := by
  exact Measurable.of_eval fun e => measurable_pi_apply (WeightKind.auxiliary, e)

theorem measurable_sampleOf (b : Bool) : Measurable (sampleOf b) := by
  exact Measurable.of_eval fun c => measurable_pi_apply (b, c)

end FPPCurvature
