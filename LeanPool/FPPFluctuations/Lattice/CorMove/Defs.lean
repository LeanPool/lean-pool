/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! The winning family of an explored corridor edge and its copy destination. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Edge tag identifying the first family by the strict arrival comparison at its endpoints. -/
noncomputable def corFirstFamilyEdge (k N : ℤ) (S T : Finset ℤ) (G H : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (e : Edge 1) : Bool := by
  classical
  exact decide (∃ x ∈ (e : Sym2 (Vertex 1)),
    corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x ∧
    ∀ y ∈ (e : Sym2 (Vertex 1)),
      corArrivalMin k N (↑S) (↑T) G H c ω x ≤ corArrivalMin k N (↑S) (↑T) G H c ω y)

/-- Destination edge under a transverse shift of size `σ` when the tag is active. -/
noncomputable def corShiftDest (k σ : ℤ) (a : Bool) (e : Edge 1) : Edge 1 :=
  if a then (CurvatureVariance.Infra.Percolation.latticeShift (corVtx k 0 σ)).mapEdgeSet e else e

end FPPLattice
