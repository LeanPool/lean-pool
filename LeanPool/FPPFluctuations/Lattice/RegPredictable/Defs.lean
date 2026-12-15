/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPaths
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost

/-! The fresh-edge variance test and the corresponding count on a selected walk. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- The box of fresh edges for the variance test at (i,y). -/
@[expose] def regVarianceEdges (i y : ℤ) (b : ℕ) : Set (Edge 1) :=
  {e | ∀ z ∈ (e : Sym2 (Vertex 1)),
    i < z.1 ∧ z.1 < i + (b : ℤ) ∧ |z.2 0 - y| ≤ 10 * (b : ℤ)}

/-- Centered threshold indicator of a single edge. -/
@[expose] noncomputable def regCenteredWeight (F : Measure ℝ≥0) (v : ℝ≥0)
    (e : Edge 1) (ω : Config 1) : ℝ :=
  (Set.Ici v).indicator (fun _ => (1 : ℝ)) (ω e) - F.real (Set.Ici v)

/-- The weighted sum of fresh edge variables V_i. The set in each inner sum is finite. -/
@[expose] noncomputable def regVarianceTest (F : Measure ℝ≥0) (P : Measure (Config 1))
    (μ : PtNorm 1) (η t : ℝ) (v : ℝ≥0) (n b : ℕ)
    (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)) (i : ℤ) (ω : Config 1) : ℝ :=
  ∑ y ∈ regHeights μ η n t i, regPosterior P γ i y ω *
    ∑' e : Edge 1, (regVarianceEdges i y b).indicator
      (fun e => regCenteredWeight F v e ω) e

/-- Heavy darts of the chosen simple walk in the fresh box. -/
@[expose] noncomputable def regHeavyIn {u v : Vertex 1} (a : ℝ≥0) (i y : ℤ) (b : ℕ)
    (ω : Config 1) (p : (latticeGraph 1).Walk u v) : ℕ := by
  classical
  exact (p.darts.filter (fun d => decide ((⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ regVarianceEdges i y b ∧
    a ≤ ω ⟨d.edge, d.edge_mem⟩))).length

end FPPLattice
