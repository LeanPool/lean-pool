/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.HermitianMetricPseudodifferentialAdjoint

/-!
# Exact native adjoints in the original chart with swapped cutoffs

Public module ID: M0813.

The weighted local construction gives the exact metric adjoint as a single
piece in the original chart, with the original input and output cutoffs exchanged.
It retains the complete amplitude-reduced symbol and every lower-order term.
A common plateau supports the local formal adjoint, and the original density
and Gram weights give its global integral adjunction. Uniqueness identifies
this piece with the originally specified native metric adjoint.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate SchwartzMap Matrix.Norms.Elementwise


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  {F : M → Type*}
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]

variable [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT2 : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MeasurableSpace M] [hBorel : BorelSpace M]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]
  {μ : Measure M} [hμ : IsSmoothPositiveMeasure (n := n) μ]

include hM hT2 hSC hC hBorel hE hF hμ

variable (h : SmoothHermitianMetric (n := n) (r := r) E)
  (k : SmoothHermitianMetric (n := n) (r := q) F)

-- Normalize the local Gram weights and adjoint while retaining the chart and cutoffs.
/-- The full metric adjoint of a native piece retains its chart and swaps its cutoffs. -/
theorem PseudodifferentialPiece.exists_exact_metricFormalAdjoint_piece {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := r) (q := q) E F m) :
    let Q : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ m :=
      ⟨L.toLinearMap, L.isPseudodifferentialOperator m⟩
    ∃ T : PseudodifferentialPiece (n := n) (r := q) (q := r) F E m,
      T.chart = L.chart ∧ T.input.cutoff = L.output.cutoff ∧
        T.output.cutoff = L.input.cutoff ∧
          T.toLinearMap = (Q.metricFormalAdjoint h k).toLinearMap := by
  intro Q
  obtain ⟨T, hchart, hin, hout, hT, _⟩ := L.exists_metricFormalAdjoint_swapped_piece h k (μ := μ)
  exact ⟨T, hchart, hin, hout,
    hT.unique (Q.isMetricFormalAdjoint_metricFormalAdjoint h k)⟩

end AtiyahSinger
