/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The metric interface

The five predicates `MISinglePair`, `MIAllPairsLower`, `MIMean`, `MILength` and `MIBoundaryMean`
below record the metric estimates used in the proof of strict convexity.

They are proved for probability laws `P`, `F` with `IsIIDWeights P F`, `1 < p`, `p ≤ 2`, a finite
`p`-moment, `F {weightEssInf F} < 1/2`, and `IsShapeNorm P μ` for the norm being used. The last
premise identifies the already constructed shape norm; no regularity or strict convexity is
required. The predicates themselves contain conclusions only, with `P`, `F`, `p`, and `μ` as the
indicated object parameters.

Metric-graph paths are finite concatenations of closed edge subsegments.
Their costs charge each subsegment its fraction of the edge weight. Taking
the infimum includes direct trips between two points on the same edge, and
permits repeated edges and zero weights. Points are geometric positions, so
the endpoint common to several edges is a single point.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-! ## Basic quantities -/

/-- The `ℓ¹` length on the plane. -/
def planeL1 (x : Plane) : ℝ := |x 0| + |x 1|

/-- Lattice `ℓ¹` length, using the fixed coordinate inclusion. -/
def latticeL1 (z : ℤ × ℤ) : ℝ := planeL1 (toPlane z)

/-- `γ₀ = (p-1)/8`. -/
def gamma0 (p : ℝ) : ℝ := (p - 1) / 8

/-- `χ₁ = 1-(p-1)/8`. -/
def chi1 (p : ℝ) : ℝ := 1 - (p - 1) / 8

/-- `χ = 8/(7+p) = 1/(1+γ₀)` on the range `1 < p ≤ 2`. -/
def chi (p : ℝ) : ℝ := 8 / (7 + p)

/-- The one-edge mean `m₁`. -/
def meanWeight (F : Measure ℝ≥0) : ℝ := ∫ t, (t : ℝ) ∂F

/-- `g(z) = E T(0,z)`. -/
def meanPassageTime (P : Measure Config) (z : ℤ × ℤ) : ℝ :=
  ∫ ω, (passageTime ω 0 z : ℝ) ∂P

/-- `μ_max = max(μ(e₁), μ(e₂))`. -/
def muMax (μ : PlaneNorm) : ℝ :=
  max (μ.val (toPlane (1, 0))) (μ.val (toPlane (0, 1)))

/-- The geometric realization of the nearest-neighbour square lattice.
The subtype identifies all descriptions of a vertex. -/
def MetricGraphPoint : Type :=
  {x : Plane // ∃ u v : ℤ × ℤ, grid.Adj u v ∧ x ∈ segment ℝ (toPlane u) (toPlane v)}

/-- One traversal of a subsegment of an oriented edge, including either endpoint
(fractions of edge weights). -/
structure MetricGraphStep (x y : MetricGraphPoint) where
  /-- First lattice endpoint of the edge on which the step lies. -/
  startVertex : ℤ × ℤ
  /-- Second lattice endpoint of the edge on which the step lies. -/
  endVertex : ℤ × ℤ
  adjacent : grid.Adj startVertex endVertex
  /-- Affine coordinate of the initial point along the oriented edge. -/
  startFraction : unitInterval
  /-- Affine coordinate of the terminal point along the oriented edge. -/
  endFraction : unitInterval
  start_eq : x.val =
    (1 - (startFraction : ℝ)) • toPlane startVertex +
      (startFraction : ℝ) • toPlane endVertex
  end_eq : y.val =
    (1 - (endFraction : ℝ)) • toPlane startVertex +
      (endFraction : ℝ) • toPlane endVertex

/-- Finite continuous routes in the metric graph, as concatenated edge subsegments.
No self-avoidance or positive-weight condition is imposed. -/
inductive MetricGraphWalk : MetricGraphPoint → MetricGraphPoint → Type
  | nil (x : MetricGraphPoint) : MetricGraphWalk x x
  | cons {x y z : MetricGraphPoint} (step : MetricGraphStep x y)
      (tail : MetricGraphWalk y z) : MetricGraphWalk x z

/-- The fractional weight of one edge traversal. -/
def metricGraphStepCost (ω : Config) {x y : MetricGraphPoint}
    (step : MetricGraphStep x y) : ℝ≥0 :=
  ‖(step.endFraction : ℝ) - (step.startFraction : ℝ)‖₊ *
    ω ⟨s(step.startVertex, step.endVertex), step.adjacent⟩

/-- Route cost, counting every traversed fraction with multiplicity. -/
def metricGraphWalkCost (ω : Config) :
    {x y : MetricGraphPoint} → MetricGraphWalk x y → ℝ≥0
  | _, _, .nil _ => 0
  | _, _, .cons step tail => metricGraphStepCost ω step + metricGraphWalkCost ω tail

/-- Passage time between actual metric-graph points, with fractional edge costs. -/
def metricGraphPassageTime (ω : Config) (x y : MetricGraphPoint) : ℝ≥0 :=
  ⨅ path : MetricGraphWalk x y, metricGraphWalkCost ω path

/-- A point belongs to the closed square `[-r,r]²`. -/
def InMetricGraphBox (r : ℝ) (x : MetricGraphPoint) : Prop :=
  ∀ i : Fin 2, |x.val i| ≤ r

/-- The pair domain of the all-pairs lower bound, retaining all fractional endpoints. -/
def MetricGraphPairs (n : ℕ) (b C₀ : ℝ) : Type :=
  {xy : MetricGraphPoint × MetricGraphPoint //
    InMetricGraphBox ((n : ℝ) ^ b) xy.1 ∧
    InMetricGraphBox ((n : ℝ) ^ b) xy.2 ∧
    planeL1 (xy.2.val - xy.1.val) ≤ C₀ * n}

/-- The maximum nonnegative lower deficit over precisely the prescribed pairs.
Written as a supremum of the values on the closed pair domain. -/
def allPairsLowerDeficit (μ : PlaneNorm) (ω : Config) (n : ℕ) (b C₀ : ℝ) : ℝ :=
  ⨆ xy : MetricGraphPairs n b C₀,
    max (μ.val (xy.val.2.val - xy.val.1.val) -
      (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ)) 0

/-- The maximum deviation over lattice vertices of a closed square.
The boundary-mean statement uses vertices, not fractional points. -/
def boundaryDeviation (μ : PlaneNorm) (ω : Config) (L : ℝ≥0) : ℝ :=
  ⨆ y : {z : ℤ × ℤ // ∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)},
    |(passageTime ω 0 y.val : ℝ) - μ.val (toPlane y.val)|

/-! ## The fixed selected geodesic and its clipping levels -/

/-- Clipped walk cost; `M = ⊤` means no clipping.
Each minimum is finite because every original edge weight is finite. -/
def clippedWalkCost (ω : Config) (M : ℝ≥0∞) {u v : ℤ × ℤ}
    (path : grid.Walk u v) : ℝ :=
  (path.darts.map fun d => (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M).toReal).sum

/-- A fixed total order on finite step sequences, relative to their starting vertex,
by the natural-number encoding of their successive increments.
It does not use the weights or any atomlessness condition. -/
def walkCode {u v : ℤ × ℤ} (path : grid.Walk u v) : ℕ :=
  Encodable.encode (path.darts.map fun d => d.snd - d.fst)

/-- The first self-avoiding minimizer in the fixed step-sequence order.
This relation does not choose a walk or assign one on configurations without a minimizer. -/
def IsSelectedGeodesic (ω : Config) (M : ℝ≥0∞) {u v : ℤ × ℤ}
    (path : grid.Walk u v) : Prop :=
  path.IsPath ∧
    (∀ other : grid.Walk u v, clippedWalkCost ω M path ≤ clippedWalkCost ω M other) ∧
    ∀ other : grid.Walk u v, other.IsPath →
      clippedWalkCost ω M other = clippedWalkCost ω M path → walkCode path ≤ walkCode other

/-- Exactly the clipping levels in `[M₀,∞]`. -/
def ClippingLevel (M₀ : ℝ≥0) : Type := {M : ℝ≥0∞ // (M₀ : ℝ≥0∞) ≤ M}

/-! ## The five unproved MI items -/

/-- **Single-pair tails.** For each fixed `α`, the constants are uniform over all nonzero lattice
displacements. -/
def MISinglePair (P : Measure Config) (μ : PlaneNorm) (p : ℝ) : Prop :=
  ∀ α : ℝ, chi p < α → α < 1 →
    ∃ C c Cα : ℝ, 0 < C ∧ 0 < c ∧ 0 < Cα ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | (passageTime ω 0 z : ℝ) < μ.val (toPlane z) - latticeL1 z ^ α} ≤
        ENNReal.ofReal (C * Real.exp (-c * latticeL1 z ^ (1 / 4 : ℝ))) ∧
      P {ω | (passageTime ω 0 z : ℝ) > μ.val (toPlane z) + latticeL1 z ^ α} ≤
        ENNReal.ofReal (Cα * latticeL1 z ^ (-(p - 1) / 8))

/-- **All-pairs lower deficit.** One event controls all metric-graph pairs simultaneously at each
fixed scale. The expected maximum is explicitly integrable, avoiding the nonintegrable Bochner
  default. -/
def MIAllPairsLower (P : Measure Config) (μ : PlaneNorm) (p : ℝ) : Prop :=
  ∀ b C₀ α : ℝ, 1 ≤ b → 1 ≤ C₀ → chi p < α → α < 1 →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      P {ω | ∃ xy : MetricGraphPairs n b C₀,
        (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
          μ.val (xy.val.2.val - xy.val.1.val) - (n : ℝ) ^ α - 2 * muMax μ} ≤
        ENNReal.ofReal
          (C * (n : ℝ) ^ (4 * b + 4) * Real.exp (-c * (n : ℝ) ^ (α / 8))) ∧
      Integrable (fun ω => allPairsLowerDeficit μ ω n b C₀) P ∧
      (∫ ω, allPairsLowerDeficit μ ω n b C₀ ∂P) ≤ 2 * (n : ℝ) ^ α + 2 * muMax μ

/-- **Mean passage time.** The same constant works for all lattice vectors, including zero. -/
def MIMean (P : Measure Config) (μ : PlaneNorm) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℤ × ℤ,
    0 ≤ meanPassageTime P z - μ.val (toPlane z) ∧
    meanPassageTime P z - μ.val (toPlane z) ≤ C * (1 + latticeL1 z) ^ chi p

/-- **Length of selected geodesics.**
The output contains a measurable version of the selected geodesics, not a premise
that such geodesics have already been constructed. Its selection property is a.e.
for each fixed clipping level, not simultaneously over uncountably many levels.
The same `ε₀` and `M₀` occur in every length and cheap-path clause. -/
def MILength (P : Measure Config) (F : Measure ℝ≥0) (μ : PlaneNorm) (p : ℝ) : Prop :=
  ∃ ε₀ cCheap Ccheap Cℓ cLen Clen : ℝ,
    0 < ε₀ ∧ 0 < cCheap ∧ 0 < Ccheap ∧ 0 < Cℓ ∧ 0 < cLen ∧ 0 < Clen ∧
    ∃ M₀ : ℝ≥0, 1 ≤ M₀ ∧
      ∃ γ : (M : ClippingLevel M₀) → (z : ℤ × ℤ) → Config → grid.Walk 0 z,
        -- The fixed-order selector and discrete measurability: 102,105.
        (∀ (M : ClippingLevel M₀) (z : ℤ × ℤ),
          (∀ path : grid.Walk 0 z, MeasurableSet {ω | γ M z ω = path}) ∧
          ∀ᵐ ω ∂P, IsSelectedGeodesic ω M.val (γ M z ω)) ∧
        -- Uniform clipped mean length: 106.
        (∀ (M : ClippingLevel M₀) (z : ℤ × ℤ),
          ∫⁻ ω, ((γ M z ω).length : ℝ≥0∞) ∂P ≤
            ENNReal.ofReal (Cℓ * (latticeL1 z + 1))) ∧
        -- Unclipped polynomial length tail, K_geo = 4 m₁/ε₀: 107.
        (∀ z : ℤ × ℤ, z ≠ 0 → ∀ m : ℕ,
          (4 * meanWeight F / ε₀) * latticeL1 z ≤ (m : ℝ) →
          P {ω | m ≤ (γ ⟨⊤, le_top⟩ z ω).length} ≤
            ENNReal.ofReal (Clen * latticeL1 z * (m : ℝ) ^ (-p) +
              Clen * Real.exp (-cLen * m))) ∧
        -- For each fixed direction, an almost-sure eventual bound: 108.
        (∀ z : ℤ × ℤ, z ≠ 0 → ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
          ((γ ⟨⊤, le_top⟩ (N • z) ω).length : ℝ) ≤
            (2 * μ.val (toPlane z) / ε₀) * N) ∧
        -- Uniform cheap-path estimate, including every finite V and M = ∞: 82–83.
        ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m → ∀ M : ClippingLevel M₀,
          P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ path : grid.Walk x y,
            path.IsPath ∧ m ≤ path.length ∧
              clippedWalkCost ω M.val path ≤ ε₀ * path.length} ≤
            ENNReal.ofReal (Ccheap * V.card * Real.exp (-cCheap * m))

/-- **Boundary mean.**
`L` ranges over all nonnegative real radii. Integrability is part of the finite
expectation assertion; the limit is precisely the boundary mean divided by `L`. -/
def MIBoundaryMean (P : Measure Config) (μ : PlaneNorm) : Prop :=
  (∀ L : ℝ≥0, Integrable (fun ω => boundaryDeviation μ ω L) P) ∧
    Tendsto (fun L : ℝ≥0 => (∫ ω, boundaryDeviation μ ω L ∂P) / (L : ℝ)) atTop (𝓝 0)

end AhlbergHoffman.Strict
