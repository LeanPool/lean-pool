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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkGeometryAuxMain

/-!
# Geometry of the primary chain

Source: Part V, Section 9.1 (strip `|ξ₂| < 3s/5` for every traveled bond; "the all-pairs drawdown
bound on the crossing and the narrow
abscissa windows on the two walls bound the drawdown of either complete path in `ξ₁` by `O(s)`") and
Part V, Section 9.5 ("Both paths stay in
`|ξ₂| ≤ C_b s` ... Hence every backward displacement in their concatenation is at most `C_b s`,
including one across different portions.
The primary crossings satisfy the same bound by Section 9.1"). For `L ≥ L₀` there is `C_b ≥ 1`
(indexed by `b`, uniform before `s`) such that for a
phase `a σ`, `n` large and divisible, almost surely, for every block `m`, the primary chain `w =
primaryBlockWalk π L φ m x` satisfies, with
`(ξ₁, ξ₂) = abCoord g (position / n)`:
(a) `|ξ₂| ≤ C_b s` at every point `w.pos y`, `0 ≤ y ≤ len`; (b) every backward displacement is at
most `C_b s`: `ξ₁(y₁) ≤ ξ₁(y₂) + C_b s`
for `y₁ ≤ y₂`; (c) the end points: `|ξ₁(start) - t_m| ≤ C_b s` and `|ξ₁(end) - t_{m+1}| ≤ C_b s`
(`c_{t_m}` is within `6r` of the nominal
intersection, Part V, Section 9.1).
Proof: each column walk (portion of `G`, or wall portions plus an admissible crossing) is in the
band `|ξ₂| < 3s/5` with `O(s)` drawdown
(Part V, Section 9.1: the crossing's band and the `b_back = s/20` drawdown, the walls within `2r`,
the `G` portions within `2r`); the nominal order of the column walks
(the nodes `c_j` at `ξ₁ = j ± 6r`) bounds backward displacements across different portions. Needs
the tracking of the roads
and `crossingMinimizer_spec`. Uses: `crossingMinimizer_spec`, `primaryNode_spec`.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The primary chain stays in the band, has backward displacement at most `C_b s` and ends at the
selected nominal levels (Part V, Sections 9.1 and 9.5).
-/
theorem primaryBlockWalk_geometry
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ m : ℤ, ∀ w : AnyWalk,
            primaryBlockWalk π L ((a : ℝ) * rowSpacing g) m x = some w →
            (∀ y ∈ Icc (0 : ℝ) (w.length : ℝ), |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤
              C_b * (g.s : ℝ)) ∧
            (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (w.length : ℝ) →
              abCoord g ((1 / (n : ℝ)) • w.pos y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + C_b
                * (g.s : ℝ)) ∧
            |abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 - (selectedEnd π L ((a : ℝ) * rowSpacing g) m x
              : ℝ)| ≤ C_b * (g.s : ℝ) ∧
            |abCoord g ((1 / (n : ℝ)) • w.pos (w.length : ℝ)) 0 - (selectedEnd π L ((a : ℝ) *
              rowSpacing g) (m + 1) x : ℝ)| ≤ C_b * (g.s : ℝ) := by
  exact PrimaryBlockWalkGeometryAux.primaryBlockWalk_geometry_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
