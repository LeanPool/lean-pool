/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRoute
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxCenter
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryMean

/-!
# The accounting lemma

Source: Part V, Lemma 7.2. For all vertex paths `π` in `z + [-3K, 3K]²` (scaled `(A,B)` coordinates)
between a
vertex occurrence `a` on a grid road `W` and a vertex occurrence `a'` on a grid road `W'` (any
labels; the roads may
coincide), and for reference centers `x₀` on `W`, `y₀` on `W'` (occurrence coordinates whose nominal
levels are within
`3` of those of `a`, `a'`, Part V, Section 7.2), the center cost of Part V, (7.2) is
`H(π) = C_W(x₀,a) + Q_n(π) + ψ_W(a) - ψ_{W'}(a') + C_{W'}(a',y₀)` (`correctedCost`, `walkExcess`,
`gaugeAt` with the
physical weights `x.1` paying for `π`). Then, simultaneously for all of them,
`(H(π)/β)⁻ ≤ Y_z + U_{z,W} + U_{z,W'} + C_S`, with `Y_z = accessField`, `U_{z,W} = wallBound`. The
statement is for
almost every world `x` under the world law (one null set for all paths and endpoint data): the proof
fixes the central inputs
in the product integral and uses the competing walk (perimeter, `W` forward to `a`, `π`, `W'`
forward from `a'`,
perimeter) for `T_z`, so that `F_z ≤ H/β + U_{z,W} + U_{z,W'} + C_S` (Part V, Section 7.2), then
rearranges.
Deviation from the source: the reference centers are any occurrence coordinates within nominal
distance `3` of the
cuts (the source's two kinds of centers, Part V, Section 7.2, are special cases; the proof only uses
this distance, via
Part V, (4.8)). Size constraints and `r₀` as in `collection`. Uses `periodSlope_mean`,
`gauge_interpolation`, `costBounds`, `markedGauge_mean`, `potential_integrable`,
`crossingVertex_spec`, `networkComparison`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Negative-part accounting of the cost of paths between endpoint roads (Lemma 7.2). Uniform over
the initial
direction neighborhoods (Part V, Section 7.1): `δ₀`, `r₀₀` and `C_S` precede the geometry. -/
theorem accounting
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ ap : AccessParams, 4 < ap.m → ap.H
    = 4 * (ap.m + 2) →
      20 * (ap.H + r₀ + 10) < ap.K → ap.rObs = 4 * ap.K + 2 * r₀ + 10 → Even ap.S →
      100 * (ap.rObs + r₀) < ap.S →
      ∃ C : ℝ, ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ z : ℤ × ℤ,
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
            ∀ (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
              (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) x).val.1 a)
                ((copyWalk π (gridRoad g n 0 ℓ') x).val.1 a')),
              (∀ v ∈ γ.support, ∀ i : Fin 2,
                |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (ap.K : ℝ)) →
              |(copyWalk π (gridRoad g n 0 ℓ) x).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) x).val.2
                  a| ≤
              3 →
              |(copyWalk π (gridRoad g n 0 ℓ') x).val.2 y₀ - (copyWalk π
                  (gridRoad g n 0 ℓ') x).val.2
              a'| ≤ 3 →
              max (-((correctedCost π (gridRoad g n 0 ℓ) x x₀ (a : ℝ) + walkExcess f.h n x.1 γ +
                  gaugeAt π (gridRoad g n 0 ℓ) x (a : ℝ) - gaugeAt π (gridRoad g n 0 ℓ') x (a' : ℝ)
                  +
                  correctedCost π (gridRoad g n 0 ℓ') x (a' : ℝ) y₀) / π.value)) 0 ≤
                accessField π ap.S ap.rObs z x + wallBound π ap.S ap.rObs z ℓ x +
                  wallBound π ap.S ap.rObs z ℓ' x + C := by
  exact AccountingAux.accounting_of_parts AccountingAux.route_bound AccountingAux.centerCost_local
    AccountingAux.entryExit_local AccountingAux.entryExit_mean P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
