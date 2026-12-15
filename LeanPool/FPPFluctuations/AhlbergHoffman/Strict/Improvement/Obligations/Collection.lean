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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CollectionAuxMain

/-!
# Expected maximum of the access fields along admissible lists (Part V, Proposition 7.1)

Source: Part V, Section 7.1. For access parameters satisfying the size constraints of Part V,
Section 7.1 (`m > 4`, `H = 4(m+2)`,
`K > 20 (H + r₀ + 10)`, `r_obs = 4K + 2r₀ + 10`, `S` even, `S > 100 (r_obs + r₀)`, with `r₀` the
integer large enough
for the local operations, Part V, Section 7: the statement holds for every `r₀` beyond a geometric
threshold `r₀₀`), a translate
`Λ_c` of `S ℤ²` (in `(A,B)` coordinates, `c ∈ ℤ²`) and a deterministic coordinate square of side `L`
(lower corner `a`,
any real `a`, any `L ≥ 0`): the expected maximum of `∑_{z ∈ Γ} Y_z`, `Y_z = accessField = (-F_z)₊`,
over lists `Γ` of
sites of `Λ_c` in the square with successive increments `≥ 2S` in both coordinates (singletons and
the empty list
included) is at most `C_S (L + 1)`, uniformly in the scale `n` (divisible and large) and the pair
`π`, the translate
and the square. The expectation is the lower integral in `[0, ∞]`; the supremum is over a countable
set of lists.
Proof (Part V, Section 7.1): conditioning on all central observations, `boxCharge_locality`; a
maximizing list is
chosen lexicographically and sites with `Y_z = 0` omitted; `chainBoxExcess_lower` bounds the mean
of the box excesses along a selection determined by the central observations, since
`∑_Γ Y_z = -∑_Γ F_z` and `E ∑_Γ F_z = β⁻¹ E ∑_Γ boxExcess_z` (tower property for `condMean` over
`I_Λ`: the world law is
preserved by `mergeWorld`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Uniform finite-volume collection bound (Proposition 7.1). Uniform over the initial direction
neighborhoods
(Part V, Section 7 and Proposition 7.1): `δ₀`, `r₀₀` and `C_S` precede the geometry. -/
theorem collection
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
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
              (_ : l.Pairwise (fun u v => 2 * (ap.S : ℤ) ≤ v.1 - u.1 ∧ 2 * (ap.S : ℤ) ≤ v.2 - u.2) ∧
                ∀ z ∈ l, (ap.S : ℤ) ∣ z.1 - c.1 ∧ (ap.S : ℤ) ∣ z.2 - c.2 ∧
                  a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L),
              (l.map fun z => ENNReal.ofReal (accessField π ap.S ap.rObs z x)).sum
            ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C * (L + 1)) := by
  exact CollectionAux.collection_aux P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
