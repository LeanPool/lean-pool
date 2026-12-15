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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxMain

/-!
# The cut control: mean bound and tail of the cut excess (Part V, (7.5) and (7.6))

Source: Part V, Section 7.3. With `a_n = β + n^ξ`, `ξ = 9/10` (Part V, Section 7.3) and the
constants `m, H_m = 4(m+2), K, r_obs, S`
of Part V, Section 7.1: (a) the cut control `V_{b,W}` (`cutControl`, Part V, (7.5)) of every grid
road `W` has mean `≤ C_{K,S}`, uniformly in
the scale, the pair, the cell corner `b` and the label `W` ("Lemma 4.4 bounds the expectations of
the actual one-road
suprema … by `C_{H_m} a_n` … Hence `E V_{b,W} ≤ C_{K,S}` by (7.3)"); (b) the cut excess `E_b`
(`cutExcess`: largest over the four faces of the least cut control over the `m` candidate walls)
satisfies
`P(E_b > t) ≤ 4 min(1, (C_{K,S}/t)^m)` for every `t > 0` (independence of the `m` parallel candidate
walls on a face,
whose physical strips are disjoint for `n` large and which carry separate private arrays; Markov's
inequality; union
over the four faces). The same constant `C` serves both parts (Markov gives `P(V > t) ≤ C/t`).
The access parameters are built with `a_n = β + n^{9/10}` (`π.value`). Uses `periodSlope_mean`,
`costBounds`,
`gaugeTail`, `prepare_law` and `prepare_tracking` (law of prepared copies and disjointness of
strips), `potential_integrable`. `r₀` and the size constraints
as in `collection`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Mean and tail of the cut control (Part V, Section 7.3 and (7.6)). Uniform over the initial
direction neighborhoods
(Part V, Section 7.3): `δ₀`, `r₀₀` and `C_{K,S}` precede the geometry (`δ₀` precedes `s`). -/
theorem cutTail
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs K H m : ℕ, 4 < m → H = 4 *
    (m + 2) →
      20 * (H + r₀ + 10) < K → rObs = 4 * K + 2 * r₀ + 10 → Even S → 100 * (rObs + r₀) < S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ b : ℤ × ℤ,
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          (∀ ℓ : Bool × ℤ,
            ∫⁻ x, cutControl π S rObs K H (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) b ℓ x
              ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) ∧
          ∀ t : ℝ, 0 < t →
            worldLaw P π.U (Bool × ℤ)
                {x | ENNReal.ofReal t <
                  cutExcess π ⟨S, rObs, K, H, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x} ≤
              4 * min 1 (ENNReal.ofReal (C / t) ^ m) := by
  exact CutTailAux.cutTail_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
