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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimarySavingAuxMain

/-!
# Expected saving along the primary path

Source: Part V, Section 9.1: `Ē w(Z_j) ≤ C₁ s + ζ - 4/β` with `w = capWeight Q T J` (Part V, Section
8.4), `Ē` the average
over the `q_s` phases `φ = a σ`, `a < q_s`, `σ = rowSpacing g = 1/q_s` (Part V, (5.1) and Section
5).
Quantifier structure (the paper's order, Part V, Sections 9.1 and 9.5, copying `oneCap`): first the
face `f`; the constants that are
uniform before `s` (the direction neighborhood `δ₀` of the initial pairs, `C₁` and the threshold
`s₀` of `priceDifference_small`); then
the phase cycle `q_s ≡ 1 (mod 8000)` with `s = 8000/q_s < min(s₀, 1/10)`; then `Q₀` (the piece bound
plus one, from
`oneCap`) and `T₀`; every `Q ≥ Q₀`; `ζ ∈ (0, 1]` (Part V, Section 9.1: "`ζ ≤ 1` as in Proposition
8.4"); `T_min`; every `T ≥ max(T_min, T₀)` and
integer `J ≥ 1`; the final direction tolerance `δ ≤ δ₀`; every geometry `g` of the cycle with
directions within `δ` of the face
(either orientation, as in `oneCap`), every initialization bound `B` with `B n / n → 0`; then `N,
q`, every `n ≥ N` with
`q ∣ n`, every pair with `β ≤ B n`, every `L` (the primary completion ignores it) and column `j`.
Conclusions: `w(Z_j)` is integrable at every phase (bounded by `Q 2^{J-1} T`, `Z_j` measurable by
`crossingCost_abs_mean`) and the average of
the means is at most `C₁ s + ζ - 4/β`.
Proof (Part V, Section 9.1): with `L_∓` the two unnormalized row prices, `Z_j ≤ min(L_-, L_+)/β`;
the two normalized row prices have
`Ē w(L_±/β) ≤ ζ + C₁ s` by `rowPrice_sub_link`, the Lipschitz bound on `w` (`abs_capWeight_sub_le`)
and `oneCap` (
conclusion (1) with the phase mixture of the links, `phasesLocality` for rows and columns); `Ē
P(max(|L_-|, |L_+|) > Tβ) ≤ C/T ≤ 1/4`
for `T ≥ T₀` by `oneCap` (2), `link_negPart_mean` and `rowPrice_sub_link`; `P_φ(|L_+ - L_-| ≤ 16) ≤
1/4` by `priceDifference_small`
for `s < s₀`; so with phase-averaged probability at least `1/2` both normalized prices lie in `[-T,
T]` (where `w` is the identity,
`capWeight_eq_self`) and differ by more than `16/β`; as `w` is nondecreasing, `w(min(x,y)) = (w(x) +
w(y) - |w(x) - w(y)|)/2`.
Translation in `j`: `blockTranslation`.
Order of constants: `C₁`, `s₀` before `q_s`; `Q₀`, `T₀` after `q_s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The phase-averaged mean of the bounded function of the crossing cost is at most `C₁ s + ζ - 4/β`
(Part V, Section 9.1). Uniform over the initial direction neighborhoods (Part V, Sections 9.1 and
9.4).
-/
theorem primarySaving
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C₁ s₀ : ℝ, 0 ≤ C₁ ∧ 0 < s₀ ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₀ → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ Q₀ T₀ : ℝ, 1 ≤ Q₀ ∧ 1 ≤ T₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, max T_min T₀ ≤ T → ∀ J : ℕ, 1 ≤ J →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
            NearFaceEndpoints δ g →
            ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
              ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤
                B n →
                ∀ (L : ℕ) (j : ℤ),
                  letI := worldMeasurableSpace π.U BlockLabel
                  (∀ a : ℕ, a < q_s →
                    Integrable (fun x => capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g)
                      j x))
                      (worldLaw P π.U BlockLabel)) ∧
                  (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                      ∫ x, capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g) j x)
                        ∂(worldLaw P π.U BlockLabel) ≤ C₁ * (g.s : ℝ) + ζ - 4 / π.value := by
  exact PrimarySavingAux.primarySaving_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
