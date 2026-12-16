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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxMain

/-!
# The one-cap estimate

Source: Part V, Proposition 8.4 and Section 8.4 (statement Part V, Proposition 8.4, proof Part V,
Section 8.4), with the bounded function `w` of
Part V, Section 8.4 (`capWeight`), the phase mixture of Part V, Section 8.1 (`Ē f(X) = q_s⁻¹ ∑_h E
f(X_h)` over the phase-zero links
`X_h = link π 0 0 h` at column `0` and row `hσ`, `0 ≤ h < q_s`) and the order of choices of Part V,
Sections 8.3 and 9.5.

Reading of the quantifiers (Part V, Proposition 8.4 and Sections 8.3 and 9.5). First the face `f`
and the phase cycle (`g.s = 8000 / q_s`,
`q_s ≡ 1 (mod 8000)`, Part V, (5.1)) are fixed; hence `s` and `σ = rowSpacing g = 1 / q_s`. Then the
piece bound `q` of Part V, Section 8.3
("available before choosing the tail threshold") gives `Q = q + 1`, and the constant `C_X` of the
negative first moment
(`link_negPart_mean`) is fixed: these are `Q₀` and `C_X`. The cap function is monotone in `Q` (a
larger `Q`
subtracts a larger negative clip, so `w` decreases), so the first conclusion holds for every `Q ≥
Q₀`; the paper's
"for the two orientations one may take the larger `q`" is this monotonicity. Given `ζ > 0` the
preliminary extraction fixes
`T_min`; for every `T ≥ T_min` and integer `J ≥ 1` the final direction tolerance `δ` is chosen (it
depends on
`Q, T, J, ζ`, through the constant `B₀ = Q 2^{J-1} T` of Lemma 6.4 and the thin width), and it is at
most the initial neighborhood
radius `δ₀` (`∃ δ₀` comes first, before the cycle `q_s` (the initial neighborhoods are restricted
from the face alone, Part V, Section 3.2);
`Q₀, C_X, T_min` depend on `s`, being chosen after `s`, Part V, Section 9.5).
Then, for every geometry `g` of the cycle with `NearFaceEndpoints δ g` (`Core/Swap.lean`: `v, w`
themselves within `δ` of the
endpoints `a, b` of the face, Part V, Section 3.2, or of `b, a`), for every initialization bound
`B` (any `B n = o(n)`; this absorbs the paper's `C_s f(n)`; `β ≥ 1` is `periodMean_nonneg`,
`phasesLocality`, `row_concentration`, `link_lt_top`, `link_negPart_mean`, `link_locality`,
`extraction`, `tailLoss`, and is not assumed), there
are the size threshold `N` and the divisibility `q` (Part V, Section 5: "n divisible enough"), and
for all such `n` and all pairs `π`
with `β ≤ B n` the two bounds hold.

Orientations. `NearFaceEndpoints δ g` is the disjunction "`v ≈ a`, `w ≈ b`" or "`v ≈ b`, `w ≈ a`":
the first is the
`A`-orientation, the second is the `B`-orientation, which is the statement for `π.swap` on
`geometrySwap g`
(`frameV (geometrySwap g) = frameW g`, `frameW (geometrySwap g) = frameV g`, `Core/Swap.lean`, Part
V, Section 9 and Proposition 8.4). One
`Q₀`, `C_X`, `T_min` serves both, as in Part V, Proposition 8.4.

Values. `link` is `EReal`-valued; the first conjunct says it is almost surely finite (so `.toReal`
is the paper's
value; `⊤` is excluded by `link_lt_top`, and `⊥` by `link_negPart_mean`). Both functions are bounded
and
measurable (`phasesLocality`, part (0)), so they are integrable, which is stated too.
`(1)` is `Ē w(X/β) ≤ ζ`; `(2)` is `Ē min((X/β)⁺, T) ≤ C_X + ζ`.

Proof (Part V, Section 8.4), with the quantifier order above. Fix the extraction parameters
(`extraction`, with `r₀₀` the largest of the
thresholds of `accessJ_iid`, `accessJ_collection`, `tailLoss`) and `Q₀ = ⌈2K⌉ + 4`, `C_X` from
`link_negPart_mean`. Given `ζ`, put
`ε < c ζ / 10`; `tailLoss` gives `F`, then `T_min` with `limsup E H_N(T)/N ≤ ε` for `T ≥ T_min` and
the thin width `δ ≤ F⁻²`;
`row_concentration` at the bound `B₀ = Q 2^{J-1} T` (`abs_capWeight_le`) gives `δ₀', η₀'`; choose
`η` so that the variation and
omission bounds of `extraction` meet them and `2 T C_K η ≤ ε`; `extraction` gives the final cone and
`δ_dir`; `δ = min(δ_dir, δ₀)`.
For `g` within `δ`, on the event `Ω` the cap sum is `≤ ε_n N + 2 T |𝓘| + H_N(T)` (`pieceClip`, with
the piece lower bound and the
retained geometry of `extraction`), and it is `≥ mBar |𝓛| - sup(row discrepancy)` where `W_{j,k} =
w(X_{j,k}/β)` is bounded and local (`link_locality`), with period means `mBar`
(`phasesLocality` (a), `gcd(q_s, 8000) = 1`). Since `E|𝓛| ≥ (c - o(1)) N`,
`mBar ≤ ζ` (trivial if `mBar ≤ 0`). Finally `min(x⁺, T) ≤ w(x) + x⁻` (`min_max_le_capWeight_add`)
and
`link_negPart_mean` give the
second bound; finiteness and integrability are `link_lt_top`, `link_negPart_mean` and the
measurability in `phasesLocality`.
Uses `capWeight` (`Core/Cap.lean`), `tailLoss` (with `accessJ_iid`), `pieceClip`.
Uniformity: `T_min`, `Q₀`, `C_X` are chosen before the geometry, so the constants of Sections 6–7
used by
`tailLoss`, `accessJ_iid`, `accessJ_collection` and `link_negPart_mean` must be uniform over the
geometries of the cycle within a fixed
direction neighborhood `δ₀` of the endpoints of the face (the paper's "initial direction
neighborhoods", Part V, (8.11) and Section 8.1). `collection`,
`accounting`, `cutTail`, `periodSlope_mean` and `gaugeTail` have this uniformity.
Uniform over the initial direction neighborhoods (Part V, Sections 8.3 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean of the bounded function of a link, averaged over the phase-zero rows (Proposition 8.4,
Part V, Proposition 8.4).
-/
theorem oneCap
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ Q₀ C_X : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C_X ∧ ∀ Q : ℝ, Q₀ ≤
      Q → ∀ ζ : ℝ, 0 < ζ →
      ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, T_min ≤ T → ∀ J : ℕ, 1 ≤ J →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ g →
          ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤ B n →
              letI := worldMeasurableSpace π.U (Bool × ℤ)
              (∀ h : ℕ, h < q_s → ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
                link π 0 0 (h : ℤ) x ≠ ⊤ ∧ link π 0 0 (h : ℤ) x ≠ ⊥) ∧
              (∀ h : ℕ, h < q_s →
                Integrable (fun x => capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value))
                    (worldLaw P π.U (Bool × ℤ)) ∧
                  Integrable (fun x => min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T)
                    (worldLaw P π.U (Bool × ℤ))) ∧
              (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
                  ∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value)
                    ∂(worldLaw P π.U (Bool × ℤ)) ≤ ζ ∧
              (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
                  ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T
                    ∂(worldLaw P π.U (Bool × ℤ)) ≤ C_X + ζ := by
  exact OneCapAux.oneCap_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
