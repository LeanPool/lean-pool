/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Record radii (`eq:record`)

Subsection "Record radii": for
`x₀ ∈ Q`, an admissible radius `R₀ > 0` (`B̄_{3R₀}(x₀) ⊂ Q`), `ϰ > n - p` and `0 < θ < 1/4`, put
`R_k := θ^k R₀`; "a record radius is a radius `r = R_k`, with `k ≥ 1`, at which the density ratio
`ϱ ↦ ϱ^{-ϰ} m(B̄_ϱ(x₀))` strictly exceeds its values at all the preceding radii", i.e.
`R_k^{-ϰ} m(B̄_{R_k}(x₀)) > R_l^{-ϰ} m(B̄_{R_l}(x₀))` for all `0 ≤ l < k`.

The record property is a predicate of the grid index `k`. The measure is the section's `m`, "a
signed Radon measure on `Q`, the same for all `i`": a locally finite signed Radon
measure on the subtype `↥Q`, recorded by its Jordan pair `Radon.LocalSigned ↥Q` (the later
common-radii lemma, `radilem`, specializes to `m_{i,j} ≥ 0`; such a datum has zero negative
part). The balls are the relative closed Euclidean balls `closedBallIn Q x₀ ϱ` of the library helper
`PLaplace.Library.Measure.BallDifferentiation.Defs`; admissibility makes every grid ball a closed
ball of `ℝⁿ` compactly inside `Q`, so both Jordan masses of it are finite and the signed mass
`m⁺(B̄) - m⁻(B̄)` is read through `Measure.real`. The weights `ϱ^{-ϰ}` are positive reals. The range
conditions on `R₀`, `ϰ`, `θ` and the standing range of `p` restrict the definition to the source
carrier and do not enter the body.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:record`: `R_k = θ^k R₀` is a record radius of the signed datum `m`
at `x₀`: `k ≥ 1` and `R_k^{-ϰ} m(B̄_{R_k}(x₀)) > R_l^{-ϰ} m(B̄_{R_l}(x₀))` for every `0 ≤ l < k`,
with `m(B̄) = m⁺(B̄) - m⁻(B̄)`. -/
def IsRecordRadius {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q)
    (p : ℝ) (_hp : 2 < p) (_hpn : p < n) (x₀ : Q) (R₀ : ℝ)
    (_hR₀ : 0 < R₀) (_hadm : {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ)))
    (ϰ : ℝ) (_hϰ : (n : ℝ) - p < ϰ) (θ : ℝ) (_hθ : 0 < θ) (_hθ' : θ < 1 / 4) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ l : ℕ, l < k →
    (θ ^ l * R₀) ^ (-ϰ) *
        (m.pos.real (Radon.closedBallIn Q x₀ (θ ^ l * R₀)) -
          m.neg.real (Radon.closedBallIn Q x₀ (θ ^ l * R₀))) <
      (θ ^ k * R₀) ^ (-ϰ) *
        (m.pos.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)) -
          m.neg.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)))

end PLaplace.Paper

end
