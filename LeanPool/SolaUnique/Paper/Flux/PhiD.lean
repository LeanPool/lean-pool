/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Excess and density functions (`eq:PhiD`)

In the paper: "For `m ≥ 0`, with `B̄_R ≡ B̄_R(x₀) ⊂ Q` and with `v ≡ vᵢ` being a
fixed member of the family of limits in (L3), we set
`Φ(R) := ⨍_{B_R} |v - (v)_{B_R}| dx` and `𝓜(R) := (m(B̄_R) / R^{n-p})^{1/(p-1)}`."

The two quantities get separate definitions. They are functions of the function `v` and of the
measure `m`, because the paper also uses them with `v_j` and `m_j(B_R)` in place of `v` and
`m(B̄_R)`. The ball `B_R` is the open Euclidean ball `euclidBall x₀ R`; the
closed ball is `Radon.closedBallIn Q x₀ R`, as in `IsRecordRadius`, with
`m(B̄_R) = m⁺(B̄_R) - m⁻(B̄_R)` read through `Measure.real` (both masses are finite, since `B̄_R`
is a compact subset of `Q`). The hypotheses `R > 0`, `B̄_R(x₀) ⊂ Q`, integrability of `v` on
`B_R` (true for the limits of (L3), which lie in `W^{1,1}_loc(Q)`) and `m ≥ 0` (zero negative
Jordan part) restrict the definitions to the source's setting and do not enter the formulas.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:PhiD`: the excess `Φ(R) = ⨍_{B_R(x₀)} |v - (v)_{B_R(x₀)}| dx`. -/
noncomputable def fluxExcess {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (v : (Fin n → ℝ) → ℝ) (x₀ : Q) (R : ℝ) (_hR : 0 < R)
    (_hBQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ)))
    (_hv : IntegrableOn v (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ))) : ℝ :=
  ⨍ x in (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ)),
    |v x - ⨍ y in (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ)), v y|

/-- `eq:PhiD`: the density `𝓜(R) = (m(B̄_R(x₀)) / R^{n-p})^{1/(p-1)}` of a
nonnegative datum `m`, with the closed ball. -/
noncomputable def fluxDensity {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (_hp : 2 < p) (_hpn : p < n) (m : Radon.LocalSigned Q) (_hm : m.neg = 0) (x₀ : Q) (R : ℝ)
    (_hR : 0 < R) (_hBQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) : ℝ :=
  ((m.pos.real (Radon.closedBallIn Q x₀ R) - m.neg.real (Radon.closedBallIn Q x₀ R)) /
      R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))

end PLaplace.Paper

end
