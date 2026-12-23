/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Order.LiminfLimsup

/-!
# Lower semicontinuity of the total variation (`lem:strict#lower-semicontinuity`)

Lemma `lem:strict` (s1): for finite signed measures on the carrier
`𝓜`, vague convergence on `Ω` (Dirichlet) or weak convergence on `Ω̄` (Neumann) gives
`|λ|(𝓜) ≤ liminf_j |λ_j|(𝓜)`. Both cases reduce to `PLaplace.Radon.tv_le_liminf`: in the
Dirichlet case the hypothesis is exactly its vague hypothesis on the open subtype `↥Ω`; in the
Neumann case each compactly supported test `φ` is tested through its continuous map
`φ.toContinuousMap`, and the subtype `↥(closure Ω)` is compact (hence locally compact) because
`closure Ω` is closed and bounded (`hΩb`) in `Fin n → ℝ`.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `lem:strict#lower-semicontinuity`: vague convergence on `Ω`
(Dirichlet), or weak convergence on `Ω̄` (Neumann), gives `|λ|(𝓜) ≤ liminf_j |λ_j|(𝓜)`. -/
theorem lem_strict.lower_semicontinuity {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω))
    (hconv : match P, μs, μ with
      | .dirichlet, μs, μ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))
      | .neumann, μs, μ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) :
    μ.totalVariation Set.univ ≤ atTop.liminf (fun j => (μs j).totalVariation Set.univ) := by
  cases P with
  | dirichlet =>
    have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
      Radon.locallyCompactSpace_opens Ω
    exact Radon.tv_le_liminf hconv
  | neumann =>
    have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
    exact Radon.tv_le_liminf fun φ => hconv φ.toContinuousMap

end PLaplace.Paper

end
