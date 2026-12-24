/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section1.LoewenheimSkolem
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part5PointData
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part5PointPattern

/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:346-351
- step: Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with
  the chosen diagram of $ M_{0} $ exists and the stabilized K-diagrams on its enumeration are
  preserved by strong maps into larger models.
- excerpt: Proof. All preceding constructions were made for this fixed AEC under the hypothesis of
  unbounded categoricity. Choose γ as above. Fix a sufficiently large categorical cardinal ρ ≥ γ at
  which a pointed presentation with the chosen diagram of $ M_{0} $ exists and the stabilized
  K-diagrams on its enumeration are preserved by strong maps into larger models. Such a ρ is
  available from the single-model working levels and Proposition 10.6. We may take θ = ρ.

The minimal data `D` is that of Proposition 10.2, at "a sufficiently closed single-model level
`λ₀`", so the conclusion also records `LS(K) ≤ λ₀` (needed by Corollary 14.4 through Theorem
10.5 and Corollary 10.10).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): split into the choice of minimal data
  `infra_14_5_point_data` and the point pattern above ρ `infra_14_5_point_pattern`; `LS(K) ≤ λ₀`
  follows from `D.LamClosed` (λ₀ is an eligible single-model level). INTERPRETATION (Dec 15): the
  point pattern includes the fixed diagram ∆ of the enumeration (aec.tex 5306 "The fixed diagram on
  its whole enumeration is preserved by the strong inclusion, so M has the required point
  pattern"), so the conclusion records `D.HasDiagram P.M P.copy`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_5_point (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ (D : MinimalData K) (_hD : D.ProductAxioms) (_hD0 : D.LamClosed) (θ : Cardinal.{u}),
      ls K ≤ D.lam0 ∧ ℵ₀ ≤ θ ∧ ls K ≤ θ ∧
      ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
        ∃ P : PointedModel K D, P.M = M ∧ D.HasDiagram P.M P.copy := by
  obtain ⟨D, hD, hD0⟩ := infra_14_5_point_data K
  have hls0 : ls K ≤ D.lam0 := ((singleModelDataOfCategorical K).ls_lt hD0.2.1).le
  obtain ⟨θ, hθ, hθls, hpt⟩ := infra_14_5_point_pattern K D hD0
  exact ⟨D, hD, hD0, θ, hls0, hθ, hθls, hpt⟩

end
end AEC
