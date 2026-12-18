/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.PointMatroid

/-!
# Hole tip `infra_14_4_basis`

Theorem 10.5 (aec.tex 4026): "In particular bases exist". A pointed model of size at least `λ₀`
has a basis of its point geometry: a set of points all of whose finite subsets are independent
and whose closure is `P(M)`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_4_basis (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (M : PointedModel K D) (hcard : D.lam0 ≤ Model.card M.M) :
    ∃ Q : Set M.M.carrier,
      (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) ∧
      {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q := by
  have hM : K.Mem M.M := K.strong_mem_cod M.copy M.copy_strong
  set Mt := pointMatroid K D hD M.M M.copy hM M.copy_strong hcard hls0
  obtain ⟨B, hB⟩ := Mt.exists_isBase
  have hBi : PointIndepSet D M.M M.copy B := hB.indep
  refine ⟨B, fun F hF hFB => hBi.2 F hFB hF, ?_⟩
  rw [pointClosureOf_pointIndep D hD M.M M.copy hM B,
    ← infra_pm_closure K D hD M.M M.copy hM M.copy_strong hcard hls0 hBi.1, hB.closure_eq]
  rfl

end
end AEC
