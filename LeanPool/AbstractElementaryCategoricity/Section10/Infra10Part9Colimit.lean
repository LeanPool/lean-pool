/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Coherent
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9DirectLimit

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:492-494
- step: The colimit of the coherent finite marked systems is a pointed model of size µ whose
  point set is that of its root, of size at most λ.
- excerpt: Take I of cardinality µ > λ, where µ is a sufficiently closed single-model pointed
  level. The ordinary directed colimit in the AEC exists ... Thus the colimit N has size exactly
  µ. Every element of N comes from one finite vertex. Preservation and reflection of P give
  P (N) $ = P (J_{0}), $ |P (N)| ≤ λ.
- note: the main construction of Theorem 10.9 (text.md 132–167). Given a bad pair at `λ`, it
  produces a sufficiently closed level `µ > λ` and a pointed model of size `µ` with at most `λ`
  points: the coherent finite systems (`infra_10_9_coherent`) and their colimit over the finite
  subsets of a set of size `µ` (`infra_10_9_direct_limit`). The last paragraph of the proof (the
  tower, `infra_10_9_tower`, and pointed categoricity, `infra_10_9_compare`) turns this into the
  contradiction.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The colimit (Theorem 10.9, main construction).** There is `λ > λ₀` such that every proper
strong pointed pair of size `λ` with unchanged points yields, at some sufficiently closed level
`µ > λ`, a pointed model of size `µ` whose point set has at most `λ` elements. -/
theorem infra_10_9_colimit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ μ : Cardinal.{u}, lam < μ ∧ LamClosedLevel K μ ∧
          ∃ N : PointedModel K D, Model.card N.M = μ ∧
            #{x | InPointSet D N.M N.copy x} ≤ lam := by
  obtain ⟨lam, hlam, hls, hsys⟩ := infra_10_9_coherent K D hD hD0
  refine ⟨lam, hlam, hls, ?_⟩
  intro A B f hf hfc hA hB hP hns
  obtain ⟨F, hF⟩ := hsys A B f hf hfc hA hB hP hns
  obtain ⟨μ, hμ, hμc⟩ := exists_lamClosedLevel K (Order.succ lam)
  have hlamμ : lam < μ := Order.succ_le_iff.mp hμ
  have hlam0 : ℵ₀ ≤ lam := hD0.1.le.trans hlam.le
  obtain ⟨N, hN, hNP⟩ := infra_10_9_direct_limit hD hD0.closedLevel.ls_lt.le F hlam0 hF
    μ.ord.ToType (by rw [Cardinal.mk_ord_toType]; exact hlamμ)
  exact ⟨μ, hlamμ, hμc, N, by rw [hN, Cardinal.mk_ord_toType], hNP⟩

end
end AEC
