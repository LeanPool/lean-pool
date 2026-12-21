/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Colimit
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Tower
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Compare

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:427-434
- step: There is a sufficiently large cardinal $ λ > λ_{0} $ such that there is no proper strong
  inclusion $ A <_{K} B $ of pointed models of size λ with P (A) = P (B).
- excerpt: There is a sufficiently large cardinal $ λ > λ_{0} $ such that there is no proper strong
  inclusion $ A <_{K} B $ of pointed models of size λ with P (A) = P (B).
- note: assembly of the three parts of the proof: the colimit `N` of size µ with at most λ
  points (`infra_10_9_colimit`), the tower over `N` with more than λ points
  (`infra_10_9_tower`), and pointed categoricity at µ identifying the two over `M₀`
  (`infra_10_9_compare`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_9_bad_pair (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ (N M : PointedModel K D) (e : N.M.carrier ≃[K.τ] M.M.carrier),
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp N.copy = M.copy ∧
          #{x | InPointSet D N.M N.copy x} ≤ lam ∧
          lam < #{x | InPointSet D M.M M.copy x} := by
  obtain ⟨lam, hlam, hls, hcol⟩ := infra_10_9_colimit K D hD hD0
  refine ⟨lam, hlam, hls, ?_⟩
  intro A B f hf hfc hA hB hP hns
  obtain ⟨μ, hlamμ, hμ, N, hN, hNP⟩ := hcol A B f hf hfc hA hB hP hns
  obtain ⟨M, g, hg, hgc, hM, hMP⟩ := infra_10_9_tower K D hD hD0 hlam hμ hlamμ N hN
  obtain ⟨e, he, hec⟩ :=
    infra_10_9_compare K D hμ.mem_eligible (hlam.trans hlamμ) N M hN hM g hg hgc
  exact ⟨N, M, e, he, hec, hNP, hMP⟩

end
end AEC
