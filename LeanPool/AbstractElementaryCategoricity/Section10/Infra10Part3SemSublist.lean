/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/06-calculus.tex:577-578
- step: product clause (sublist): a sublist of a product is a product (coordinate projection).
- excerpt: aec.tex 2688 (Proposition 6.12) "Finite products associate, are permutation invariant,
  and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3
  (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in
  Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses
  (`infra_14_5_point_data`).
- note: proof (Dec 15): in the same section, by induction on the product: dropping entries keeps
  every later witness base, which still contains the remaining entries (the projection clause of
  Proposition 6.12, aec.tex 2688 "commute with coordinate projections").
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀
  does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the
  clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_sublist (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD0 : D.LamClosed) (_hreal : D.RealizesStrong) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs ys : List M.carrier),
      xs.Sublist ys → D.SemProduct M f ys → D.SemProduct M f xs := by
  intro M f xs ys hsub hp
  have key : ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (zs : List S.carrier), D.SemProductIn S fS zs →
      ∀ ws : List S.carrier, ws.Sublist zs → D.SemProductIn S fS ws := by
    intro S fS zs hz
    induction hz with
    | nil =>
      intro ws hws
      rw [List.sublist_nil.mp hws]
      exact .nil
    | single a ha =>
      intro ws hws
      rcases List.sublist_singleton.mp hws with rfl | rfl
      · exact .nil
      · exact .single a ha
    | snoc zs z hzs hz hw ih =>
      intro ws hws
      obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hws
      rcases List.sublist_singleton.mp h2 with rfl | rfl
      · rw [List.append_nil]
        exact ih l1 h1
      · obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
        exact .snoc l1 z (ih l1 h1) hz ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm,
          fun y hy => hxs y (h1.subset hy), hx⟩
  rcases hp with rfl | ⟨S, s, fS, zs, hS, hs, hfS, hSc, hsf, hz, rfl⟩
  · exact Or.inl (List.sublist_nil.mp hsub)
  · obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hsub
    exact Or.inr ⟨S, s, fS, l, hS, hs, hfS, hSc, hsf, key S fS zs hz l hl, rfl⟩

end
end AEC
