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
- source: source/openai-tex/build/sections/10-geometry.tex:103-105
- step: product clause (nodup): a product of copies of p₀ has distinct entries.
- excerpt: aec.tex 3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its
  type over $ M\_0 $ ... is the product of the corresponding copies of $ p\_0 $."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3
  (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in
  Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses
  (`infra_14_5_point_data`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_nodup (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD0 : D.LamClosed) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs : List M.carrier),
      D.SemProduct M f xs → xs.Nodup := by
  intro M f xs h
  have key : ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (ys : List S.carrier), D.SemProductIn S fS ys → ys.Nodup := by
    intro S fS ys h
    induction h with
    | nil => exact List.nodup_nil
    | single a _ => exact List.nodup_singleton a
    | snoc xs x _ _ hw ih =>
      obtain ⟨W, h, B, d0, dW, -, -, -, -, -, -, -, hxs, hx⟩ := hw
      have hxn : x ∉ xs := by
        intro hmem
        obtain ⟨d, hd⟩ := hxs x hmem
        exact hx d hd
      rw [← List.concat_eq_append]
      exact ih.concat hxn
  rcases h with rfl | ⟨S, s, fS, ys, -, -, -, -, -, hp, rfl⟩
  · exact List.nodup_nil
  · exact (List.nodup_map_iff s.injective).mpr (key S fS ys hp)

end
end AEC
