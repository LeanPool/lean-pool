/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2SuUnion

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: the next requested enumeration segments
- excerpt: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes,
  and the next requested enumeration segments.

The requested points at a stage, an initial segment below some α_i of the enumerations of the
finitely many vertices, are fewer than κ (aec.tex 5264, 5276–5280). REPAIR OF STUB DECOMPOSITION:
piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_ch_reqsize {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {n : ℕ}
    (V : Finset (Fin n) → Type u) (e : ∀ t, κ.ord.ToType → V t) (a : κ.ord.ToType)
    (A : Set κ.ord.ToType) (hA : A ⊆ Set.Iio a) :
    #(Σ t, {x // x ∈ e t '' A}) < κ := by
  have hT : #κ.ord.ToType = κ := mk_ord_toType κ
  have hIio : #(Set.Iio a) < κ := by
    refine (mk_Iio_lt a ?_).trans_eq hT
    rw [hT, Ordinal.type_toType]
  have hA' : ∀ t, #(e t '' A) ≤ max ℵ₀ #(Set.Iio a) := fun t =>
    (mk_image_le.trans (mk_le_mk_of_subset hA)).trans (le_max_right _ _)
  exact (su_card_sigma (fun t => e t '' A) (le_max_left _ _) hA').trans_lt
    (max_lt hκ hIio)

end
end AEC
