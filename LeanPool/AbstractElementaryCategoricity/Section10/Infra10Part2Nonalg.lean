/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalTypeDefs
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:49-54
- step: There is a nonalgebraic singleton type at this level.
- excerpt: There is a nonalgebraic singleton type at this level. For example, extend an order
  presentation by a fresh skeleton point. That point is outside the old model: if it were a labeled
  term on finitely many old indices, adding a second distinct skeleton point with the same order
  pattern over those indices would make both equal that term, contrary to the distinctness of the
  skeleton.
- note: realized here by a strong extension of size above λ₀ (K is categorical in unboundedly many
  cardinals) cut to a λ₀-section containing the model and one new element.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Every model of size λ₀ carries a nonalgebraic singleton type. -/
theorem infra_10_2_nonalg (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) (A : Model K.τ) (hA : K.Mem A)
    (hAc : Model.card A = lam0) : Nonempty (LamType K lam0 A) := by
  classical
  have hCL := hL.closedLevel
  have hinf : aleph0 ≤ lam0 := hL.1.le
  have hls0 : ls K ≤ lam0 := hCL.ls_lt.le
  have hlt : lam0 < Order.succ lam0 := Order.lt_succ lam0
  obtain ⟨Bm, ι, hBm, hι, hBmc⟩ := exists_extend_to_card K (singleModelDataOfCategorical K).E
    lam0 (Order.succ lam0) hinf hls0 hlt.le hCL.cat A hA hAc
  -- a fresh element outside the image of `A`
  have hx : ∃ x : Bm.carrier, ∀ y, ι y ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsurj : Function.Surjective ι := fun x => hcon x
    have hle := Cardinal.mk_le_of_surjective hsurj
    have h1 : Model.card Bm ≤ Model.card A := hle
    rw [hBmc, hAc] at h1
    exact absurd hlt (not_lt.2 h1)
  obtain ⟨x, hxo⟩ := hx
  obtain ⟨S, t, hS, ht, hSc, hcovS⟩ := exists_strong_hull_exact_card K lam0 hls0 hinf Bm hBm
    (by rw [hBmc]; exact hlt.le) (Set.range ι ∪ {x}) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hAc.le
      · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hinf)
  have hk : ∀ y, ∃ z, t z = ι y := fun y => hcovS _ (Or.inl ⟨y, rfl⟩)
  obtain ⟨x', hx'⟩ := hcovS x (Or.inr rfl)
  let k := factorEmbedding ι t hk
  have hks : K.Strong k := strongFactorEmbedding ι t hι ht hk
  have htk : ∀ y, t (k y) = ι y := fun y => congrArg (fun f => f y) (factorEmbedding_comp ι t hk)
  exact ⟨⟨S, k, x', hS, hks, hSc, fun y hy => hxo y (by rw [← htk, hy, hx'])⟩⟩

end
end AEC
