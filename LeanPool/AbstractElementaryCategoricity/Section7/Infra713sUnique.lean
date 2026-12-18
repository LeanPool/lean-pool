/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWitness
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWitnessUnique

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:692-694
- step: Lemma 7.12 supplies witnesses for any actual list with the specified finite products and
  identifies their whole types.
- note: general-scheme version of `infra_713_unique` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132).
- excerpt: Lemma 7.12 supplies witnesses for any actual list with the specified finite products and
  identifies their whole types.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.13 (1), uniqueness (arbitrary scheme).** The whole type of a bounded
product-independent list of finite tuples is determined by the product data on finite sublists. -/
theorem infra_713s_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (L' : TupleList W hμ X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          General.ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_witness W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_witness_unique W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz L' _ e ei hPI' hone
  -- order `L'.δ` along `e` (aec.tex 3075: "any actual list with the specified finite products")
  let : LinearOrder L'.δ := LinearOrder.lift' e.symm e.symm.injective
  let eo : L.δ ≃o L'.δ := ⟨e, by intro a b; change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp⟩
  have : WellFoundedLT L'.δ := ⟨((InvImage.wf e.symm wellFounded_lt).mono (fun a b h => h)).apply⟩
  have hsz' : #(Σ i, L'.indexAt i) < μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongr e ei)).symm.trans_lt hsz
  exact H2 μ m2 hμ X L L' eo ei (fun i => L.finite_each i) hsz
    (H1 μ m1 hμ X L hPI hsz) (H1 μ m1 hμ X L' hPI' hsz') hone

end
end AEC
