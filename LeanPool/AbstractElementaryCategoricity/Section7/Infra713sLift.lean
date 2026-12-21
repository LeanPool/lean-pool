/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftProj
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftDet

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:694-698
- step: The finite projections of a free lift are the free lifts of the finite projections, by
  Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying
  witnessed uniqueness at the receiving base proves the first assertion.
- note: general-scheme version of `infra_713_lift` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132).
- excerpt: The finite projections of a free lift are the free lifts of the finite projections, by
  Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying
  witnessed uniqueness at the receiving base proves the first assertion.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.13 (1), free lift (arbitrary scheme).** The tied free lift `q` of the whole
type along a permitted `f : X → B` is product-independent and is the unique whole type over `B`
with the lifted finite data. -/
theorem infra_713s_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (_hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K S W hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_lift_proj W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_lift_det W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz B f hf q eq htied hq
  exact ⟨H1 μ m1 hμ X L hPI hsz B f hf q eq htied hq, H2 μ m2 hμ X L hPI hsz B f hf q eq htied hq⟩

end
end AEC
