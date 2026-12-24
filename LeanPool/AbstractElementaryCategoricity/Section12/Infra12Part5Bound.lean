/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Small

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:324-330
- step: the uniform bound: supremum over frozen records of size at most ζ and over the descriptors
  (m, 𝒜), increased to dominate |E| and ℵ₀, monotone in ζ.
- excerpt: aec.tex 4748 "Bound this cardinal over the set of witnesses and then over the set of
  frozen records. ... Increase the bound to dominate the input cardinals and take monotone
  majorants in σ and τ. This defines the required g_A independently of the level. Taking the same
  supremum over a fixed set of bounded descriptors proves the last uniformity assertion."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses
  `infra_12_5_small`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_bound {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ G : Cardinal.{u} → Cardinal.{u}, Monotone G ∧ (∀ ζ, aleph0 ≤ G ζ) ∧ (∀ ζ, #E.lab ≤ G ζ) ∧
      ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (ζ : Cardinal.{u})
        (F : CFrozen E.lab E.arity ζ (m + 1)),
        let 𝒜 : Set (Set E.lab × Set (Fin (m + 1))) := TiledTesting.designFam 𝒜
        ∀ {I L : Type u} [LinearOrder I] [Nonempty I] [LinearOrder L] (κ : I → Fin (m + 1)),
      Monotone κ → ∀ (e : I ↪o L) (ιT : ↥F.F.T ↪o L),
      (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) →
      (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) →
      (∀ (c : LowerSet ↥F.F.T) (col : Fin (m + 1)), ∃ o : Ordinal.{u},
        Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
          (o.ToType ×ₗ ULift.{u} ℚ))) →
      ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
          Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) } {t | Designated 𝒜 κ t} →
      ∃ X : Set I, #X ≤ G ζ ∧
        ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
            Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
          { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
          {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  classical
  let bF : ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (ζ : Cardinal.{u}),
      CFrozen E.lab E.arity ζ (m + 1) → Cardinal.{u} :=
    fun m 𝒜 ζ F => Classical.choose (infra_12_5_small E D (TiledTesting.designFam 𝒜) F)
  let bAt : (Σ m : ℕ, Finset (Finset (Fin m))) → Cardinal.{u} → Cardinal.{u} :=
    fun x ζ => ⨆ F : CFrozen E.lab E.arity ζ (x.1 + 1), bF x.1 x.2 ζ F
  let bD : Cardinal.{u} → Cardinal.{u} :=
    fun ζ => ⨆ x : (Σ m : ℕ, Finset (Finset (Fin m))), bAt x ζ
  refine ⟨fun ζ => max (max (sSup (bD '' Set.Iic ζ)) #E.lab) aleph0, ?_,
    fun ζ => le_max_right _ _, fun ζ => (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  · intro σ τ h
    exact max_le_max (max_le_max (csSup_le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
      ⟨_, Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl)⟩
      (Set.image_mono (Set.Iic_subset_Iic.mpr h))) le_rfl) le_rfl
  · intro m 𝒜 ζ F
    have hle : bF m 𝒜 ζ F ≤ max (max (sSup (bD '' Set.Iic ζ)) #E.lab) aleph0 := by
      have h1 : bF m 𝒜 ζ F ≤ bAt ⟨m, 𝒜⟩ ζ :=
        le_ciSup (f := fun F : CFrozen E.lab E.arity ζ (m + 1) => bF m 𝒜 ζ F)
          Cardinal.bddAbove_of_small F
      have h2 : bAt ⟨m, 𝒜⟩ ζ ≤ bD ζ :=
        le_ciSup (f := fun x => bAt x ζ) Cardinal.bddAbove_of_small ⟨m, 𝒜⟩
      have h3 : bD ζ ≤ sSup (bD '' Set.Iic ζ) :=
        le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
          (Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl))
      exact h1.trans (h2.trans (h3.trans ((le_max_left _ _).trans (le_max_left _ _))))
    intro 𝒜' I L _ _ _ κ hκ e ιT hbase hcol hcomp hbad
    obtain ⟨X, hX, hXbad⟩ := Classical.choose_spec
      (infra_12_5_small E D (TiledTesting.designFam 𝒜) F) κ hκ e ιT hbase hcol hcomp hbad
    exact ⟨X, hX.trans hle, hXbad⟩

end
end AEC
