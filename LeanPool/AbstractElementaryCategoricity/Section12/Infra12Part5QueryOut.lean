/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:237-238
- step: agreement of the two placements on all designated terms is the conclusion of Lemma 12.5:
  the same comparison over B together with c, for queries of any size.
- excerpt: aec.tex 4730 "Two placements ... have the same comparison over B together with the fixed
  tuple c"; 4728 "Let B be the union of the designated term sets E(J_A)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis
  beyond `infra_12_5_raw`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_query_out (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K)
    {J₀ : Type u} [LinearOrder J₀] {m : ℕ} (𝒜 : Finset (Finset (Fin m)))
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] {Istar : Type u} [LinearOrder Istar]
    (incl : TiledOrder J₀ H ↪o Istar) {α β : Type u} (σ τ : Cardinal.{u})
    (hσinf : aleph0 ≤ σ) (t s : α → SupportTerm E.lab E.arity Istar)
    (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H))
    (hag : ({ J := Istar, f := incl, z := Sum.elim t (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)).AgreeOnTerms E D
      ({ J := Istar, f := incl, z := Sum.elim s (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β))
      {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y}) :
    ∀ (κ : Cardinal.{u}) (ι : Type u) (q : ι → Σ A : 𝒜,
      SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.val))
      (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ),
        SameNaturalDiagram K E D (σ + τ + κ) hquery
          (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar))
              (q i).2))
          (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar))
              (q i).2)) := by
  intro κ ι q hquery
  have hτ : aleph0 ≤ σ + τ + κ := hσinf.trans (le_self_add.trans le_self_add)
  refine hag (fun i => SupportTerm.along (OrderEmbedding.subtype _) (q i).2) (σ + τ + κ) hτ
    hquery ?_
  intro i
  refine ⟨(Set.univ, insert 0 (Fin.succ '' (↑(q i).1.val : Set (Fin m)))),
    ⟨(q i).1.val, (q i).1.property, rfl⟩, trivial, fun k => ?_⟩
  have hk : ((q i).2.pos k).val ∈ TiledOrder.part (J₀ := J₀) (H := H) (q i).1.val :=
    ((q i).2.pos k).property
  change TiledTesting.tileCol ((q i).2.pos k).val ∈
    insert 0 (Fin.succ '' (↑(q i).1.val : Set (Fin m)))
  revert hk
  generalize ((q i).2.pos k).val = x
  intro hk
  rcases hxx : ofLex x with a | p
  · simp [TiledTesting.tileCol, hxx]
  · have h1 := hk p hxx
    simp [TiledTesting.tileCol, hxx, h1]

end
end AEC
