/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Cat

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:236-240
- step: the hypothesis of Lemma 12.5 (agreement on every parameter query from B of size at most γ,
  with c fixed) gives agreement of the two placements on every set of at most γ designated terms,
  at every query size (diagram levels compared by categoricity).
- excerpt: aec.tex 4730 "Two placements of tuples of length at most σ in arbitrary order
  enlargements of J have the same comparison over B together with the fixed tuple c if they agree
  on every parameter query from B of size at most g_A(σ, τ), with c retained as fixed data."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis
  beyond `infra_12_5_raw`'s own plus categoricity in unboundedly many cardinals, which
  `infra_12_5_cat` reads off D.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_query_in (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (E : OrderPresentation K) (D : StableDiagram K)
    {J₀ : Type u} [LinearOrder J₀] {m : ℕ} (𝒜 : Finset (Finset (Fin m)))
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] {Istar : Type u} [LinearOrder Istar]
    (incl : TiledOrder J₀ H ↪o Istar) {α β : Type u} (σ τ : Cardinal.{u})
    (hσ : #α ≤ σ) (hτ : #β ≤ τ) (hσinf : aleph0 ≤ σ) (t s : α → SupportTerm E.lab E.arity Istar)
    (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H)) (γ : Cardinal.{u})
    (hyp : ∀ (ι : Type u) (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ :=
      J₀) (H := H) A.val)) (_hq : #ι ≤ γ) (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + γ),
        SameNaturalDiagram K E D (σ + τ + γ) hquery
          (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar))
              (q i).2))
          (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar))
              (q i).2)))
    (Y : Set (SupportTerm E.lab E.arity (TiledOrder J₀ H)))
    (hY : ∀ y ∈ Y, Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y) (hYc : #Y ≤ γ) :
    ({ J := Istar, f := incl, z := Sum.elim t (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)).AgreeOnTerms E D
      ({ J := Istar, f := incl, z := Sum.elim s (fun b => SupportTerm.along incl (c b)) } :
        Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)) Y := by
  classical
  have hpart : ∀ y ∈ Y, ∃ A : 𝒜, termSupport y ⊆ TiledOrder.part (J₀ := J₀) (H := H) A.val := by
    intro y hy
    obtain ⟨P, ⟨A, hA, rfl⟩, -, hk⟩ := hY y hy
    refine ⟨⟨A, hA⟩, ?_⟩
    rintro _ ⟨k, rfl⟩ p hp
    have h1 := hk k
    have hc : TiledTesting.tileCol (y.pos k) = (ofLex p).1.succ := by
      simp [TiledTesting.tileCol, hp]
    rw [hc] at h1
    rcases h1 with h1 | ⟨a, ha, h2⟩
    · exact absurd h1 (Fin.succ_ne_zero _)
    · rw [← Fin.succ_injective _ h2]
      exact ha
  let rep : ↥Y → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.val) :=
    fun y => ⟨Classical.choose (hpart y.val y.property), y.val.pullback (OrderEmbedding.subtype _)
      (fun x hx => ⟨⟨x, Classical.choose_spec (hpart y.val y.property) hx⟩, rfl⟩)⟩
  have hrep : ∀ y : ↥Y, SupportTerm.along (OrderEmbedding.subtype _) (rep y).2 = y.val :=
    fun y => SupportTerm.along_pullback _ _
      (fun x hx => ⟨⟨x, Classical.choose_spec (hpart y.val y.property) hx⟩, rfl⟩)
  have hinf : aleph0 ≤ σ + τ + γ := hσinf.trans (le_self_add.trans le_self_add)
  have hq0 : #((α ⊕ β) ⊕ ↥Y) ≤ σ + τ + γ := by
    rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id]
    exact add_le_add (add_le_add hσ hτ) hYc
  have h0 := hyp ↥Y rep hYc hq0
  intro β' par τ' hτ' hj hpar
  have h1 := h0.relevel hinf hτ' hj (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y)))
  convert h1 using 1 <;> funext c <;> rcases c with a | b
  · rfl
  · exact (congrArg (SupportTerm.along incl) (hrep ⟨par b, hpar b⟩)).symm
  · rfl
  · exact (congrArg (SupportTerm.along incl) (hrep ⟨par b, hpar b⟩)).symm

end
end AEC
