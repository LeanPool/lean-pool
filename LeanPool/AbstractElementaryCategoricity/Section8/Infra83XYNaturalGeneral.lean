/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYEmbedGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the transports commute with the specified maps and the order maps.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

section Helpers

variable (Hc : Hulls83G SL)

theorem RJZk_edge {k : ℕ} {i j : S.Vertex} (h : S.specified i j) ρ ρ' (hR : RJZk Hc k i ρ ρ') :
    RJZk Hc k j ((W.template.present (G Hc 0 k)).edge h ρ)
      ((W.template.present (G Hc 1 k)).edge h ρ') := by
  obtain ⟨θ, -, h1, h2, he⟩ := (level_emb Hc k).1
  have := h1 j ((W.template.present (G Hc 0 k)).edge h ρ)
  rwa [he, h2 i ρ ρ' hR] at this

theorem RZLk_edge {k : ℕ} {i j : S.Vertex} (h : S.specified i j) ρ σ (hR : RZLk Hc k i ρ σ) :
    RZLk Hc k j ((W.template.present (G Hc 1 k)).edge h ρ)
      ((W.template.present (GLk Hc k)).edge h σ) := by
  obtain ⟨θ, -, h1, h2, he⟩ := (level_emb Hc k).2
  have := h1 j ((W.template.present (G Hc 1 k)).edge h ρ)
  rwa [he, h2 i ρ σ hR] at this

theorem relJZ_of (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) (u : OCol83.Idx I) ρ ρ'
    (hR : RJZk Hc u.val.card.pred v ρ ρ') :
    RelJZ Hc I v ((W.template.onOrder (chι Hc 0 I u)).onVertex v ρ)
      ((W.template.onOrder (chι Hc 1 I u)).onVertex v ρ') := by
  obtain ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩ := hR
  exact ⟨u, l, g, hg, l', g', hg', (SL.fs.realize_map _ v ⟨l, g, hg⟩).symm,
    (SL.fs.realize_map _ v ⟨l', g', hg'⟩).symm, he⟩

theorem relJZ_to (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) x y
    (hR : RelJZ Hc I v x y) : ∃ (u : OCol83.Idx I) (ρ : _) (ρ' : _),
      RJZk Hc u.val.card.pred v ρ ρ' ∧
      (W.template.onOrder (chι Hc 0 I u)).onVertex v ρ = x ∧
      (W.template.onOrder (chι Hc 1 I u)).onVertex v ρ' = y := by
  obtain ⟨u, l, g, hg, l', g', hg', rfl, rfl, he⟩ := hR
  exact ⟨u, _, _, ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩, SL.fs.realize_map _ v ⟨l, g, hg⟩,
    SL.fs.realize_map _ v ⟨l', g', hg'⟩⟩

theorem relZL_of (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) (u : OCol83.Idx I) ρ σ
    (hR : RZLk Hc u.val.card.pred v ρ σ) :
    RelZL Hc I v ((W.template.onOrder (chι Hc 1 I u)).onVertex v ρ)
      ((W.template.onOrder (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u))).onVertex v σ) := by
  obtain ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩ := hR
  exact ⟨u, l', g', hg', l'', q, hq, (SL.fs.realize_map _ v ⟨l', g', hg'⟩).symm,
    (SL.fs.realize_map _ v ⟨l'', q, hq⟩).symm, htag, hco⟩

theorem relZL_to (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) y w
    (hR : RelZL Hc I v y w) : ∃ (u : OCol83.Idx I) (ρ : _) (σ : _), RZLk Hc u.val.card.pred v ρ σ ∧
      (W.template.onOrder (chι Hc 1 I u)).onVertex v ρ = y ∧
      (W.template.onOrder (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u))).onVertex v σ = w := by
  obtain ⟨u, l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩ := hR
  exact ⟨u, _, _, ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩,
    SL.fs.realize_map _ v ⟨l', g', hg'⟩, SL.fs.realize_map _ v ⟨l'', q, hq⟩⟩

end Helpers

/-- English (Lemma 8.3 proof, 3368-3369): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of
H, including mixed sizes." The transports are system arrows (they commute with the specified maps,
3369 "Since arrows of C are componentwise, these are underlying arrows") and are natural in `I`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_natural_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
      (ι I j).comp ((W.template.present (Ch Hc 0 I)).edge h) =
        ((W.template.present (Ch Hc 1 I)).edge h).comp (ι I i)) ∧
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
      (lam I j).comp ((W.template.present (Ch Hc 1 I)).edge h) =
        ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h).comp (lam I i)) ∧
    ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) v x,
      ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) =
        (W.template.onOrder (chMap Hc 1 f)).onVertex v (ι I v x) := by
  obtain ⟨-, -, -, -, -, -, tot, totl⟩ := xy_glued Hc
  have comm1 : ∀ {A B : SystemObject K S} (f : SystemArrow K S A B) {i j : S.Vertex}
      (h : S.specified i j) x, f.onVertex j (A.edge h x) = B.edge h (f.onVertex i x) := by
    intro A B f i j h x; exact congrFun (congrArg DFunLike.coe (f.comm h)) x
  refine ⟨fun I _ _ i j h => ?_, fun I _ _ i j h => ?_, fun I J _ _ _ _ f v x => ?_⟩
  · ext x
    obtain ⟨y, hy⟩ := tot I i x
    change ι I j ((W.template.present (Ch Hc 0 I)).edge h x) =
      (W.template.present (Ch Hc 1 I)).edge h (ι I i x)
    rw [hι I i x y hy]
    obtain ⟨u, ρ, ρ', hR, rfl, rfl⟩ := relJZ_to Hc I i x y hy
    rw [← comm1, ← comm1]
    exact hι I j _ _ (relJZ_of Hc I j u _ _ (RJZk_edge Hc h ρ ρ' hR))
  · ext y
    obtain ⟨w, hw⟩ := totl I i y
    change lam I j ((W.template.present (Ch Hc 1 I)).edge h y) =
      (W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h (lam I i y)
    rw [hlam I i y w hw]
    obtain ⟨u, ρ, σ, hR, rfl, rfl⟩ := relZL_to Hc I i y w hw
    rw [← comm1, ← comm1]
    exact hlam I j _ _ (relZL_of Hc I j u _ _ (RZLk_edge Hc h ρ σ hR))
  · obtain ⟨y, hy⟩ := tot I v x
    rw [hι I v x y hy]
    obtain ⟨u, ρ, ρ', hR, rfl, rfl⟩ := relJZ_to Hc I v x y hy
    have hc : ∀ t : Fin 3, (chι Hc t I u).trans (chMap Hc t f) =
        (hG Hc t (indexCast f u)).trans (chι Hc t J (imageIndex f u)) := fun t =>
      RelEmbedding.ext fun z => rfl
    rw [← W.template.onOrder_comp, ← W.template.onOrder_comp, hc 0, hc 1, W.template.onOrder_comp,
      W.template.onOrder_comp]
    exact hι J v _ _ (relJZ_of Hc J v _ _ _ (RJZk_map Hc (indexCast f u) v ρ ρ' hR))


end Charts83G
end AEC
