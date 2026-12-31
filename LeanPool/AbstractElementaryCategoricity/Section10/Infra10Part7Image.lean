/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction

/-!
A strong embedding over `M₀` carries a finite independent list to a finite independent list.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private noncomputable def pullList {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      pullList g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem pullList_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (pullList g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [pullList, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

theorem infra_10_7_image (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (B N : Model K.τ) (copy : Language.Embedding K.τ D.M0.carrier B.carrier)
    (g : Language.Embedding K.τ B.carrier N.carrier)
    (hB : K.Mem B) (hN : K.Mem N) (hcopy : K.Strong copy) (hg : K.Strong g)
    (hBcard : D.lam0 ≤ Model.card B) (hls0 : ls K ≤ D.lam0)
    (F : List B.carrier) (hF : FiniteIndependent D B copy F) :
    FiniteIndependent D N (g.comp copy) (F.map g) := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  refine ⟨(List.nodup_map_iff g.injective).mpr hF.nodup, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := hF.inP b hb
    refine ⟨N0, f0, g.comp g0, b0, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard0, ?_, ?_, hr0⟩
    · rw [show (g.comp g0).comp f0 = g.comp (g0.comp f0) from rfl, hcomp0]
    · simp [hb0]
  · intro N0 f gN ys hN0 hf hgN hcardN hcomp hmap
    let covered : Set B.carrier := Set.range (⇑copy) ∪ {z | z ∈ F}
    have hrange : #(Set.range (⇑copy)) ≤ D.lam0 := by
      calc
        #(Set.range (⇑copy)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
        _ = Model.card D.M0 := by simp [Model.card]
        _ = D.lam0 := D.card_eq
    have hFcard : #({z : B.carrier | z ∈ F} : Set _) ≤ ℵ₀ :=
      le_of_lt (Set.Finite.mk_lt_aleph0 (List.finite_toSet F))
    have hcovle : #covered ≤ D.lam0 := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      exact Cardinal.add_le_of_le hinf hrange (hFcard.trans hinf)
    obtain ⟨H, i, hH, hi, hcardH, hcover⟩ :=
      exists_strong_hull_exact_card K D.lam0 hls0 hinf B hB hBcard covered hcovle
    have himg : ∀ a, ∃ b, i b = copy a := fun a => hcover (copy a) (Or.inl ⟨a, rfl⟩)
    let fH := factorEmbedding (L := K.τ) copy i himg
    have hfHcomp : i.comp fH = copy := factorEmbedding_comp (L := K.τ) copy i himg
    have hfH : K.Strong fH := K.coherence fH copy i hcopy hi hfHcomp
    have hcovF : ∀ a ∈ F, ∃ b, i b = a := fun a ha => hcover a (Or.inr ha)
    let FH := pullList (⇑i) F hcovF
    have hFH : FH.map i = F := pullList_map (⇑i) F hcovF
    have hface : i.comp fH = copy := hfHcomp
    have hprodH : D.productCopies H fH FH :=
      hF.product H fH i FH hH hfH hi hcardH hface hFH
    have hgi : K.Strong (g.comp i) := K.strong_trans i g hi hg
    have hprodN : D.productCopies N ((g.comp i).comp fH) (FH.map (g.comp i)) :=
      (hD.map_strong H N fH (g.comp i) FH hH hN hfH hgi).mp hprodH
    have hlist : FH.map (g.comp i) = F.map g := by
      calc
        FH.map (g.comp i) = (FH.map i).map g := by simp [List.map_map, Function.comp]
        _ = F.map g := by simp [hFH]
    have hfaceN : (g.comp i).comp fH = g.comp copy := by
      rw [show (g.comp i).comp fH = g.comp (i.comp fH) from rfl, hface]
    have hprodImg : D.productCopies N (g.comp copy) (F.map g) := by
      simpa [hfaceN, hlist] using hprodN
    have hiff := hD.map_strong N0 N f gN ys hN0 hN hf hgN
    have hright : D.productCopies N (gN.comp f) (ys.map gN) := by
      simpa [hcomp, hmap] using hprodImg
    exact hiff.mpr hright

end
end AEC
