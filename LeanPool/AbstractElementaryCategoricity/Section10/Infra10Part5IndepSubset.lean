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
A subset of an independent set of points is independent.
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

private theorem map_filter_pull {α β : Type u} (e : α → β)
    (p : β → Prop) [DecidablePred p] (l : List β) (h : ∀ a ∈ l, ∃ c, e c = a) :
    ((pullList e l h).filter (fun b => p (e b))).map e = l.filter p := by
  induction l with
  | nil => simp [pullList]
  | cons a as ih =>
    have ha : a ∈ a :: as := by simp
    simp only [pullList]
    have hspec := Classical.choose_spec (h a ha)
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.filter_cons]
    by_cases hp : p a
    · simp [hp, hspec, htail]
    · simp [hp, hspec, htail]

theorem infra_10_5_indep_subset (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (_hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    {A B : Set M.carrier} (hAB : A ⊆ B) (hB : pointIndep D M incl B) :
    pointIndep D M incl A := by
  classical
  obtain ⟨ys, hI, hys⟩ := hB
  let zs := ys.filter (fun z => z ∈ A)
  have hsubl : zs.Sublist ys := by simp [zs]
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  refine ⟨zs, ?_, ?_⟩
  · refine ⟨hI.nodup.sublist hsubl, ?_, ?_⟩
    · intro a ha
      exact hI.inP a (List.Sublist.subset hsubl ha)
    · intro N f g ws hN hf hg hcardN hcomp hmap
      let covered : Set M.carrier := Set.range g ∪ {z | z ∈ ys}
      have hrange : #(Set.range (⇑g)) ≤ D.lam0 := by
        calc
          #(Set.range (⇑g)) ≤ #(N.carrier) := Cardinal.mk_range_le
          _ = Model.card N := by simp [Model.card]
          _ = D.lam0 := hcardN
      have hyscard : #({z : M.carrier | z ∈ ys} : Set _) ≤ ℵ₀ :=
        le_of_lt (Set.Finite.mk_lt_aleph0 (List.finite_toSet ys))
      have hcovle : #covered ≤ D.lam0 := by
        refine (Cardinal.mk_union_le _ _).trans ?_
        exact Cardinal.add_le_of_le hinf hrange (hyscard.trans hinf)
      obtain ⟨H, e, hHmem, he, hcardH, hcover⟩ :=
        exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hcard covered hcovle
      have himg : ∀ a, ∃ b, e b = g a := fun a => hcover (g a) (Or.inl ⟨a, rfl⟩)
      let g' := factorEmbedding (L := K.τ) g e himg
      have hfac : e.comp g' = g := factorEmbedding_comp (L := K.τ) g e himg
      have hg' : K.Strong g' := K.coherence g' g e hg he hfac
      have hfH : K.Strong (g'.comp f) := K.strong_trans f g' hf hg'
      have hface : e.comp (g'.comp f) = incl := by
        ext a
        change (e.comp g') (f a) = incl a
        rw [hfac]
        exact congrFun (congrArg DFunLike.coe hcomp) a
      have hcovys : ∀ a ∈ ys, ∃ b, e b = a := fun a ha => hcover a (Or.inr ha)
      let ysH := pullList (⇑e) ys hcovys
      have hysH : ysH.map e = ys := pullList_map (⇑e) ys hcovys
      have hprodH : D.productCopies H (g'.comp f) ysH :=
        hI.product H (g'.comp f) e ysH hHmem hfH he hcardH hface hysH
      let zsH := ysH.filter (fun b => e b ∈ A)
      have hsubH : zsH.Sublist ysH := by
        simp [zsH]
      have hprodZH : D.productCopies H (g'.comp f) zsH :=
        hD.sublist H (g'.comp f) zsH ysH hsubH hprodH
      have hzsH : zsH.map e = zs := by
        simpa [zsH, zs] using map_filter_pull (⇑e) (fun a => a ∈ A) ys hcovys
      have hws : ws.map g' = zsH := by
        apply List.map_injective_iff.mpr e.injective
        calc
          (ws.map g').map e = ws.map (e.comp g') := by simp [List.map_map, Function.comp]
          _ = ws.map g := by simp [hfac]
          _ = zs := hmap
          _ = zsH.map e := hzsH.symm
      exact (hD.map_strong N H f g' ws hN hHmem hf hg').mpr (by simpa [hws] using hprodZH)
  · intro w
    constructor
    · intro hw
      exact List.mem_filter.mpr ⟨(hys w).mp (hAB hw), by simpa using hw⟩
    · intro hw
      exact decide_eq_true_eq.mp (List.mem_filter.mp hw).2

end
end AEC
