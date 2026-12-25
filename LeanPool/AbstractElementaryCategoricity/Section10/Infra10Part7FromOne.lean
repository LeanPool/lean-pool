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
A singleton product over a pointed base is geometrically independent over `P(B)`.
The point lies outside the base, so the product step adjoins it to a `λ₀`-hull of any
independent list from the base.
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

theorem infra_10_7_from_one (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (N : Model K.τ)
    (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (hB : K.Mem B.M) (hN : K.Mem N) (hg : K.Strong g)
    (hcard : D.lam0 ≤ Model.card B.M)
    (xs : List N.carrier) (hlen : xs.length = 1)
    (hpts : ∀ x ∈ xs, InPointSet D N (g.comp B.copy) x)
    (hprod : IsProductOverBase D B N g xs)
    (F : List B.M.carrier) (hF : FiniteIndependent D B.M B.copy F) :
    FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs) := by
  classical
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨N', hext, M', k, b, _, _, _, hk, _, hcomm, _, hout⟩ := hprod.2 ⟨0, by simp⟩
  have houtB : ∀ y, g y ≠ x := by
    intro y hy
    exact hout (b y) (by simpa [hy] using hcomm y)
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  refine ⟨?_, ?_, ?_⟩
  · exact List.Nodup.append ((List.nodup_map_iff g.injective).mpr hF.nodup)
      (List.nodup_singleton x) (by
        intro z hz hmem
        simp only [List.mem_singleton] at hmem
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hz
        exact houtB c hmem)
  · intro a ha
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨c, hc, hcEq⟩ | haEq
    · obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := hF.inP c hc
      refine ⟨N0, f0, g.comp g0, b0, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard0, ?_, ?_, hr0⟩
      · rw [show (g.comp g0).comp f0 = g.comp (g0.comp f0) from rfl, hcomp0]
      · simpa [hb0] using hcEq
    · simpa [haEq] using hpts x (by simp)
  · intro N0 f0 g0 ys hN0 hf0 hg0 hcard0 hface hmap
    let covered : Set B.M.carrier := Set.range (⇑B.copy) ∪ {z | z ∈ F}
    have hrange : #(Set.range (⇑B.copy)) ≤ D.lam0 := by
      calc
        #(Set.range (⇑B.copy)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
        _ = Model.card D.M0 := by simp [Model.card]
        _ = D.lam0 := D.card_eq
    have hFcard : #({z : B.M.carrier | z ∈ F} : Set _) ≤ ℵ₀ :=
      le_of_lt (Set.Finite.mk_lt_aleph0 (List.finite_toSet F))
    have hcovle : #covered ≤ D.lam0 := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      exact Cardinal.add_le_of_le hinf hrange (hFcard.trans hinf)
    obtain ⟨H, i, hH, hi, hcardH, hcover⟩ :=
      exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M hB hcard covered hcovle
    have himg : ∀ a, ∃ c, i c = B.copy a := fun a => hcover (B.copy a) (Or.inl ⟨a, rfl⟩)
    let fH := factorEmbedding (L := K.τ) B.copy i himg
    have hfHcomp : i.comp fH = B.copy := factorEmbedding_comp (L := K.τ) B.copy i himg
    have hfH : K.Strong fH := K.coherence fH B.copy i B.copy_strong hi hfHcomp
    have hcovF : ∀ a ∈ F, ∃ c, i c = a := fun a ha => hcover a (Or.inr ha)
    let FH := pullList (⇑i) F hcovF
    have hFH : FH.map i = F := pullList_map (⇑i) F hcovF
    have hprodH : D.productCopies H fH FH :=
      hF.product H fH i FH hH hfH hi hcardH hfHcomp hFH
    have hgi : K.Strong (g.comp i) := K.strong_trans i g hi hg
    have hmiss : ∀ c, (g.comp i) c ≠ x := fun c => houtB (i c)
    have hfaceN : (g.comp i).comp fH = g.comp B.copy := by
      rw [show (g.comp i).comp fH = g.comp (i.comp fH) from rfl, hfHcomp]
    have hreal : D.realizes N ((g.comp i).comp fH) x := by
      simpa [hfaceN] using hprod.1 x (by simp)
    have hstep := hD.step H N fH (g.comp i) FH x hH hN hfH hgi hcardH hprodH hreal hmiss
    have hlist : FH.map (g.comp i) ++ [x] = F.map g ++ [x] := by
      calc
        FH.map (g.comp i) ++ [x] = (FH.map i).map g ++ [x] := by
          simp [List.map_map, Function.comp]
        _ = F.map g ++ [x] := by simp [hFH]
    have hprodN : D.productCopies N (g.comp B.copy) (F.map g ++ [x]) := by
      simpa [hfaceN, hlist] using hstep
    have hiff := hD.map_strong N0 N f0 g0 ys hN0 hN hf0 hg0
    exact hiff.mpr (by simpa [hface, hmap] using hprodN)

end
end AEC
