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
A product of any finite length over a pointed base is geometrically independent over `P(B)`.
The base list is copied through a `λ₀`-hull. Each later entry is omitted by a strong submodel
containing the base and the earlier entries, so the product step adjoins it to a `λ₀`-hull of
that prefix.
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

private theorem take_succ_get {α : Type u} (l : List α) (n : ℕ) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.get ⟨n, h⟩] := by
  induction l generalizing n with
  | nil => simp at h
  | cons a as ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.take_succ_cons, List.get_cons_succ, List.cons_append]
      exact congrArg (fun t => a :: t) (ih n (Nat.lt_of_succ_lt_succ h))

private theorem exists_get_of_mem_take {α : Type u} {l : List α} {n : ℕ} {z : α}
    (hz : z ∈ l.take n) : ∃ j : Fin l.length, j.val < n ∧ l.get j = z := by
  induction l generalizing n with
  | nil => simp at hz
  | cons a as ih =>
    cases n with
    | zero => simp at hz
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨⟨0, by simp⟩, Nat.succ_pos n, by simp⟩
      · obtain ⟨j, hjn, hj⟩ := ih hz
        refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Nat.succ_lt_succ hjn, ?_⟩
        simpa [List.get_cons_succ] using hj

private theorem base_copies (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (N : Model K.τ)
    (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (hB : K.Mem B.M) (hN : K.Mem N) (hg : K.Strong g)
    (hcard : D.lam0 ≤ Model.card B.M)
    (F : List B.M.carrier) (hF : FiniteIndependent D B.M B.copy F) :
    D.productCopies N (g.comp B.copy) (F.map g) := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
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
  have hprodN : D.productCopies N ((g.comp i).comp fH) (FH.map (g.comp i)) :=
    (hD.map_strong H N fH (g.comp i) FH hH hN hfH hgi).mp hprodH
  have hlist : FH.map (g.comp i) = F.map g := by
    calc
      FH.map (g.comp i) = (FH.map i).map g := by simp [List.map_map, Function.comp]
      _ = F.map g := by simp [hFH]
  have hface : (g.comp i).comp fH = g.comp B.copy := by
    rw [show (g.comp i).comp fH = g.comp (i.comp fH) from rfl, hfHcomp]
  simpa [hface, hlist] using hprodN

private theorem append_copies (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (N : Model K.τ)
    (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (_hB : K.Mem B.M) (hN : K.Mem N) (hg : K.Strong g)
    (hcard : D.lam0 ≤ Model.card B.M)
    (L : List N.carrier) (hL : D.productCopies N (g.comp B.copy) L)
    (z : N.carrier) (hrealz : D.realizes N (g.comp B.copy) z)
    (N' : Model K.τ) (hext : Language.Embedding K.τ N.carrier N'.carrier)
    (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N'.carrier)
    (b : Language.Embedding K.τ B.M.carrier M'.carrier)
    (hN' : K.Mem N') (hM' : K.Mem M') (hhext : K.Strong hext) (hk : K.Strong k)
    (hb : K.Strong b) (hcomm : ∀ x, k (b x) = hext (g x))
    (hpre : ∀ t ∈ L, ∃ y, k y = hext t) (hout : ∀ y, k y ≠ hext z) :
    D.productCopies N (g.comp B.copy) (L ++ [z]) := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  have hM'card : D.lam0 ≤ Model.card M' := by
    simpa [Model.card] using hcard.trans (Cardinal.mk_le_of_injective b.injective)
  have hpre' : ∀ t ∈ L.map hext, ∃ y, k y = t := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hpre a ha
  let preM := pullList (⇑k) (L.map hext) hpre'
  have hpreM : preM.map k = L.map hext := pullList_map (⇑k) (L.map hext) hpre'
  let covered : Set M'.carrier := Set.range (⇑(b.comp B.copy)) ∪ {y | y ∈ preM}
  have hrange : #(Set.range (⇑(b.comp B.copy))) ≤ D.lam0 := by
    calc
      #(Set.range (⇑(b.comp B.copy))) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
      _ = Model.card D.M0 := by simp [Model.card]
      _ = D.lam0 := D.card_eq
  have hpreCard : #({y : M'.carrier | y ∈ preM} : Set _) ≤ ℵ₀ :=
    le_of_lt (Set.Finite.mk_lt_aleph0 (List.finite_toSet preM))
  have hcovle : #covered ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    exact Cardinal.add_le_of_le hinf hrange (hpreCard.trans hinf)
  obtain ⟨H, e, hH, he, hcardH, hcover⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M' hM' hM'card covered hcovle
  have himg : ∀ a, ∃ c, e c = (b.comp B.copy) a :=
    fun a => hcover ((b.comp B.copy) a) (Or.inl ⟨a, rfl⟩)
  let fH := factorEmbedding (L := K.τ) (b.comp B.copy) e himg
  have hfHcomp : e.comp fH = b.comp B.copy :=
    factorEmbedding_comp (L := K.τ) (b.comp B.copy) e himg
  have hbc : K.Strong (b.comp B.copy) := K.strong_trans B.copy b B.copy_strong hb
  have hfH : K.Strong fH := K.coherence fH (b.comp B.copy) e hbc he hfHcomp
  have hcovP : ∀ a ∈ preM, ∃ c, e c = a := fun a ha => hcover a (Or.inr ha)
  let preH := pullList (⇑e) preM hcovP
  have hpreH : preH.map e = preM := pullList_map (⇑e) preM hcovP
  let p := k.comp e
  have hp : K.Strong p := K.strong_trans e k he hk
  have hface : p.comp fH = hext.comp (g.comp B.copy) := by
    ext a
    change k (e (fH a)) = hext (g (B.copy a))
    have h1 : e (fH a) = b (B.copy a) := congrFun (congrArg DFunLike.coe hfHcomp) a
    rw [h1]
    exact hcomm (B.copy a)
  have hlist : preH.map p = L.map hext := by
    calc
      preH.map p = (preH.map e).map k := by simp [p, List.map_map, Function.comp]
      _ = preM.map k := by simp [hpreH]
      _ = L.map hext := hpreM
  have hgincl : K.Strong (g.comp B.copy) := K.strong_trans B.copy g B.copy_strong hg
  have hpush : D.productCopies N' (hext.comp (g.comp B.copy)) (L.map hext) :=
    (hD.map_strong N N' (g.comp B.copy) hext L hN hN' hgincl hhext).mp hL
  have hprodH : D.productCopies H fH preH := by
    have hiff := hD.map_strong H N' fH p preH hH hN' hfH hp
    exact hiff.mpr (by simpa [hface, hlist] using hpush)
  have hrealZ : D.realizes N' (p.comp fH) (hext z) := by
    have hiff := hD.map_strong N N' (g.comp B.copy) hext [z] hN hN' hgincl hhext
    have hright : D.productCopies N' (hext.comp (g.comp B.copy)) [hext z] :=
      hiff.mp (by simpa [D.singleton] using hrealz)
    simpa [hface, D.singleton] using hright
  have hmiss : ∀ c, p c ≠ hext z := fun c => hout (e c)
  have hstep :=
    hD.step H N' fH p preH (hext z) hH hN' hfH hp hcardH hprodH hrealZ hmiss
  have hjoin : preH.map p ++ [hext z] = (L ++ [z]).map hext := by
    simp [hlist, List.map_append]
  have hprod' : D.productCopies N' (hext.comp (g.comp B.copy)) ((L ++ [z]).map hext) := by
    simpa [hface, hjoin] using hstep
  exact (hD.map_strong N N' (g.comp B.copy) hext (L ++ [z]) hN hN' hgincl hhext).mpr hprod'

theorem infra_10_7_from_long (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) {lam : Cardinal.{u}} (hlam : D.lam0 < lam)
    (hls0 : ls K ≤ D.lam0) :
    ∀ (B : PointedModel K D) (N : Model K.τ)
      (g : Language.Embedding K.τ B.M.carrier N.carrier),
      K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
      ∀ xs : List N.carrier, xs ≠ [] → xs.length ≠ 1 →
        (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        IsProductOverBase D B N g xs →
          ∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
            FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs) := by
  intro B N g hB hN hg hBcard xs _hne _hlen hpts hprod F hF
  have hcard : D.lam0 ≤ Model.card B.M := (le_of_lt hlam).trans hBcard
  have hcopies : D.productCopies N (g.comp B.copy) (F.map g ++ xs) := by
    classical
    suffices htake : ∀ n, n ≤ xs.length →
        D.productCopies N (g.comp B.copy) (F.map g ++ xs.take n) by
      simpa [List.take_length] using htake xs.length le_rfl
    intro n hn
    induction n with
    | zero =>
      simpa using base_copies K D hD hls0 B N g hB hN hg hcard F hF
    | succ n ih =>
      have hnlt : n < xs.length := Nat.lt_of_succ_le hn
      have hprefix := ih (Nat.le_of_lt hnlt)
      let i : Fin xs.length := ⟨n, hnlt⟩
      let z := xs.get i
      let L := F.map g ++ xs.take n
      obtain ⟨N', hext, M', k, b, hN', hM', hhext, hk, hb, hcomm, hpre, hout⟩ := hprod.2 i
      have hpreL : ∀ t ∈ L, ∃ y, k y = hext t := by
        intro t ht
        simp only [L, List.mem_append, List.mem_map] at ht
        rcases ht with ⟨a, _, rfl⟩ | ht
        · exact ⟨b a, hcomm a⟩
        · obtain ⟨j, hjn, rfl⟩ := exists_get_of_mem_take ht
          have hji : j < i := by
            rw [Fin.lt_def]
            simpa [i] using hjn
          exact hpre j hji
      have hrealz : D.realizes N (g.comp B.copy) z := hprod.1 z (List.get_mem xs i)
      have hstep := append_copies K D hD hls0 B N g hB hN hg hcard L hprefix z hrealz
        N' hext M' k b hN' hM' hhext hk hb hcomm hpreL hout
      have hjoin : L ++ [z] = F.map g ++ xs.take (n + 1) := by
        have htake : xs.take (n + 1) = xs.take n ++ [z] := by
          simp [z, i]
        simp only [L, htake, List.append_assoc]
      simpa [hjoin] using hstep
  refine ⟨hD.nodup _ _ _ hcopies, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨c, hc, hcEq⟩ | haXs
    · obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := hF.inP c hc
      refine ⟨N0, f0, g.comp g0, b0, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard0, ?_, ?_, hr0⟩
      · rw [show (g.comp g0).comp f0 = g.comp (g0.comp f0) from rfl, hcomp0]
      · simpa [hb0] using hcEq
    · exact hpts a haXs
  · intro N0 f0 g0 ys hN0 hf0 hg0 _hcard0 hface hmap
    exact (hD.map_strong N0 N f0 g0 ys hN0 hN hf0 hg0).mpr (by simpa [hface, hmap] using hcopies)

end
end AEC
