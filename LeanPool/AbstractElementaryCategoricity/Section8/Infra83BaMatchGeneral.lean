/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmSampleGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmRetGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmChartsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmToAGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmImgGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmMarkGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity: matching a bounded list with an actual sample tuple.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Matching a bounded list with an actual sample tuple** (proof of Lemma 8.3, aec.tex 3372-3383):
for a bounded list `u = (b, c)` of `Y_H` whose entries use at most `q` horizontal indices,
"Take an actual sample homogeneous at these arities, with a horizontal index set containing an order
copy of H. The specified positions match those representing an actual tuple u_* ∈ Y and its images
under the corresponding actual retractions. Choose the sample with order saturation above λ. Extend
the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders.
... The host-order embedding identifies u with u_* and embeds X_H into X. ... We next prove the
stronger assertion needed for isolation: tp(u_*/X) is the free extension of tp(u/X_H)" (here only
the identification `hExt`; (7) is derived in `infra_83_isolation_matched_general`). "The images of
u_* under the λ selected actual retractions belong to the embedded X_H" (`himg`); "The actual
sample pair is all-dominated" (`hIso`). The sample level is in `R` (`SL.expands`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): second piece of
`infra_83_bounded_arity_isolation_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): proved from the pieces
`infra_83_bm_sample_general` (the sample with an order copy of H, homogeneous through arity
`N = 2(q + 2)`: entries use `q` indices, the mark one, a retraction image one more, and comparisons
double this, 3376), `infra_83_bm_charts_general` (the extended chart matches),
`infra_83_bm_toA_general` (the host-order arrows `toA : X_H → X`, `G : L_H → L`),
`infra_83_bm_ret_general` (the distinguished retraction indices), `infra_83_bm_elem_general`
(`u_*`), `infra_83_bm_img_general` (`himg`) and `infra_83_bm_mark_general` (the matched mark is the
sample mark). The identification `hExt` is the common target `L` of `G ∘ (Y_H → L_H)` and
`Y → L` (Definition of `SameGaloisType`); `hIso` is the all-domination of the sample pair
(3385 "The actual sample pair is all-dominated"), reindexed along the mark matching
(`infra_82_isolated_reindex_mark_general`). -/
theorem infra_83_ba_match_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) (q : ℕ)
    (cIdx : Type u) (c : cIdx → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
    (hc : #cIdx < #I) (hq : ∀ k, D.HorizSupport I hI q (c k)) :
    ∃ l, ∃ hl : l ∈ W.eligible, l ∈ R ∧ #I ≤ l ∧
      ∃ (A U : W.Object l hl) (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
          (W.asSystem hl A)) (htoA : W.permitted (X := D.X I hI) (Y := A) toA)
        (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
        (hincl : W.permitted (X := A) (Y := U) incl)
        (ι : Type u) (r : ι → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
        (∀ i, W.permitted (X := U) (Y := A) (r i)) ∧ #ι = #I ∧
        (∀ a : Occurrence K S (W.asSystem hl A),
          Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) ∧
        ∃ dU : D.bIdx I hI ⊕ cIdx → Occurrence K S (W.asSystem hl U),
          #(D.bIdx I hI ⊕ cIdx) < #I ∧
          (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) ∧
          SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (seqJoint (D.b I hI) c))
            ((asTuple incl hincl dU).restrict toA htoA) (Equiv.refl _) (Equiv.refl _) ∧
          IsRelativelyIsolated (uIdx := D.bIdx I hI) (cIdx := cIdx) (asTuple incl hincl dU)
            (Equiv.refl _) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hℵ : ℵ₀ < #I := (D.hTL _ hI).1
  let N := 2 * (q + 2)
  let m := max (max #(D.JH I hI).α #(D.WH I hI).α) #I
  have hJ : #(D.JH I hI).α < Order.succ m :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ m)
  have hW : #(D.WH I hI).α < Order.succ m :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ m)
  obtain ⟨B⟩ := infra_83_bm_sample_general D.toEvalCol83G I hI N (Order.succ m)
  obtain ⟨E, hElab⟩ := ExpWit83.ofExpands hSL harr B.adm
  obtain ⟨φJ, φW, hm⟩ := infra_83_bm_charts_general D I hI N (by omega) _ B E hJ hW
  obtain ⟨toA, htoA, G, hG, -, hGdef, hcomm⟩ :=
    infra_83_bm_toA_general W hpack harr hcompIso D hLS hSL I hI E hElab φJ φW
  obtain ⟨jdx, hjinj, hjdx⟩ := infra_83_bm_ret_general D.toEvalCol83G I hI N _ B E (by omega)
  obtain ⟨σ, hσ⟩ := infra_83_bm_mark_general D I hI N _ B E (by omega)
  have hcs : ∀ k, ∃ s : Finset I, s.Nonempty ∧ s.card ≤ q ∧
      InSupp83 D.F I s (Sum.inr (c k).1) ((D.eY I hI (c k).1).symm (c k).2) := by
    intro k
    obtain ⟨s, hne, hcard, x, hx⟩ := hq k
    refine ⟨s, ?_, hcard, hne, x, ?_⟩
    · obtain ⟨⟨a, ha⟩⟩ := hne
      exact ⟨a, ha⟩
    · rw [← hx]
      exact ((D.eY I hI _).symm_apply_apply _).symm
  have hcm : ∀ k, ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj (c k).1).carrier,
      G.onVertex (c k).1 ((D.toLH I hI).onVertex (c k).1 (c k).2) =
        E.Sm.toL.onVertex (c k).1 ys ∧
      ∀ i, ∃ x, toA.onVertex (c k).1 x = (E.AR.retr (jdx i)).onVertex (c k).1 ys := by
    intro k
    obtain ⟨s, hne, hcard, hs⟩ := hcs k
    obtain ⟨ys, h1, h2⟩ :=
      infra_83_bm_elem_general D I hI N _ B E φJ φW hm G hGdef (c k) s hne (by omega) hs
    exact ⟨ys, h1, infra_83_bm_img_general D I hI N _ B E φJ φW hm G hGdef toA hcomm jdx hjdx
      (c k) s hne (by omega) hs ys h2⟩
  have hbm : ∀ k, ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj (D.b I hI k).1).carrier,
      E.Sm.M.b (σ k) = ⟨(D.b I hI k).1, ys⟩ ∧
      G.onVertex (D.b I hI k).1 ((D.toLH I hI).onVertex (D.b I hI k).1 (D.b I hI k).2) =
        E.Sm.toL.onVertex (D.b I hI k).1 ys ∧
      ∀ i, ∃ x, toA.onVertex (D.b I hI k).1 x = (E.AR.retr (jdx i)).onVertex (D.b I hI k).1 ys := by
    intro k
    have hs := D.markSupp I hI k {i0} (Finset.singleton_nonempty i0)
    have h1c : ({i0} : Finset I).card = 1 := Finset.card_singleton i0
    obtain ⟨ys, h1, h2⟩ := infra_83_bm_elem_general D I hI N _ B E φJ φW hm G hGdef (D.b I hI k)
      {i0} (Finset.singleton_nonempty i0) (by omega) hs
    exact ⟨ys, hσ k {i0} (Finset.singleton_nonempty i0) (by omega) ys h2, h1,
      infra_83_bm_img_general D I hI N _ B E φJ φW hm G hGdef toA hcomm jdx hjdx (D.b I hI k) {i0}
        (Finset.singleton_nonempty i0) (by omega) hs ys h2⟩
  choose ys hys using hcm
  have hIl : #I ≤ E.Sm.M.μ := (Cardinal.mk_le_of_injective hjinj).trans E.AR.index_card.le
  refine ⟨E.Sm.M.μ, E.Sm.M.hμ, by rw [E.Sm.level]; exact E.hμR, hIl, E.Sm.M.X, E.Sm.M.Y, toA, htoA,
    E.Sm.M.incl, E.Sm.M.incl_arrow, I, fun i => E.AR.retr (jdx i), fun i => E.AR.retr_arrow _, rfl,
    fun a => ?_, seqJoint (fun k => E.Sm.M.b (σ k)) (fun k => ⟨(c k).1, ys k⟩), ?_, ?_, ?_, ?_⟩
  · have := E.AR.almost_id a
    exact Finite.of_injective
      (fun i => (⟨jdx i.val, i.property⟩ : {j : E.AR.index //
        (E.AR.retr j).onVertex a.1 (E.Sm.M.incl.onVertex a.1 a.2) ≠ a.2}))
      (fun x y h => Subtype.ext (hjinj (congrArg Subtype.val h)))
  · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    refine Cardinal.add_lt_of_lt hℵ.le ?_ hc
    obtain ⟨e, -⟩ := D.hmarkC I hI
    have : Finite (D.bIdx I hI) := Finite.of_equiv _ e.symm
    exact (Cardinal.mk_lt_aleph0 _).trans hℵ
  · rintro i (k | k)
    · obtain ⟨y, he, -, himg⟩ := hbm k
      change ∃ x, toA.onVertex (E.Sm.M.b (σ k)).1 x =
        (E.AR.retr (jdx i)).onVertex (E.Sm.M.b (σ k)).1 (E.Sm.M.b (σ k)).2
      rw [he]
      exact himg i
    · exact (hys k).2 i
  · refine ⟨_, E.Sm.M.hμ, E.Sm.L, SystemArrow.comp (D.toLH I hI) G, E.Sm.toL,
      W.comp _ _ (hLS.1 I hI).2 hG, E.Sm.toL_arrow, fun v => ?_, ?_⟩
    · apply Language.Embedding.ext
      intro x
      exact hcomm v x
    · rintro (k | k)
      · obtain ⟨y, he, h1, -⟩ := hbm k
        change (⟨(D.b I hI k).1, G.onVertex _ ((D.toLH I hI).onVertex _ (D.b I hI k).2)⟩ :
            Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) =
          ⟨(E.Sm.M.b (σ k)).1, E.Sm.toL.onVertex _ (E.Sm.M.b (σ k)).2⟩
        rw [he, h1]
      · change (⟨(c k).1, G.onVertex _ ((D.toLH I hI).onVertex _ (c k).2)⟩ :
            Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) = ⟨(c k).1, E.Sm.toL.onVertex _ (ys k)⟩
        rw [(hys k).1]
  · exact infra_82_isolated_reindex_mark_general E.Sm.M.incl E.Sm.M.incl_arrow σ E.Sm.M.b _
      (E.Sm.M.dominated cIdx _ (hc.trans_le hIl))

end
end AEC
