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
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmChartsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmToAGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkLocateGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkTransportGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkSampleGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkJoinGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity: the mark realizes the prescribed type.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The mark realizes `p_{X_H}`** (proof of Lemma 8.3, aec.tex 3379): "The host-order embedding
identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the
mark in Y_H realizes p_{X_H}." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): first
piece of `infra_83_bounded_arity_isolation_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the identification `realEq` is produced
here (3372 "The mixed stationary prescription first shows that the mark in Y_H realizes
p_{X_H}"), no longer a field of the evaluated template.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hamR` is amalgamation on the sample
levels (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"; aec.tex 3339 "on a
further class of sufficiently closed eligible levels"). `realEq` is read off the located `σ`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hSL` is the fixed-data hypothesis of
`infra_83_bm_toA_general` (aec.tex 2103 "Fixed distinguished data are included in this request").
interpretation (not a repair of the English proof): 3379 "The host-order embedding identifies u
with u_*" is `G : L_H → L` from `infra_83_bm_toA_general` (3378 "Extend the partial matches to
embeddings of the entire orders J_H, W_H"). -/
theorem infra_83_ba_mark_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    (hamR : ∀ μ (_hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) :
    ∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _) := by
  classical
  let N : ℕ := 2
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
  obtain ⟨σ, hloc⟩ :=
    infra_83_ba_mark_locate_general D hLS I hI N (by omega) _ B E φJ φW hm G hGdef
  have htr :=
    infra_83_ba_mark_transport_general D hLS I hI E toA htoA G hG hcomm σ hloc
  have hsam := infra_83_ba_mark_sample_general D I hI E toA htoA σ
  exact infra_83_ba_mark_join_general hpack hamR D hLS I hI E toA htoA σ htr hsam
    ((hTA (D.X I hI) E.Sm.M.X toA htoA).1)

end
end AEC
