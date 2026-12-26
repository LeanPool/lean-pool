/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalOccGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartEls
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalSuppGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the occurrences of Y_H in the evaluation: terms, vertex sorts and J + W representations.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- The occurrence map of a finite level lands in the vertex sort (3352 "Perform this in all the
finitely many vertex occurrences"; 3354 "Designated entries keep the necessary sorts nonempty"): in
the expanded witness sample its value is an occurrence of `Y` at `v`. -/
theorem ocL_vtx {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (k : ℕ) (v : S.Vertex)
    (ρ : ((W.template.present (G Hc 1 k)).obj v).carrier) :
    Language.Structure.RelMap (SL.vtx v) ![ocL Hc k v ρ] := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, hXd, rX, rZ, rL⟩, -, -, -, hvtx⟩ := SL.expands _ (wit Hc k).mem
  obtain ⟨⟨l1', g1, hg1⟩, rfl⟩ := SL.fs.realize_surjective v ρ
  have hz : ∀ g : G Hc 1 k, ∃ z, cZ z = hv Hc g := fun g => (c1 _).1 g.property.1
  choose z hz using hz
  have hzm : StrictMono (z ∘ g1) := fun a b hab => (l1 _ _).1 (by
    change SL.LtK 1 (cZ (z (g1 a))) (cZ (z (g1 b)))
    rw [hz, hz]; exact hg1 hab)
  have hy : Hull83.hullVal (wit Hc k).v (ocL Hc k v (SL.fs.realize v ⟨l1', g1, hg1⟩)) =
      occ ⟨v, Sm.eZ v (SL.fs.realize v ⟨l1', z ∘ g1, hzm⟩)⟩ := by
    rw [(ocL_spec Hc k).1, ← fun_hv Hc, ← ev1 v l1' _ hzm]
    congr 1
    funext a
    exact (hz (g1 a)).symm
  rw [← emb_rel1 (Hull83.hullEmb (wit Hc k).v), Hull83.hullEmb_apply, hy]
  exact (hvtx v _).2 ⟨_, rfl⟩

/-- English (Lemma 8.3 proof, aec.tex 3364-3366, 3347, 3352): "The evaluation and representation
functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H).
Representation equalities concern fixed finite tuples of terms and therefore hold in actual
homogeneous samples"; "For each element of a chart choose a representing label and its finite list
of positions"; "Perform this in all the finitely many vertex occurrences". For the canonical
construction (`Yo`, `occo`, `toLo`, `eLo`): an occurrence of `Y_I` supported in `s` is a term over
the bundle of `s` in the evaluation, it has its vertex sort, and its `J + W` representation tag and
coordinates are the label and chart positions of its image in `L_I`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the field group `occTerm`/`vtxH`/`repLH`
of `Template83G`, needed by the matching of `infra_83_ba_match_general` (3378). -/
theorem infra_83_eval_rep_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
        (y : Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A SL.pres I hI))) (s : Finset I),
        InSupp83 (FbT Hc) I s (Sum.inr y.1) ((eYo Hc A SL.pres I hI y.1).symm y.2) →
        ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          occo Hc A SL.pres I hI y =
            @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun p => A.seq I hI p.1.val p.2) t) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v y,
        @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.vtx v)
          ![occo Hc A SL.pres I hI ⟨v, y⟩]) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v y,
        ∃ t : SupportTerm (SL.fs.Lab v) (SL.fs.arity v) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I),
          @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.repTag 2 v t.label)
            ![occo Hc A SL.pres I hI ⟨v, y⟩] ∧
          (∀ k : Fin (SL.fs.arity v t.label),
            @Language.Structure.funMap SL.L _ (A.lstr I hI) 1 (SL.coord 2 k)
              ![occo Hc A SL.pres I hI ⟨v, y⟩] =
              Sum.elim (cH Hc A 0 I hI) (cH Hc A 2 I hI) (ofLex (t.pos k))) ∧
          SL.fs.realize v t = (eLo Hc A SL.pres I hI v).symm
            ((toLo Hc A SL.pres I hI).onVertex v y)) := by
  classical
  refine ⟨fun I _ _ _ hI y s hs => ?_, fun I _ _ _ hI v y => ?_, fun I _ _ _ hI v y => ?_⟩
  · obtain ⟨hne, y', hy'⟩ := hs
    obtain ⟨U, ρ, hUs, hρ⟩ := supp_cover Hc 1 I s y.1 y'
    have hy : (eYo Hc A SL.pres I hI y.1).symm y.2 =
        (W.template.onOrder (chι Hc 1 I U)).onVertex y.1 ρ := hy'.symm.trans hρ
    rw [show y = ⟨y.1, y.2⟩ from rfl, occo_spec Hc A SL.pres I hI y.1 U ρ y.2 hy]
    exact Es_term Hc A I hI s U hUs _
  · obtain ⟨U, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I v ((eYo Hc A SL.pres I hI v).symm y)
    let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    rw [occo_spec Hc A SL.pres I hI v U ρ y hρ.symm, emb_rel1]
    exact ocL_vtx Hc _ v ρ
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    obtain ⟨U, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I v ((eYo Hc A SL.pres I hI v).symm y)
    have hocc := occo_spec Hc A SL.pres I hI v U ρ y hρ.symm
    obtain ⟨θ1, h1⟩ := (level_emb Hc U.val.card.pred).2
    obtain ⟨l', g', hg', l'', q, hq, hρ', hσ, htag, hco⟩ := h1.2.1 v ρ
    have hlam := (XY_spec Hc).2 I v _ _ (relZL_of Hc I v U ρ (θ1 v ρ) (h1.2.1 v ρ))
    have hL : (eLo Hc A SL.pres I hI v).symm ((toLo Hc A SL.pres I hI).onVertex v y) =
        (XY Hc).lam I v ((eYo Hc A SL.pres I hI v).symm y) := by
      change (eLo Hc A SL.pres I hI v).symm (eLo Hc A SL.pres I hI v _) = _
      exact Language.Equiv.symm_apply_apply _ _
    have hval : Hull83.hullVal (wit Hc U.val.card.pred).v (ocL Hc _ v ρ) =
        Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a)) := by
      rw [← hρ', (ocL_spec Hc _).1, fun_hv]
    let φ := lexSumEmb83 (chι Hc 0 I U) (chι Hc 2 I U)
    have key : ∀ x : GLk Hc U.val.card.pred, Es Hc A I hI U (qv Hc x) =
        Sum.elim (cH Hc A 0 I hI) (cH Hc A 2 I hI) (ofLex (φ x)) := by
      intro x
      induction x using Lex.rec with | _ x => ?_
      rcases x with x | x
      · exact (cH_spec Hc A 0 I hI U x).symm
      · exact (cH_spec Hc A 2 I hI U x).symm
    refine ⟨⟨l'', φ ∘ q, φ.strictMono.comp hq⟩, ?_, fun a => ?_, ?_⟩
    · rw [hocc, emb_rel1, ← emb_rel1 (Hull83.hullEmb (wit Hc _).v), Hull83.hullEmb_apply, hval]
      exact htag
    · have hq' : Language.Structure.funMap (SL.coord 2 a) ![ocL Hc _ v ρ] = qv Hc (q a) := by
        apply Hull83.hullVal_injective (wit Hc _).v
        rw [← Hull83.hullEmb_apply, ← fun1, Hull83.hullEmb_apply, hval, hco a, hvL_eq]
      rw [hocc, fun1, hq']
      exact key (q a)
    · show SL.fs.realize v ⟨l'', φ ∘ q, _⟩ = _
      rw [hL, ← hρ, hlam, ← hσ, SL.fs.realize_map]

end Charts83G
end AEC
