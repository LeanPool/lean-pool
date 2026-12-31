/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalOccGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the mark of Y_H, carried by the order maps and named by closed terms.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- The designated mark entry `j` as an element of the hull of level `k`. -/
noncomputable def kap (k : ℕ) (j : Fin P.n) : HullK Hc k :=
  Language.Structure.funMap (SL.markC j) (fun i : Fin 0 => i.elim0)

theorem kap_hullMap {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (j : Fin P.n) :
    Hull83.hullMap (Prod.map e id) (tp Hc k l e) (kap Hc k j) = kap Hc l j := by
  rw [← Hull83.hullMapEmb_apply, kap, (Hull83.hullMapEmb _ _).map_fun, kap]
  exact congrArg _ (Subsingleton.elim _ _)

/-- **The designated mark entries lie in every hull** (3354 "Designated entries"; 3365
"Representation equalities concern fixed finite tuples of terms and therefore hold in actual
homogeneous samples"): in the expanded witness sample of level `k` the constant `markC j` names
a mark occurrence, whose `Z`-representation positions are hull chart positions. -/
theorem level_mark (k : ℕ) (j : Fin P.n) :
    ∃ (w : S.Vertex) (ρ : ((W.template.present (G Hc 1 k)).obj w).carrier),
      ocL Hc k w ρ = kap Hc k j := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, -, -, rZ, rL⟩, -, -, hmC, -⟩ := SL.expands _ (wit Hc k).mem
  set o := Sm.M.b ((Sm.M.realEq.trans (P.arity Sm.M.hμ Sm.M.X)).symm j)
  have hTh : Hull83.hullVal (wit Hc k).v (kap Hc k j) = occ o := by
    rw [← Hull83.hullEmb_apply, kap, (Hull83.hullEmb (wit Hc k).v).map_fun, ← hmC j]
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨t, -, hco, -, hreal⟩ := rZ o.1 o.2
  have hd : ∀ a : Fin (SL.fs.arity o.1 t.label), Hull83.hullVal (wit Hc k).v
      (Language.Structure.funMap (SL.coord 1 a) ![kap Hc k j]) = cZ (t.pos a) := by
    intro a
    rw [← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun, ← hco a]
    congr 1
    funext i
    fin_cases i
    exact hTh
  let c : Fin (SL.fs.arity o.1 t.label) → G Hc 1 k := fun a =>
    ⟨Language.Structure.funMap (SL.coord 1 a) ![kap Hc k j],
      ⟨(c1 _).2 ⟨t.pos a, (hd a).symm⟩, fun h => absurd h (by decide)⟩⟩
  have hc : StrictMono c := fun a b hab => by
    change SL.LtK 1 (hv Hc (c a)) (hv Hc (c b))
    unfold SampleLangData83G.LtK
    rw [show hv Hc (c a) = cZ (t.pos a) from hd a, show hv Hc (c b) = cZ (t.pos b) from hd b]
    exact (l1 _ _).2 (t.increasing hab)
  refine ⟨o.1, SL.fs.realize o.1 ⟨t.label, c, hc⟩, ?_⟩
  apply Hull83.hullVal_injective (wit Hc k).v
  rw [(ocL_spec Hc k).1, hTh, ← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun]
  have e : (Hull83.hullEmb (wit Hc k).v) ∘ (fun a => (c a).val) = cZ ∘ t.pos := funext hd
  rw [e, ev1 o.1 t.label t.pos t.increasing, hreal, Language.Equiv.apply_symm_apply]

variable (A : EvalCol83G SL Hc)

/-- The designated mark entry `j` in the evaluation. -/
noncomputable def kapE (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (j : Fin P.n) : A.EH I hI :=
  @Language.Structure.funMap SL.L _ (A.lstr I hI) 0 (SL.markC j) (fun i : Fin 0 => i.elim0)

theorem Es_kap (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) (j : Fin P.n) : Es Hc A I hI s (kap Hc _ j) = kapE Hc A I hI j := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  rw [kap, (Es Hc A I hI s).map_fun, kapE]
  exact congrArg _ (Subsingleton.elim _ _)

variable {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ =>
  IsPadded J))

/-- The order maps of the charts on supports (`OCol83.colMap_iota`), read on `F` (any chart kind
`t`). -/
theorem chMap_chι {t : Fin 3} {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I]
    [Nonempty J]
    (f : I ↪o J) (u : OCol83.Idx I) (v : S.Vertex) ρ :
    (W.template.onOrder (chMap Hc t f)).onVertex v ((W.template.onOrder (chι Hc t I u)).onVertex
      v ρ) =
      (W.template.onOrder (chι Hc t J (imageIndex f u))).onVertex v
        ((W.template.onOrder (hG Hc t (indexCast f u))).onVertex v ρ) := by
  rw [← W.template.onOrder_comp, ← W.template.onOrder_comp]
  rfl

/-- The mark entry `j` of `Y_I`: the occurrence named by `markC j`. -/
theorem mark_exists (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (j : Fin P.n) : ∃ o, occo Hc A N I hI o = kapE Hc A I hI j := by
  let u : OCol83.Idx I := ⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩
  obtain ⟨w, ρ, hρ⟩ := level_mark Hc u.val.card.pred j
  refine ⟨⟨w, eYo Hc A N I hI w ((W.template.onOrder (chι Hc 1 I u)).onVertex w ρ)⟩, ?_⟩
  rw [occo_spec Hc A N I hI w u ρ _ (Language.Equiv.symm_apply_apply _ _), hρ, Es_kap]

/-- Read the designated tuple of the marked pair from its chart presentation. -/
noncomputable def bo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (k : ULift.{u} (Fin P.n)) : Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)) :=
  (mark_exists Hc A N I hI k.down).choose

theorem bo_spec (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (k : ULift.{u} (Fin P.n)) : occo Hc A N I hI (bo Hc A N I hI k) = kapE Hc A I hI k.down :=
  (mark_exists Hc A N I hI k.down).choose_spec

theorem bo_unique (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (k : ULift.{u} (Fin P.n)) o (h : occo Hc A N I hI o = kapE Hc A I hI k.down) :
    bo Hc A N I hI k = o :=
  (infra_83_eval_occ_general Hc A N).1 I hI ((bo_spec Hc A N I hI k).trans h.symm)

/-- English (Lemma 8.3 proof): 3346 "... the inclusions, and the mark"; 3354 "Designated entries
keep the necessary sorts nonempty"; 3309 "An arrow is a commuting pair of componentwise strong
embeddings taking the mark to the mark". The mark entry `j` of `Y_I` is the occurrence named by the
designated constant `markC j` (it lies in the term hull of every finite support: `level_mark`); the
order maps `F^b(f)` carry it to the mark entry `j` (`hmark`), and it lies in the value on every
nonempty finite suborder (`markSupp`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): about the constructed occurrence map
`occo` of `infra_83_eval_occ_general` instead of an arbitrary `occH` (for an arbitrary map the
statement is false).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `realEq` moved to the bounded-arity stage
(`infra_83_ba_mark_general`; 3372 "The mixed stationary prescription first shows that the mark in
Y_H realizes p_{X_H}").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the clause "the mark relation of `EH` holds
exactly at the mark" is replaced by "the mark entries are the values of the designated constants"
(`markC`): `EH` may have elements outside every term hull, on which nothing controls the mark
relation, while the constants are what the later stages use (3354). -/
theorem infra_83_eval_mark_general :
    ∃ (bIdx : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ A.T),
      Type u)
      (b : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        bIdx I hI → Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI))),
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
        [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : bIdx I hI ≃ bIdx J hJ, ∀ k,
          b J hJ (σ k) = ⟨(b I hI k).1, eYo Hc A N J hJ _
            (((FbT Hc).onOrder f).onVertex (Sum.inr _) ((eYo Hc A N I hI _).symm (b I hI k).2))⟩) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        ∃ e : bIdx I hI ≃ Fin P.n, ∀ k, occo Hc A N I hI (b I hI k) =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) 0 (SL.markC (e k)) (fun i : Fin 0 =>
            i.elim0)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        ∀ k (s : Finset I), s.Nonempty →
        InSupp83 (FbT Hc) I s (Sum.inr (b I hI k).1) ((eYo Hc A N I hI _).symm (b I hI k).2)) := by
  classical
  refine ⟨fun _ _ _ _ _ => ULift.{u} (Fin P.n), bo Hc A N, ?_, fun I _ _ _ hI =>
    ⟨Equiv.ulift, fun k => bo_spec Hc A N I hI k⟩, ?_⟩
  · intro I J _ _ _ _ _ _ f hI hJ
    refine ⟨Equiv.refl _, fun k => bo_unique Hc A N J hJ k _ ?_⟩
    have hk := bo_spec Hc A N I hI k
    generalize bo Hc A N I hI k = o at hk ⊢
    obtain ⟨w, y⟩ := o
    obtain ⟨u, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I w ((eYo Hc A N I hI w).symm y)
    rw [occo_spec Hc A N I hI w u ρ y hρ.symm, ← Es_kap Hc A I hI u] at hk
    let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    have hk' := (Es Hc A I hI u).injective hk
    refine (occo_spec Hc A N J hJ w (imageIndex f u)
      ((W.template.onOrder (hG Hc 1 (indexCast f u))).onVertex w ρ) _ ?_).trans ?_
    · refine ((eYo Hc A N J hJ w).symm_apply_apply _).trans ?_
      change (W.template.onOrder (chMap Hc 1 f)).onVertex w ((eYo Hc A N I hI w).symm y) = _
      rw [← hρ, chMap_chι]
    · rw [ocL_map, hk', kap_hullMap, Es_kap]
  · intro I _ _ _ hI k s hs
    let Is := {a // a ∈ s}
    have : Nonempty Is := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    let u : OCol83.Idx Is := ⟨Finset.univ, Finset.univ_nonempty⟩
    obtain ⟨w, ρ, hρ⟩ := level_mark Hc u.val.card.pred k.down
    let x := (W.template.onOrder (chι Hc 1 Is u)).onVertex w ρ
    let y := eYo Hc A N I hI w ((W.template.onOrder (chMap Hc 1 (OrderEmbedding.subtype (· ∈
      s)))).onVertex w x)
    have hb : bo Hc A N I hI k = ⟨w, y⟩ := by
      refine bo_unique Hc A N I hI k _ ((occo_spec Hc A N I hI w
        (imageIndex (OrderEmbedding.subtype (· ∈ s)) u)
        ((W.template.onOrder (hG Hc 1 (indexCast (OrderEmbedding.subtype (· ∈ s)) u))).onVertex w ρ)
        _ ((Language.Equiv.symm_apply_apply _ _).trans (chMap_chι Hc _ u w ρ))).trans ?_)
      rw [ocL_map, hρ, kap_hullMap, Es_kap]
    change InSupp83 (FbT Hc) I s (Sum.inr (bo Hc A N I hI k).1)
      ((eYo Hc A N I hI _).symm (bo Hc A N I hI k).2)
    rw [hb]
    exact ⟨‹_›, x, (Language.Equiv.symm_apply_apply _ _).symm⟩

end Charts83G
end AEC
