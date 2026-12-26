/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalMarkGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the retractions of the evaluation and their supports.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

section Pieces

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- **Both chart representations of a hull element of `X`** (3347 "For each element of a chart
choose a representing label and its finite list of positions"; 3365 "Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"): a hull
element naming an occurrence of `X` at vertex `v` is the `X`-chart evaluation of hull `J`-positions
and the `Y`-chart evaluation of hull `Z`-positions. -/
theorem level_rep (k : ℕ) (v : S.Vertex) (h : HullK Hc k)
    (hvt : Language.Structure.RelMap (SL.vtx v) ![Hull83.hullVal (wit Hc k).v h])
    (hX : Language.Structure.RelMap SL.isX ![Hull83.hullVal (wit Hc k).v h]) :
    ∃ (l : SL.fs.Lab v) (g : Fin (SL.fs.arity v l) → G Hc 0 k) (_hg : StrictMono g)
      (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (_hg' : StrictMono g'),
      Language.Structure.funMap (SL.evalFn 0 v l) (fun a => (g a).val) = h ∧
      Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).val) = h := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, hXd, rX, rZ, rL⟩, -, -, -, hvtx⟩ := SL.expands _ (wit Hc k).mem
  obtain ⟨y, hy⟩ := (hvtx v _).1 hvt
  obtain ⟨w, x, hx⟩ := (hXd _).1 hX
  obtain ⟨rfl, -⟩ := Sigma.mk.inj (hocc (hy.symm.trans hx))
  obtain ⟨t, -, hco, -, hreal⟩ := rX v x
  obtain ⟨t', -, hco', -, hreal'⟩ := rZ v (Sm.M.incl.onVertex v x)
  have hd : ∀ a : Fin (SL.fs.arity v t.label), Hull83.hullVal (wit Hc k).v
      (Language.Structure.funMap (SL.coord 0 a) ![h]) = cJ (t.pos a) := by
    intro a
    rw [← fun_hv Hc, ← hco a]
    congr 1
    funext i
    fin_cases i
    exact hx
  have hd' : ∀ a : Fin (SL.fs.arity v t'.label), Hull83.hullVal (wit Hc k).v
      (Language.Structure.funMap (SL.coord 1 a) ![h]) = cZ (t'.pos a) := by
    intro a
    rw [← fun_hv Hc, ← hco' a]
    congr 1
    funext i
    fin_cases i
    exact hx
  let g : Fin (SL.fs.arity v t.label) → G Hc 0 k := fun a =>
    ⟨Language.Structure.funMap (SL.coord 0 a) ![h],
      ⟨(c0 _).2 ⟨t.pos a, (hd a).symm⟩, fun h => absurd h (by decide)⟩⟩
  let g' : Fin (SL.fs.arity v t'.label) → G Hc 1 k := fun a =>
    ⟨Language.Structure.funMap (SL.coord 1 a) ![h],
      ⟨(c1 _).2 ⟨t'.pos a, (hd' a).symm⟩, fun h => absurd h (by decide)⟩⟩
  have hg : StrictMono g := fun a b hab => by
    change SL.LtK 0 (hv Hc (g a)) (hv Hc (g b))
    unfold SampleLangData83G.LtK
    rw [show hv Hc (g a) = cJ (t.pos a) from hd a, show hv Hc (g b) = cJ (t.pos b) from hd b]
    exact (l0 _ _).2 (t.increasing hab)
  have hg' : StrictMono g' := fun a b hab => by
    change SL.LtK 1 (hv Hc (g' a)) (hv Hc (g' b))
    unfold SampleLangData83G.LtK
    rw [show hv Hc (g' a) = cZ (t'.pos a) from hd' a, show hv Hc (g' b) = cZ (t'.pos b) from hd' b]
    exact (l1 _ _).2 (t'.increasing hab)
  refine ⟨t.label, g, hg, t'.label, g', hg', ?_, ?_⟩
  · apply Hull83.hullVal_injective (wit Hc k).v
    rw [← fun_hv Hc]
    have e : (fun a => Hull83.hullVal (wit Hc k).v (g a).val) = cJ ∘ t.pos := funext hd
    rw [e, ev0 v t.label t.pos t.increasing, hreal, Language.Equiv.apply_symm_apply, hx]
  · apply Hull83.hullVal_injective (wit Hc k).v
    rw [← fun_hv Hc]
    have e : (fun a => Hull83.hullVal (wit Hc k).v (g' a).val) = cZ ∘ t'.pos := funext hd'
    rw [e, ev1 v t'.label t'.pos t'.increasing, hreal', Language.Equiv.apply_symm_apply, hx]

/-- The retraction-index entry at position `a` of the hull of level `k`. -/
noncomputable def rv (k : ℕ) (a : Fin (k + 1)) : HullK Hc k :=
  Quotient.mk _ (Language.Term.var (a, SL.retSlot))

/-- The hull element `r_i(ρ)` (3348 "an evaluation function for a family r_i: Y → X"). -/
noncomputable def retH (k : ℕ) (a : Fin (k + 1)) (v : S.Vertex)
    (ρ : ((W.template.present (G Hc 1 k)).obj v).carrier) : HullK Hc k :=
  Language.Structure.funMap (SL.retFn v) ![rv Hc k a, ocL Hc k v ρ]

/-- **`r_i(ρ)` names an occurrence of `X` at vertex `v`** (3348; 3361 "a sequence of distinct
retraction indices"): the `retSlot` entries of the witness bundle are retraction indices
(`slotθ`), and `retFn` at a retraction index sends `Y` into `X`. -/
theorem retH_rel (k : ℕ) (a : Fin (k + 1)) (v : S.Vertex)
    (ρ : ((W.template.present (G Hc 1 k)).obj v).carrier) :
    Language.Structure.RelMap (SL.vtx v) ![Hull83.hullVal (wit Hc k).v (retH Hc k a v ρ)] ∧
      Language.Structure.RelMap SL.isX ![Hull83.hullVal (wit Hc k).v (retH Hc k a v ρ)] := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, hXd, rX, rZ, rL⟩, -, ⟨AR, ix, -, hret, hisR⟩, -, hvtx⟩ :=
      SL.expands _ (wit Hc k).mem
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
  obtain ⟨i, hi⟩ := (hisR _).1 (((SL.realize_slotθ SL.retSlot ((wit Hc k).v (a, SL.retSlot))).1
    (Hull83.witB_realize Hc.hJ Hc.hθ k a SL.retSlot)).2.2.2 rfl)
  have hval : Hull83.hullVal (wit Hc k).v (retH Hc k a v (SL.fs.realize v ⟨l1', g1, hg1⟩)) =
      occ ⟨v, Sm.M.incl.onVertex v ((AR.retr i).onVertex v
        (Sm.eZ v (SL.fs.realize v ⟨l1', z ∘ g1, hzm⟩)))⟩ := by
    rw [retH, ← fun_hv Hc, ← hret i v]
    congr 1
    funext j
    fin_cases j
    · exact hi.symm
    · exact hy
  rw [hval]
  exact ⟨(hvtx v _).2 ⟨_, rfl⟩, (hXd _).2 ⟨v, _, rfl⟩⟩

/-- **The finite supports of a point given on a suborder** (helper; 3374 "Coordinate functions and
representations preserve finite support"): a point of `F(Ch_t s)` pushed to `F(Ch_t I)` comes
from one finite level over a support contained in `s`. -/
theorem supp_cover (t : Fin 3) (I : Type u) [LinearOrder I] [Nonempty I] (s : Finset I)
    [Nonempty {a // a ∈ s}] (v : S.Vertex)
    (y : ((W.template.present (Ch Hc t {a // a ∈ s})).obj v).carrier) :
    ∃ (U : OCol83.Idx I) (ρ : ((W.template.present (G Hc t U.val.card.pred)).obj v).carrier),
      U.val ⊆ s ∧ (W.template.onOrder (chMap Hc t (OrderEmbedding.subtype (· ∈ s)))).onVertex v y =
        (W.template.onOrder (chι Hc t I U)).onVertex v ρ := by
  obtain ⟨u, ρ, rfl⟩ := OCol83.template_cover W.template SL.fs (hG Hc t) (hG_id Hc t) (hG_comp Hc t)
    {a // a ∈ s} v y
  refine ⟨imageIndex (OrderEmbedding.subtype (· ∈ s)) u, _, fun x hx => ?_, chMap_chι Hc _ u v ρ⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
  exact a.property

/-- **A point over a support inside `s` lies in the value on `s`** (helper; converse of
`supp_cover`). -/
theorem supp_of_cover (t : Fin 3) (I : Type u) [LinearOrder I] [Nonempty I] (s : Finset I)
    (v : S.Vertex) (U : OCol83.Idx I) (hU : U.val ⊆ s)
    (ρ : ((W.template.present (G Hc t U.val.card.pred)).obj v).carrier) :
    ∃ (_ : Nonempty {a // a ∈ s}) (y : ((W.template.present (Ch Hc t {a // a ∈ s})).obj v).carrier),
      (W.template.onOrder (chMap Hc t (OrderEmbedding.subtype (· ∈ s)))).onVertex v y =
        (W.template.onOrder (chι Hc t I U)).onVertex v ρ := by
  classical
  have hne : Nonempty {a // a ∈ s} := ⟨⟨U.property.choose, hU U.property.choose_spec⟩⟩
  refine ⟨hne, ?_⟩
  let U' : OCol83.Idx {a // a ∈ s} := ⟨U.val.subtype (· ∈ s), by
    obtain ⟨x, hx⟩ := U.property
    exact ⟨⟨x, hU hx⟩, Finset.mem_subtype.2 hx⟩⟩
  obtain ⟨U'', hU''⟩ : ∃ U'' : OCol83.Idx {a // a ∈ s},
      imageIndex (OrderEmbedding.subtype (· ∈ s)) U'' = U := by
    refine ⟨U', Subtype.ext (Finset.ext fun x => ?_)⟩
    simp only [imageIndex, Finset.mem_map, U', Finset.mem_subtype]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hx => ⟨⟨x, hU hx⟩, hx, rfl⟩⟩
  subst hU''
  obtain ⟨⟨l, g, hg⟩, rfl⟩ := SL.fs.realize_surjective v ρ
  let e := indexCast (OrderEmbedding.subtype (· ∈ s)) U''
  let e' : Fin ((imageIndex (OrderEmbedding.subtype (· ∈ s)) U'').val.card.pred + 1) ↪o
      Fin (U''.val.card.pred + 1) :=
    (Fin.castOrderIso (congrArg (fun n : ℕ => n.pred + 1)
      (imageIndex_card (OrderEmbedding.subtype (· ∈ s)) U''))).toOrderEmbedding
  have hee : e'.trans e = idEmb := by
    ext a
    simp [e, e', indexCast, idEmb]
  have hinv : ∀ p, hG Hc t e (hG Hc t e' p) = p := fun p => by
    rw [← hG_comp, hee, hG_id]
  refine ⟨(W.template.onOrder (chι Hc t {a // a ∈ s} U'')).onVertex v
    (SL.fs.realize v ⟨l, hG Hc t e' ∘ g, (hG Hc t e').strictMono.comp hg⟩), ?_⟩
  rw [chMap_chι, SL.fs.realize_map]
  congr 2
  exact SupportTerm.ext rfl (heq_of_eq (funext fun a => hinv (g a)))

variable (A : EvalCol83G SL Hc)
variable {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ =>
  IsPadded J))

theorem Es_rv (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (U : OCol83.Idx I) (a : Fin (U.val.card.pred + 1)) :
    Es Hc A I hI U (rv Hc _ a) =
      A.seq I hI (U.val.orderEmbOfFin (card_succ_pred U) a) SL.retSlot := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  change Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI U) (rv Hc _ a)) = _
  rw [rv, Hull83.hullMap_mk, Hull83.hullVal_mk]
  rfl

/-- **`r_i` at one support** (3376 "The positions representing r_i(u) in J_H, for the λ
distinguished retraction indices, require only the additional index i"): for `i ∈ U` and a point
`ρ` of `Y` over `U`, the evaluation of `retFn` at the `i`-th retraction index is the occurrence of
the inclusion of a point of `X` over the same support `U`. -/
theorem ret_at (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (i : I) (v : S.Vertex) (U : OCol83.Idx I) (hiU : i ∈ U.val)
    (ρ : ((W.template.present (G Hc 1 U.val.card.pred)).obj v).carrier) :
    ∃ ρ0 : ((W.template.present (G Hc 0 U.val.card.pred)).obj v).carrier,
      occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v
        (eXo Hc A N I hI v ((W.template.onOrder (chι Hc 0 I U)).onVertex v ρ0))⟩ =
        @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
          ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, eYo Hc A N I hI v
            ((W.template.onOrder (chι Hc 1 I U)).onVertex v ρ)⟩] := by
  classical
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  let a : Fin (U.val.card.pred + 1) := (U.val.orderIsoOfFin (card_succ_pred U)).symm ⟨i, hiU⟩
  have ha : U.val.orderEmbOfFin (card_succ_pred U) a = i := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  obtain ⟨l, g, hg, l', g', hg', e0, e1⟩ := level_rep Hc _ v (retH Hc _ a v ρ)
    (retH_rel Hc _ a v ρ).1 (retH_rel Hc _ a v ρ).2
  refine ⟨SL.fs.realize v ⟨l, g, hg⟩, ?_⟩
  have hι : (XY Hc).ι I v ((W.template.onOrder (chι Hc 0 I U)).onVertex v (SL.fs.realize v ⟨l,
    g, hg⟩)) =
      (W.template.onOrder (chι Hc 1 I U)).onVertex v (SL.fs.realize v ⟨l', g', hg'⟩) := by
    refine (XY_spec Hc).1 I v _ _ ⟨U, l, g, hg, l', g', hg',
      (SL.fs.realize_map (chι Hc 0 I U) v ⟨l, g, hg⟩).symm,
      (SL.fs.realize_map (chι Hc 1 I U) v ⟨l', g', hg'⟩).symm, ?_⟩
    rw [fun_hv Hc, fun_hv Hc, e0, e1]
  have hincl : (inclo Hc A N I hI).onVertex v (eXo Hc A N I hI v
      ((W.template.onOrder (chι Hc 0 I U)).onVertex v (SL.fs.realize v ⟨l, g, hg⟩))) =
      eYo Hc A N I hI v ((W.template.onOrder (chι Hc 1 I U)).onVertex v
        (SL.fs.realize v ⟨l', g', hg'⟩)) := by
    simp only [inclo, Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
      Language.Equiv.symm_apply_apply]
    rw [hι]
  rw [hincl, occo_spec Hc A N I hI v U _ _ (Language.Equiv.symm_apply_apply _ _),
    occo_spec Hc A N I hI v U _ _ (Language.Equiv.symm_apply_apply _ _), (ocL_spec Hc _).1, e1,
    retH, (Es Hc A I hI U).map_fun]
  congr 1
  funext j
  fin_cases j
  · change Es Hc A I hI U (rv Hc _ a) = _
    rw [Es_rv, ha]
    rfl
  · rfl

end Pieces

/-- English (Lemma 8.3 proof): 3348 "Include a sort of retraction indices and an evaluation
  function for a family r_i: Y → X from Corollary 6.16"; 3376 "The positions representing r_i(u) in
  J_H, for the λ distinguished retraction indices, require only the additional index i". The
  retraction `r_i` at the `i`-th distinguished retraction index is the expansion's `retFn`, and it
  adds only `i` to the horizontal support.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): about the constructed occurrence map
`occo` of `infra_83_eval_occ_general` instead of an arbitrary `occH` (for an arbitrary map the
statement is false). -/
theorem infra_83_eval_ret_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {_DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J)) :
    ∃ (ret : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), I → ∀ v,
        ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier →
          ((W.asSystem (A.hT.1 hI) (Xo Hc A N I hI)).obj v).carrier),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ i v y,
        occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v (ret I hI i v y)⟩ =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
            ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, y⟩]) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        ∀ i v y (s : Finset I), InSupp83 (FbT Hc) I s (Sum.inr v) ((eYo Hc A N I hI v).symm y) →
        InSupp83 (FbT Hc) I (insert i s) (Sum.inl v) ((eXo Hc A N I hI v).symm (ret I hI i v y)))
          := by
  classical
  have ex : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (i : I) v
      (y : ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
      ∃ x, occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v x⟩ =
        @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
          ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, y⟩] := by
    intro I _ _ _ hI i v y
    obtain ⟨u, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I v ((eYo Hc A N I hI v).symm y)
    let U : OCol83.Idx I := ⟨insert i u.val, Finset.insert_nonempty _ _⟩
    have hu : u.val ⊆ U.val := Finset.subset_insert _ _
    obtain ⟨ρ0, h0⟩ := ret_at Hc A N I hI i v U (Finset.mem_insert_self _ _)
      ((W.template.onOrder (OCol83.phiH (hG Hc 1) I hu)).onVertex v ρ)
    refine ⟨_, h0.trans ?_⟩
    rw [OCol83.template_lift W.template (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v hu ρ, hρ,
      Language.Equiv.apply_symm_apply]
  have uniq : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v x x',
      occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v x⟩ =
        occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v x'⟩ → x = x' := by
    intro I _ _ _ hI v x x' h
    have h1 := (infra_83_eval_occ_general Hc A N).1 I hI h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact ((inclo Hc A N I hI).onVertex v).injective h1
  refine ⟨fun I _ _ _ hI i v y => (ex I hI i v y).choose, fun I _ _ _ hI i v y =>
    (ex I hI i v y).choose_spec, fun I _ _ _ hI i v y s hs => ?_⟩
  obtain ⟨hne, y', hy'⟩ := hs
  obtain ⟨u, ρ, hus, hρ⟩ := supp_cover Hc 1 I s v y'
  let U : OCol83.Idx I := ⟨insert i u.val, Finset.insert_nonempty _ _⟩
  have hu : u.val ⊆ U.val := Finset.subset_insert _ _
  obtain ⟨ρ0, h0⟩ := ret_at Hc A N I hI i v U (Finset.mem_insert_self _ _)
    ((W.template.onOrder (OCol83.phiH (hG Hc 1) I hu)).onVertex v ρ)
  have hyU : eYo Hc A N I hI v ((W.template.onOrder (chι Hc 1 I U)).onVertex v
      ((W.template.onOrder (OCol83.phiH (hG Hc 1) I hu)).onVertex v ρ)) = y := by
    rw [OCol83.template_lift W.template (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v hu ρ, ← hρ]
    exact (congrArg (eYo Hc A N I hI v) hy').trans (Language.Equiv.apply_symm_apply _ _)
  rw [hyU] at h0
  have hx := uniq I hI v _ _ (h0.trans (ex I hI i v y).choose_spec.symm)
  change InSupp83 (FbT Hc) I (insert i s) (Sum.inl v) ((eXo Hc A N I hI v).symm (ex I hI i v
    y).choose)
  rw [← hx, Language.Equiv.symm_apply_apply]
  obtain ⟨hne', x', hx'⟩ := supp_of_cover Hc 0 I (insert i s) v U (Finset.insert_subset_insert _
    hus) ρ0
  exact ⟨hne', x', hx'⟩

end Charts83G
end AEC
