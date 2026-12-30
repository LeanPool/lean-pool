/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartsObj
public import LeanPool.AbstractElementaryCategoricity.Section8.BundlePlace83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the occurrences of Y_H in the expanded structure, with the vertex reducts.
-/

@[expose] public section

namespace AEC

namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- **The occurrences at one finite level** (3346 "chart evaluation maps"; 3365 "Representation
equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"):
a point of `F(G 1 k)` goes to the hull element `evalFn 1 v l (positions)` of any representative;
in the expanded witness sample of level `k` its value is the occurrence of its image in `Y`, so
the map is well defined, injective on occurrences and a reduct embedding along `SL.red`. -/
theorem level_occ (k : ℕ) :
    ∃ oc : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier → HullK Hc k,
      (∀ v l' (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
        oc v (SL.fs.realize v ⟨l', g', hg'⟩) =
          Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).val)) ∧
      (∀ v w a b, oc v a = oc w b →
        (⟨v, a⟩ : Σ v, ((W.template.present (G Hc 1 k)).obj v).carrier) = ⟨w, b⟩) ∧
      (∀ v {n} (fn : K.τ.Functions n) (xs : Fin n →
        ((W.template.present (G Hc 1 k)).obj v).carrier),
        oc v (Language.Structure.funMap fn xs) =
          Language.Structure.funMap ((SL.red v).onFunction fn) (fun i => oc v (xs i))) ∧
      (∀ v {n} (rl : K.τ.Relations n) (xs : Fin n →
        ((W.template.present (G Hc 1 k)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          Language.Structure.RelMap ((SL.red v).onRelation rl) (fun i => oc v (xs i))) := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, hF, hR, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, -, -, rZ, rL⟩, -⟩ := SL.expands _ (wit Hc k).mem
  have hz : ∀ g : G Hc 1 k, ∃ z, cZ z = hv Hc g := fun g => (c1 _).1 g.property.1
  choose z hz using hz
  let e1 : G Hc 1 k ↪o Sm.Z.α := OrderEmbedding.ofStrictMono z (fun a b hab => (l1 _ _).1 (by
    rw [hz, hz]; exact hab))
  let F := W.template
  let ψ := fun v => ((Sm.eZ v).toEmbedding.comp ((F.onOrder e1).onVertex v) :
      ((F.present (G Hc 1 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier)
  have F1 : ∀ v l (g : Fin (SL.fs.arity v l) → G Hc 1 k) (hg : StrictMono g),
      Hull83.hullVal (wit Hc k).v
          (Language.Structure.funMap (SL.evalFn 1 v l) (fun a => (g a).val)) =
        occ ⟨v, ψ v (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
    intro v l g hg
    rw [← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun]
    have e : (Hull83.hullEmb (wit Hc k).v) ∘ (fun a => (g a).val) = cZ ∘ (e1 ∘ g) :=
      funext fun a => (hz (g a)).symm
    rw [e, ev1 v l _ (e1.strictMono.comp hg)]
    change _ = occ ⟨v, Sm.eZ v ((F.onOrder e1).onVertex v _)⟩
    rw [SL.fs.realize_map]
  let oc : ∀ v, ((F.present (G Hc 1 k)).obj v).carrier → HullK Hc k := fun v ρ =>
    Language.Structure.funMap (SL.evalFn 1 v (SL.fs.realize_surjective v ρ).choose.label)
      (fun a => ((SL.fs.realize_surjective v ρ).choose.pos a).val)
  have hval : ∀ v ρ, Hull83.hullVal (wit Hc k).v (oc v ρ) = occ ⟨v, ψ v ρ⟩ := by
    intro v ρ
    have := F1 v _ _ (SL.fs.realize_surjective v ρ).choose.increasing
    rw [show (⟨(SL.fs.realize_surjective v ρ).choose.label,
      (SL.fs.realize_surjective v ρ).choose.pos,
      (SL.fs.realize_surjective v ρ).choose.increasing⟩ : SupportTerm _ _ _) =
      (SL.fs.realize_surjective v ρ).choose from rfl,
        (SL.fs.realize_surjective v ρ).choose_spec] at this
    exact this
  refine ⟨oc, fun v l' g' hg' => Hull83.hullVal_injective (wit Hc k).v ((hval _ _).trans
    (F1 v l' g' hg').symm), fun v w a b hab => ?_, fun v n fn xs => ?_, fun v n rl xs => ?_⟩
  · have h1 := congrArg (Hull83.hullVal (wit Hc k).v) hab
    rw [hval, hval] at h1
    have h2 := hocc h1
    simp only [Sigma.mk.injEq] at h2
    obtain ⟨rfl, h3⟩ := h2
    rw [(ψ v).injective (eq_of_heq h3)]
  · apply Hull83.hullVal_injective (wit Hc k).v
    rw [hval, (ψ v).map_fun, hF, ← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun]
    congr 1
    funext i
    exact (hval v (xs i)).symm
  · rw [← (ψ v).map_rel, hR, ← (Hull83.hullEmb (wit Hc k).v).map_rel]
    have : (fun i => occ ⟨v, (ψ v ∘ xs) i⟩) = (Hull83.hullEmb (wit Hc k).v) ∘ (fun i =>
      oc v (xs i)) :=
      funext fun i => (hval v (xs i)).symm
    rw [this]

/-- The chosen finite-level occurrence maps. -/
noncomputable def ocL (k : ℕ) : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier → HullK Hc k :=
  (level_occ Hc k).choose

theorem ocL_spec (k : ℕ) :
      (∀ v l' (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
        ocL Hc k v (SL.fs.realize v ⟨l', g', hg'⟩) =
          Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).val)) ∧
      (∀ v w a b, ocL Hc k v a = ocL Hc k w b →
        (⟨v, a⟩ : Σ v, ((W.template.present (G Hc 1 k)).obj v).carrier) = ⟨w, b⟩) ∧
      (∀ v {n} (fn : K.τ.Functions n) (xs : Fin n →
        ((W.template.present (G Hc 1 k)).obj v).carrier),
        ocL Hc k v (Language.Structure.funMap fn xs) =
          Language.Structure.funMap ((SL.red v).onFunction fn) (fun i => ocL Hc k v (xs i))) ∧
      (∀ v {n} (rl : K.τ.Relations n) (xs : Fin n →
        ((W.template.present (G Hc 1 k)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          Language.Structure.RelMap ((SL.red v).onRelation rl) (fun i => ocL Hc k v (xs i))) :=
  (level_occ Hc k).choose_spec

/-- The finite-level occurrence maps are carried by the hull maps. -/
theorem ocL_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (v : S.Vertex) ρ :
    ocL Hc l v ((W.template.onOrder (hG Hc 1 e)).onVertex v ρ) =
      Hull83.hullMap (Prod.map e id) (tp Hc k l e) (ocL Hc k v ρ) := by
  obtain ⟨⟨l', g', hg'⟩, rfl⟩ := SL.fs.realize_surjective v ρ
  rw [SL.fs.realize_map, (ocL_spec Hc l).1, (ocL_spec Hc k).1, ← Hull83.hullMapEmb_apply,
    (Hull83.hullMapEmb _ _).map_fun]
  rfl

theorem card_succ_pred {I : Type u} (s : OCol83.Idx I) :
    s.val.card = s.val.card.pred + 1 :=
  (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.property)).symm

variable (A : EvalCol83G SL Hc)

theorem tpE (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) :
    Hull83.tpCode (L := SL.L) (wit Hc s.val.card.pred).v =
      @Hull83.tpCode SL.L _ (A.lstr I hI) _
        (Hull83.bundleOf (A.seq I hI) s.val (card_succ_pred s) ∘ id) :=
  (wit Hc _).tp.trans (A.evaluates I hI _ (Nat.succ_pos _) s.val (card_succ_pred s)).symm

/-- **The hull of a finite support in the evaluation** (3363 "evaluate the extracted term data on
H"): the hull of the witness bundle of size `|s|` embeds in `EH` sending its generators to the
bundle of the distinguished sequence on `s` (both bundles have the colour `Hc.c |s|`). -/
noncomputable def Es (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) :
    @Language.Embedding SL.L (HullK Hc s.val.card.pred) (A.EH I hI) _ (A.lstr I hI) :=
  letI := A.lstr I hI
  (Hull83.hullEmb (Hull83.bundleOf (A.seq I hI) s.val (card_succ_pred s))).comp
    (Hull83.hullMapEmb id (tpE Hc A I hI s))

theorem Es_apply (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) (x : HullK Hc s.val.card.pred) :
    Es Hc A I hI s x = @Language.Term.realize SL.L _ (A.lstr I hI) _
      (Hull83.bundleOf (A.seq I hI) s.val (card_succ_pred s)) x.out := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  change Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI s) x) = _
  rw [Hull83.hullVal_hullMap]
  rfl

/-- The support embeddings are compatible along inclusions of supports
(`infra_83_bundleOf_placeSucc`). -/
theorem Es_compat (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    {s t : OCol83.Idx I} (hst : s.val ⊆ t.val) (x : HullK Hc s.val.card.pred) :
    Es Hc A I hI t (Hull83.hullMap (Prod.map (placeSucc hst s.property t.property) id)
      (tp Hc _ _ (placeSucc hst s.property t.property)) x) = Es Hc A I hI s x := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  have hb : Hull83.bundleOf (A.seq I hI) t.val (card_succ_pred t) ∘ (id ∘ Prod.map (placeSucc hst
    s.property t.property) id) =
      Hull83.bundleOf (A.seq I hI) s.val (card_succ_pred s) ∘ id :=
    funext fun p => infra_83_bundleOf_placeSucc (A.seq I hI) hst s.property t.property _ _ p
  have h'' : Hull83.tpCode (L := SL.L) (wit Hc s.val.card.pred).v =
      Hull83.tpCode (Hull83.bundleOf (A.seq I hI) t.val (card_succ_pred t) ∘
        (id ∘ Prod.map (placeSucc hst s.property t.property) id)) := by
    rw [hb]; exact tpE Hc A I hI s
  change Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI t)
    (Hull83.hullMap _ (tp Hc _ _ (placeSucc hst s.property t.property)) x)) =
    Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI s) x)
  rw [Hull83.hullMap_comp _ _ _ _ h'', Hull83.hullVal_hullMap, Hull83.hullVal_hullMap, hb]

variable {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ =>
  IsPadded J))

theorem occ_desc (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) :
    ∃ g : ((W.template.present (Ch Hc 1 I)).obj v).carrier → A.EH I hI, ∀ (s : OCol83.Idx I) y,
      g ((W.template.onOrder (chι Hc 1 I s)).onVertex v y) = Es Hc A I hI s (ocL Hc _ v y) :=
  OCol83.template_desc W.template SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
    (fun s y => Es Hc A I hI s (ocL Hc _ v y)) (fun {s t} hst y => by
      change Es Hc A I hI t (ocL Hc _ v ((W.template.onOrder (hG Hc 1 (placeSucc hst s.property
        t.property))).onVertex v y)) = _
      rw [ocL_map, Es_compat])

/-- **The occurrences of `Y_I` in the evaluation `EH`** (3346, 3364): an occurrence `⟨v, y⟩`,
`y = eY(ρ)` with `ρ = F(ι_s)(ρ₀)` over a finite support `s`, goes to the chart evaluation of the
representative of `ρ₀`, read in `EH` on the bundle of the distinguished sequence on `s`. -/
noncomputable def occo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) :
    Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)) → A.EH I hI :=
  fun y => (occ_desc Hc A I hI y.1).choose ((eYo Hc A N I hI y.1).symm y.2)

theorem occo_spec (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) (s : OCol83.Idx I) (ρ : ((W.template.present (G Hc 1 s.val.card.pred)).obj
      v).carrier)
    (y : ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier)
    (hy : (eYo Hc A N I hI v).symm y = (W.template.onOrder (chι Hc 1 I s)).onVertex v ρ) :
    occo Hc A N I hI ⟨v, y⟩ = Es Hc A I hI s (ocL Hc _ v ρ) := by
  change (occ_desc Hc A I hI v).choose _ = _
  rw [hy]
  exact (occ_desc Hc A I hI v).choose_spec s ρ

/-- English (Lemma 8.3 proof): 3346 "Expand a sample by sorts for the orders and charts, chart
  evaluation maps, the inclusions, and the mark"; 3364 "The evaluation and representation functions
  give both directions of generation: ... Y_H ≃ F(Z_H)". The occurrences of `Y_I = N.pres Z_I`
  embed injectively in the evaluation `A.EH` (each element is a label at chart-`Z` positions, sent
  to the chart evaluation of the evaluated chart positions, which match `Z_I ≃o Z_H` through
  `A.evaluates`), and the vertex `K`-structures are the reducts along `SL.red`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): stated for the constructed map `occo`
(instead of an existential), since the mark and retraction leaves (`infra_83_eval_mark_general`,
`infra_83_eval_ret_general`) are statements about this particular map. -/
theorem infra_83_eval_occ_general :
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        Function.Injective (occo Hc A N I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        ∀ v {n} (fn : K.τ.Functions n)
        (xs : Fin n → ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
        occo Hc A N I hI ⟨v, Language.Structure.funMap fn xs⟩ =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) _ ((SL.red v).onFunction fn)
            (fun i => occo Hc A N I hI ⟨v, xs i⟩)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        ∀ v {n} (rl : K.τ.Relations n)
        (xs : Fin n → ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          @Language.Structure.RelMap SL.L _ (A.lstr I hI) _ ((SL.red v).onRelation rl)
            (fun i => occo Hc A N I hI ⟨v, xs i⟩)) := by
  classical
  let F := W.template
  have cov := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) =>
    OCol83.template_cover F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
  have com := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) {n : ℕ} =>
    OCol83.template_common (n := n) F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
  refine ⟨fun I _ _ _ hI => ?_, fun I _ _ _ hI v n fn xs => ?_, fun I _ _ _ hI v n rl xs => ?_⟩
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    rintro ⟨v, y⟩ ⟨w, y'⟩ hyy
    obtain ⟨s, ρ, hρ⟩ := cov I v ((eYo Hc A N I hI v).symm y)
    obtain ⟨s', ρ', hρ'⟩ := cov I w ((eYo Hc A N I hI w).symm y')
    let U := OCol83.up s s'
    have h1 : s.val ⊆ U.val := Finset.subset_union_left
    have h2 : s'.val ⊆ U.val := Finset.subset_union_right
    have e1 := (OCol83.template_lift F (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v h1 ρ).trans hρ
    have e2 := (OCol83.template_lift F (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I w h2 ρ').trans hρ'
    rw [occo_spec Hc A N I hI v U _ y e1.symm, occo_spec Hc A N I hI w U _ y' e2.symm] at hyy
    have h3 := (ocL_spec Hc _).2.1 _ _ _ _ ((Es Hc A I hI U).injective hyy)
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h3
    have h5 := e1.symm.trans ((congrArg ((W.template.onOrder (chι Hc 1 I U)).onVertex v)
      (eq_of_heq h4)).trans e2)
    rw [(eYo Hc A N I hI v).symm.injective h5]
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    obtain ⟨U, ρs, hρs⟩ := com I v (fun i => (eYo Hc A N I hI v).symm (xs i))
    have hx : (eYo Hc A N I hI v).symm (Language.Structure.funMap fn xs) =
        (W.template.onOrder (chι Hc 1 I U)).onVertex v (Language.Structure.funMap fn ρs) := by
      rw [Language.Equiv.map_fun, Language.Embedding.map_fun]
      congr 1
      funext i
      exact (hρs i).symm
    rw [occo_spec Hc A N I hI v U _ _ hx, (ocL_spec Hc _).2.2.1, Language.Embedding.map_fun]
    congr 1
    funext i
    exact (occo_spec Hc A N I hI v U _ _ (hρs i).symm).symm
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    obtain ⟨U, ρs, hρs⟩ := com I v (fun i => (eYo Hc A N I hI v).symm (xs i))
    have hx : (eYo Hc A N I hI v).symm ∘ xs = (W.template.onOrder (chι Hc 1 I U)).onVertex v ∘ ρs :=
      funext fun i => (hρs i).symm
    rw [← (eYo Hc A N I hI v).symm.map_rel, hx, Language.Embedding.map_rel, (ocL_spec Hc _).2.2.2,
      ← (Es Hc A I hI U).map_rel]
    have : (fun i => occo Hc A N I hI ⟨v, xs i⟩) = (Es Hc A I hI U) ∘ (fun i =>
      ocL Hc _ v (ρs i)) :=
      funext fun i => occo_spec Hc A N I hI v U _ _ (hρs i).symm
    rw [this]

end Charts83G
end AEC
