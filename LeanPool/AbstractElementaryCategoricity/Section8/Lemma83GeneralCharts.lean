/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ChartOrderGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ColMapFunctor
public import LeanPool.AbstractElementaryCategoricity.Section8.OrderColimit83
public import LeanPool.AbstractElementaryCategoricity.Section8.HullColorsFormula83

/-!
# Lemma 8.3, any scheme: the chart orders of the evaluation (definitions)

aec.tex 3362-3366: "Let H be a well-order of a sufficiently closed input size λ, and evaluate the
extracted term data on H. Write the resulting chart orders as J_H, W_H, Z_H ... The increasing
distinguished sequences pad the chart orders." The extracted colours `Hc.c` are realized by the
witness bundles `Hull83.witB Hc.hJ k`; `G t k` is the chart sort of kind `t` in the term hull of
the witness bundle of size `k + 1`, with transitions the shared hull maps (`Hull83.hullMap`, by
coherence `Hc.hcoh`); the chart order on an order `I` is the shared colimit `OCol83.Col` over the
nonempty finite subsets of `I`, with order maps `OCol83.colMap`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the definitional part of
`infra_83_eval_template_general`, reusing `Hull83` and `OCol83` unchanged.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u v


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

theorem emb_rel1 {L : FirstOrder.Language.{u, u}} {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (r : L.Relations 1) (x : M) :
    Language.Structure.RelMap r ![f x] ↔ Language.Structure.RelMap r ![x] := by
  have h := f.map_rel r ![x]
  rwa [show f ∘ ![x] = ![f x] from by ext i; fin_cases i; rfl] at h

theorem emb_rel2 {L : FirstOrder.Language.{u, u}} {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (r : L.Relations 2) (x y : M) :
    Language.Structure.RelMap r ![f x, f y] ↔ Language.Structure.RelMap r ![x, y] := by
  have h := f.map_rel r ![x, y]
  rwa [show f ∘ ![x, y] = ![f x, f y] from by ext i; fin_cases i <;> rfl] at h

/-- The witness bundle realizing the colour at arity `k + 1`. -/
noncomputable abbrev wit (k : ℕ) := Hull83.witB Hc.hJ k

/-- The term hull of the witness bundle of size `k + 1`. -/
abbrev HullK (k : ℕ) : Type u := Hull83.Hull (L := SL.L) (wit Hc k).v

/-- The chart sort of kind `t` in the hull of size `k + 1`. -/
abbrev G (t : Fin 3) (k : ℕ) : Type u :=
  {x : HullK Hc k // SL.InK t (Hull83.hullVal (wit Hc k).v x)}

open scoped Classical in
/-- The chart order, pulled back from the admissible witness structure
(`infra_83_chart_order_general`). -/
noncomputable instance instLinearOrderG (t : Fin 3) (k : ℕ) : LinearOrder (G Hc t k) :=
  have := infra_83_chart_order_general SL (wit Hc k).M (wit Hc k).mem t
  @LinearOrder.lift' _ _ (linearOrderOfSTO (fun a b : {x : (wit Hc k).M // SL.InK t x} =>
      SL.LtK t a.val b.val))
    (fun x : G Hc t k => (⟨Hull83.hullVal (wit Hc k).v x.val,
      x.property⟩ : {x : (wit Hc k).M // SL.InK t x}))
    (fun _x _y h => Subtype.ext (Hull83.hullVal_injective _ (congrArg Subtype.val h)))

theorem lt_iff (t : Fin 3) (k : ℕ) (x y : G Hc t k) :
    x < y ↔ SL.LtK t (Hull83.hullVal (wit Hc k).v x.val) (Hull83.hullVal (wit Hc k).v y.val) :=
  Iff.rfl

theorem tp (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) :
    Hull83.tpCode (L := SL.L) (wit Hc k).v = Hull83.tpCode ((wit Hc l).v ∘ Prod.map e id) :=
  Hull83.tpPieceB_tp Hc.hJ Hc.hcoh e

/-- The hull map along `e` as an `L`-embedding into the bigger witness structure. -/
noncomputable def hm {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) :
    HullK Hc k ↪[SL.L] (wit Hc l).M :=
  (Hull83.hullEmb (wit Hc l).v).comp (Hull83.hullMapEmb (Prod.map e id) (tp Hc k l e))

theorem inK_hullMap {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (t : Fin 3) (x : HullK Hc k) :
    SL.InK t (Hull83.hullVal (wit Hc l).v (Hull83.hullMap (Prod.map e id) (tp Hc k l e) x)) ↔
      SL.InK t (Hull83.hullVal (wit Hc k).v x) := by
  have h1 : ∀ r, Language.Structure.RelMap r
      ![Hull83.hullVal (wit Hc l).v (Hull83.hullMap (Prod.map e id) (tp Hc k l e) x)] ↔
      Language.Structure.RelMap r ![Hull83.hullVal (wit Hc k).v x] := fun r =>
    (emb_rel1 (hm Hc e) r x).trans (emb_rel1 (Hull83.hullEmb (wit Hc k).v) r x).symm
  unfold SampleLangData83G.InK
  rw [h1, h1]

/-- The transition maps of the chart sorts (shared hull maps). -/
noncomputable def hG (t : Fin 3) {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) : G Hc t k ↪o G Hc t
    l :=
  OrderEmbedding.ofStrictMono
    (fun x => ⟨Hull83.hullMap (Prod.map e id) (tp Hc k l e) x.val,
      (inK_hullMap Hc e t x.val).2 x.property⟩)
    (fun x y hxy => by
      rw [lt_iff] at hxy ⊢
      exact (emb_rel2 (hm Hc e) _ x.val y.val).trans
        (emb_rel2 (Hull83.hullEmb (wit Hc k).v) _ x.val y.val).symm |>.2 hxy)

theorem hG_id (t : Fin 3) (k : ℕ) (p : G Hc t k) : hG Hc t (idEmb (α := Fin (k + 1))) p = p :=
  Subtype.ext (Hull83.hullMap_id _ (tp Hc k k idEmb) p.val)

theorem hG_comp (t : Fin 3) {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1))
    (f : Fin (l + 1) ↪o Fin (m + 1)) (p : G Hc t k) :
    hG Hc t (e.trans f) p = hG Hc t f (hG Hc t e p) :=
  Subtype.ext (Hull83.hullMap_comp (Prod.map e id) (Prod.map f id) (tp Hc k l e) (tp Hc l m f)
    (tp Hc k m (e.trans f)) p.val).symm

/-- The slot of kind `t` of the distinguished sequence. -/
def slot (t : Fin 3) : Fin SL.r := ![SL.jSlot, SL.zSlot, SL.wSlot] t

/-- The slot entries are chart positions (3366 "The increasing distinguished sequences pad the
chart orders"; the colours record `slotθ`, `Hc.hθ`). -/
theorem inK_slot (t : Fin 3) (k : ℕ) (a : Fin (k + 1)) :
    SL.InK t ((wit Hc k).v (a, slot t)) := by
  have h := (SL.realize_slotθ (slot t) ((wit Hc k).v (a, slot t))).1
    (Hull83.witB_realize Hc.hJ Hc.hθ k a (slot t))
  fin_cases t
  · exact ⟨h.1 rfl, fun h' => by simp at h'⟩
  · exact ⟨h.2.1 rfl, fun h' => by simp at h'⟩
  · exact ⟨(h.2.2.1 rfl).1, fun _ => (h.2.2.1 rfl).2⟩

/-- The slot entry at position `a` as an element of the chart sort. -/
noncomputable def slotEl (t : Fin 3) (k : ℕ) (a : Fin (k + 1)) : G Hc t k :=
  ⟨Quotient.mk _ (Language.Term.var (a, slot t)), inK_slot Hc t k a⟩

instance (t : Fin 3) (k : ℕ) : Nonempty (G Hc t k) := ⟨slotEl Hc t k 0⟩

/-- **The chart orders of the evaluation**: `Ch 0 I = J_I`, `Ch 1 I = Z_I`, `Ch 2 I = W_I`. -/
abbrev Ch (t : Fin 3) (I : Type u) [LinearOrder I] : Type u :=
  OCol83.Col (OCol83.phiH (H := G Hc t) (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)

noncomputable instance instLOCh (t : Fin 3) (I : Type u)
    [LinearOrder I] : LinearOrder (Ch Hc t I) :=
  OCol83.instLinearOrderCol (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)

instance instNeCh (t : Fin 3) (I : Type u) [LinearOrder I] [Nonempty I] : Nonempty (Ch Hc t I) :=
  OCol83.instNonemptyCol (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)

/-- The order maps of the chart orders. -/
noncomputable def chMap (t : Fin 3) {I I' : Type u} [LinearOrder I] [LinearOrder I'] (f : I ↪o I') :
    Ch Hc t I ↪o Ch Hc t I' :=
  OCol83.colMap (hG Hc t) (hG_id Hc t) (hG_comp Hc t) f

/-- The finite support selected by an increasing list. -/
noncomputable def chSupport {I : Type u} [LinearOrder I] (k : ℕ)
    (q : Fin (k + 1) → I) (_hq : StrictMono q) : OCol83.Idx I :=
  ⟨Finset.univ.image q, ⟨q 0, Finset.mem_image_of_mem q (Finset.mem_univ 0)⟩⟩

/-- The coordinate embedding induced by an increasing list on its finite support. -/
noncomputable def chSupportCoord {I : Type u} [LinearOrder I] {k : ℕ}
    (q : Fin (k + 1) → I) (hq : StrictMono q) :
    Fin (k + 1) ↪o Fin ((chSupport k q hq).val.card.pred + 1) := by
  have hcard : (chSupport k q hq).val.card = k + 1 := by
    dsimp [chSupport]
    rw [Finset.card_image_of_injective _ hq.injective, Finset.card_univ]
    simp
  have hlen : (chSupport k q hq).val.card.pred + 1 = k + 1 := by
    simp [hcard]
  exact (Fin.castOrderIso hlen.symm).toOrderEmbedding

/-- Realize a finite-stage point at a specified nonempty support. -/
noncomputable def chPointAt (t : Fin 3) {I : Type u} [LinearOrder I]
    (U : OCol83.Idx I) {k : ℕ} (p : G Hc t k)
    (e : Fin (k + 1) ↪o Fin (U.val.card.pred + 1)) : Ch Hc t I :=
  OCol83.iota (OCol83.phiH (hG Hc t) I)
    (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
    (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) U (hG Hc t e p)

/-- Put a finite-level chart point into the colimit using the finite increasing list of input
positions that supports it. -/
noncomputable def chPoint (t : Fin 3) {I : Type u} [LinearOrder I]
    (k : ℕ) (p : G Hc t k) (q : Fin (k + 1) → I) (hq : StrictMono q) : Ch Hc t I := by
  exact chPointAt Hc t (chSupport k q hq) p (chSupportCoord q hq)


/-- A nonempty finite support has the expected successor cardinality. -/
theorem chCardSuccPred {I : Type u} (U : OCol83.Idx I) :
    U.val.card = U.val.card.pred + 1 :=
  (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr U.property)).symm

/-- The canonical enumeration of a finite support realizes its finite-stage points as colimit
inclusions. -/
theorem chPoint_orderEmb (t : Fin 3) {I : Type u} [LinearOrder I]
    (U : OCol83.Idx I) (p : G Hc t U.val.card.pred) :
    chPoint Hc t U.val.card.pred p (U.val.orderEmbOfFin (chCardSuccPred U))
        (U.val.orderEmbOfFin (chCardSuccPred U)).strictMono =
      OCol83.iota (OCol83.phiH (hG Hc t) I)
        (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
        (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) U p := by
  let q := U.val.orderEmbOfFin (chCardSuccPred U)
  have hq : StrictMono q := q.strictMono
  let V := chSupport U.val.card.pred q hq
  have hV : V = U := by
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ U.val (chCardSuccPred U)
  have hc : V.val.card = U.val.card :=
    congrArg (fun s : OCol83.Idx I => s.val.card) hV
  unfold chPoint
  change OCol83.iota (OCol83.phiH (hG Hc t) I)
      (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
      (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) V
      (hG Hc t (chSupportCoord q hq) p) = _
  conv_rhs => rw [← hG_id Hc t U.val.card.pred p]
  exact iota_cast83 (hG Hc t) (hG_id Hc t) (hG_comp Hc t)
    hV hc (chSupportCoord q hq)
    (idEmb (α := Fin (U.val.card.pred + 1))) p

/-- The finite-stage chart order embeds into the colimit along a chosen list of input positions. -/
noncomputable def chPointMap (t : Fin 3) {I : Type u} [LinearOrder I]
    (k : ℕ) (q : Fin (k + 1) → I) (hq : StrictMono q) : G Hc t k ↪o Ch Hc t I :=
  (hG Hc t (chSupportCoord q hq)).trans
    (OCol83.iota (OCol83.phiH (hG Hc t) I)
      (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
      (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) (chSupport k q hq))


/-- The increasing list gives the canonical positions of its entries in its finite support. -/
theorem chSupport_pos {I : Type u} [LinearOrder I] {k : ℕ}
    (q : Fin (k + 1) → I) (hq : StrictMono q)
    (hcard : (chSupport k q hq).val.card = k + 1) (i : Fin (k + 1)) :
    OCol83.pos (chSupport k q hq) (q i)
        (Finset.mem_image_of_mem q (Finset.mem_univ i)) =
      Fin.cast (Nat.succ_pred
        (Finset.card_pos.mpr (chSupport k q hq).property).ne').symm
        (Fin.cast hcard.symm i) := by
  let U := chSupport k q hq
  have hfun : (fun j : Fin U.val.card => q (Fin.cast hcard j)) =
      U.val.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique rfl
    · intro j
      exact Finset.mem_image_of_mem q (Finset.mem_univ (Fin.cast hcard j))
    · exact hq.comp (Fin.castOrderIso hcard).strictMono
  have hi : q i ∈ U.val := Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hindex : (U.val.orderIsoOfFin rfl).symm ⟨q i, hi⟩ = Fin.cast hcard.symm i := by
    apply (U.val.orderIsoOfFin rfl).injective
    apply Subtype.ext
    rw [OrderIso.apply_symm_apply]
    change q i = U.val.orderEmbOfFin rfl (Fin.cast hcard.symm i)
    have hcast : Fin.cast hcard (Fin.cast hcard.symm i) = i :=
      OrderIso.apply_symm_apply (Fin.castOrderIso hcard) i
    simpa [hcast] using congrFun hfun (Fin.cast hcard.symm i)
  simp [OCol83.pos, U, hindex]

theorem chSupportCoord_pos {I : Type u} [LinearOrder I] {k : ℕ}
    (q : Fin (k + 1) → I) (hq : StrictMono q) (i : Fin (k + 1)) :
    chSupportCoord q hq i =
      OCol83.pos (chSupport k q hq) (q i)
        (Finset.mem_image_of_mem q (Finset.mem_univ i)) := by
  have hcard : (chSupport k q hq).val.card = k + 1 := by
    dsimp [chSupport]
    rw [Finset.card_image_of_injective _ hq.injective, Finset.card_univ]
    simp
  apply Fin.ext
  simp only [chSupportCoord]
  rw [chSupport_pos q hq hcard i]
  simp

/-- The realization at a finite support commutes with the chart-colimit map. -/
theorem chMap_chPointAt (t : Fin 3) {I I' : Type u} [LinearOrder I] [LinearOrder I']
    (f : I ↪o I') (U : OCol83.Idx I) {k : ℕ} (p : G Hc t k)
    (e : Fin (k + 1) ↪o Fin (U.val.card.pred + 1)) :
    chMap Hc t f (chPointAt Hc t U p e) =
      chPointAt Hc t (imageIndex f U) p (e.trans (indexCast f U)) := by
  change OCol83.colMap (hG Hc t) (hG_id Hc t) (hG_comp Hc t) f
      (OCol83.iota (OCol83.phiH (hG Hc t) I)
        (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
        (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) U (hG Hc t e p)) = _
  rw [OCol83.colMap_iota, ← hG_comp]
  rfl

/-- The finite-list realization is natural under order embeddings. The two supports are compared
after pushing to their common finite union, avoiding any cast between extensionally equal Finsets.
-/
theorem chMap_chPoint (t : Fin 3) {I I' : Type u} [LinearOrder I] [LinearOrder I']
    (f : I ↪o I') (k : ℕ) (p : G Hc t k)
    (q : Fin (k + 1) → I) (hq : StrictMono q) :
    chMap Hc t f (chPoint Hc t k p q hq) =
      chPoint Hc t k p (f ∘ q) (f.strictMono.comp hq) := by
  let U := chSupport k q hq
  let V := chSupport k (f ∘ q) (f.strictMono.comp hq)
  let W := OCol83.up (imageIndex f U) V
  have h1 : (imageIndex f U).val ⊆ W.val := Finset.subset_union_left
  have h2 : (chSupport k (f ∘ q) (f.strictMono.comp hq)).val ⊆ W.val :=
    Finset.subset_union_right
  let e1 : Fin (k + 1) ↪o Fin (U.val.card.pred + 1) := chSupportCoord q hq
  let e2 : Fin (k + 1) ↪o Fin (V.val.card.pred + 1) :=
    chSupportCoord (f ∘ q) (f.strictMono.comp hq)
  have hcomp :
      (e1.trans (indexCast f U)).trans (placeSucc h1 (imageIndex f U).property W.property) =
        e2.trans (placeSucc h2 V.property W.property) := by
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    have hiU : q i ∈ (chSupport k q hq).val :=
      Finset.mem_image_of_mem q (Finset.mem_univ i)
    have hiV : (f ∘ q) i ∈ (chSupport k (f ∘ q) (f.strictMono.comp hq)).val :=
      Finset.mem_image_of_mem (f ∘ q) (Finset.mem_univ i)
    have hiV' : f (q i) ∈ (chSupport k (f ∘ q) (f.strictMono.comp hq)).val := by
      simpa [Function.comp_apply] using hiV
    have hiU' : q i ∈ U.val := by simpa [U] using hiU
    have hiImage : f (q i) ∈ (imageIndex f U).val :=
      Finset.mem_map_of_mem f.toEmbedding hiU'
    rw [show e1 = chSupportCoord q hq from rfl,
      show e2 = chSupportCoord (f ∘ q) (f.strictMono.comp hq) from rfl]
    simp only [RelEmbedding.trans_apply]
    rw [chSupportCoord_pos q hq i,
      OCol83.pos_indexCast f U (q i) hiU',
      OCol83.pos_place h1 (f (q i)) hiImage]
    rw [chSupportCoord_pos (f ∘ q) (f.strictMono.comp hq) i,
      OCol83.pos_place h2 ((f ∘ q) i) hiV]
    simp [Function.comp_apply]
  have hstage :
      OCol83.phiH (hG Hc t) I' h1
          (hG Hc t (e1.trans (indexCast f U)) p) =
        OCol83.phiH (hG Hc t) I' h2 (hG Hc t e2 p) := by
    change hG Hc t (placeSucc h1 (imageIndex f U).property W.property)
        (hG Hc t (e1.trans (indexCast f U)) p) =
      hG Hc t (placeSucc h2 V.property W.property) (hG Hc t e2 p)
    rw [← hG_comp, ← hG_comp, hcomp]
  change chMap Hc t f (chPointAt Hc t U p e1) = chPointAt Hc t V p e2
  rw [chMap_chPointAt]
  change OCol83.iota (OCol83.phiH (hG Hc t) I')
      (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I')
      (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I') (imageIndex f U)
      (hG Hc t (e1.trans (indexCast f U)) p) =
    OCol83.iota (OCol83.phiH (hG Hc t) I')
      (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I')
      (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I') V (hG Hc t e2 p)
  rw [← OCol83.iota_comp (OCol83.phiH (hG Hc t) I')
      (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I')
      (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I') h1,
    ← OCol83.iota_comp (OCol83.phiH (hG Hc t) I')
      (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I')
      (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I') h2]
  exact congrArg (OCol83.iota (OCol83.phiH (hG Hc t) I')
    (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I')
    (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I') W) hstage

/-- Naturality of the finite-stage embedding along an embedding of input orders. -/
theorem chPointMap_comp (t : Fin 3) {I I' : Type u} [LinearOrder I] [LinearOrder I']
    (f : I ↪o I') (k : ℕ) (q : Fin (k + 1) → I) (hq : StrictMono q) :
    (chPointMap Hc t k q hq).trans (chMap Hc t f) =
      chPointMap Hc t k (f ∘ q) (f.strictMono.comp hq) := by
  apply RelEmbedding.ext
  intro p
  exact chMap_chPoint Hc t f k p q hq

/-- Changing only the proof that a list is increasing does not change its chart embedding. -/
theorem chPointMap_congr (t : Fin 3) {I : Type u} [LinearOrder I]
    (k : ℕ) {q r : Fin (k + 1) → I} (hq : StrictMono q) (hr : StrictMono r)
    (hqr : q = r) :
    chPointMap Hc t k q hq = chPointMap Hc t k r hr := by
  subst r
  rfl

/-- A pulled-back label stores a finite-stage term and its stage. The input positions select the
finite support on which that term is placed in the chart colimit. -/
structure ChPullLabel (fs : W.template.FiniteSupport) (v : S.Vertex) where
  /-- The finite hull stage at which the label is represented. -/
  stage : ℕ
  /-- The term over that stage of the base chart. -/
  term : SupportTerm (fs.Lab v) (fs.arity v) (G Hc 0 stage)

/-- The base template after substituting the chart-colimit order. -/
noncomputable def chPullTemplate : TermTemplate K S where
  present I := W.template.present (Ch Hc 0 I)
  onOrder f := W.template.onOrder (chMap Hc 0 f)
  onOrder_id v x := by
    have hfun := infra_83_colMap_functor (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0)
    calc
      _ = (W.template.onOrder (OrderIso.refl _).toOrderEmbedding).onVertex v x :=
        congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.1 _)
      _ = x := W.template.onOrder_id v x
  onOrder_comp f g v x := by
    have hfun := infra_83_colMap_functor (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0)
    calc
      _ = (W.template.onOrder ((chMap Hc 0 f).trans (chMap Hc 0 g))).onVertex v x :=
        congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.2 _ _ _ f g)
      _ = (W.template.onOrder (chMap Hc 0 g)).onVertex v
          ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) :=
        W.template.onOrder_comp _ _ v x

/-- Realize a finite-stage term at the chart points selected by an increasing input list. -/
noncomputable def chPullRealize (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (t : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I) :
    ((chPullTemplate Hc).present I).obj v |>.carrier :=
  (W.template.onOrder (chPointMap Hc 0 t.label.stage t.pos t.increasing)).onVertex v
    (fs.realize v t.label.term)

/-- The original template term obtained from a pulled-back label. -/
noncomputable def chPullTerm (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I]
    (t : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I) :
    SupportTerm (fs.Lab v) (fs.arity v) (Ch Hc 0 I) :=
  ⟨t.label.term.label,
    fun a => chPointMap Hc 0 t.label.stage t.pos t.increasing (t.label.term.pos a),
    (chPointMap Hc 0 t.label.stage t.pos t.increasing).strictMono.comp
      t.label.term.increasing⟩

/-- Pulled-back realization is the original realization of the induced chart-order term. -/
theorem chPullRealize_eq (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (t : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I) :
    chPullRealize Hc fs v t = fs.realize v (chPullTerm Hc fs v t) := by
  change (W.template.onOrder (chPointMap Hc 0 t.label.stage t.pos t.increasing)).onVertex v
      (fs.realize v t.label.term) = _
  rw [fs.realize_map]
  rfl

/-- Every value of the pulled-back template has a finite-stage realization. -/
theorem chPullRealize_surjective (fs : W.template.FiniteSupport)
    {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex) :
    Function.Surjective (chPullRealize Hc fs v (I := I)) := by
  intro x
  obtain ⟨t, rfl⟩ := fs.realize_surjective v x
  obtain ⟨U, y, hy⟩ := OCol83.exists_common
    (OCol83.phiH (hG Hc 0) I)
    (OCol83.phiH_comp (hG Hc 0) (hG_comp Hc 0) I)
    (OCol83.phiH_id (hG Hc 0) (hG_id Hc 0) I) t.pos
  let k := U.val.card.pred
  have hcard : U.val.card = k + 1 := chCardSuccPred U
  let q := U.val.orderEmbOfFin hcard
  have hq : StrictMono q := q.strictMono
  have hmono : StrictMono y := by
    intro a b hab
    exact (OCol83.iota (OCol83.phiH (hG Hc 0) I)
      (OCol83.phiH_comp (hG Hc 0) (hG_comp Hc 0) I)
      (OCol83.phiH_id (hG Hc 0) (hG_id Hc 0) I) U).lt_iff_lt.mp
        (by rw [hy a, hy b]; exact t.increasing hab)
  let label : ChPullLabel Hc fs v := ⟨k, ⟨t.label, y, hmono⟩⟩
  let pulled : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I :=
    ⟨label, q, hq⟩
  refine ⟨pulled, ?_⟩
  change (W.template.onOrder (chPointMap Hc 0 k q hq)).onVertex v
      (fs.realize v label.term) =
    fs.realize v t
  rw [fs.realize_map]
  congr 1
  dsimp [label]
  apply SupportTerm.ext_of_label_eq (by rfl)
  intro a
  change chPoint Hc 0 U.val.card.pred (y a)
    (U.val.orderEmbOfFin (chCardSuccPred U))
    (U.val.orderEmbOfFin (chCardSuccPred U)).strictMono = t.pos a
  rw [chPoint_orderEmb Hc 0 U (y a), hy a]

/-- Substitution in the pulled-back realization is induced by `chMap`. -/
theorem chPullRealize_map (fs : W.template.FiniteSupport)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J) (v : S.Vertex)
    (t : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I) :
    ((chPullTemplate Hc).onOrder f).onVertex v (chPullRealize Hc fs v t) =
      chPullRealize Hc fs v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩ := by
  change (W.template.onOrder (chMap Hc 0 f)).onVertex v
      ((W.template.onOrder (chPointMap Hc 0 t.label.stage t.pos t.increasing)).onVertex v
        (fs.realize v t.label.term)) =
    (W.template.onOrder
      (chPointMap Hc 0 t.label.stage (f ∘ t.pos) (f.strictMono.comp t.increasing))).onVertex v
      (fs.realize v t.label.term)
  rw [← W.template.onOrder_comp]
  exact congrArg (fun e => (W.template.onOrder e).onVertex v (fs.realize v t.label.term))
    (chPointMap_comp Hc 0 f t.label.stage t.pos t.increasing)

/-- A finite family of positions with the same equality and order pattern induces an order
isomorphism between its two finite supports. -/
theorem finiteConfig_orderIso {α : Type v} {I J : Type u} [Fintype α]
    [LinearOrder I] [LinearOrder J]
    (q : α → I) (r : α → J)
    (heq : ∀ a b, q a = q b ↔ r a = r b)
    (hlt : ∀ a b, q a < q b ↔ r a < r b) :
    ∃ e : {x // x ∈ Finset.univ.image q} ≃o {y // y ∈ Finset.univ.image r},
      ∀ a, e ⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩ =
        ⟨r a, Finset.mem_image_of_mem r (Finset.mem_univ a)⟩ := by
  classical
  let U := Finset.univ.image q
  let V := Finset.univ.image r
  have q_exists (x : U) : ∃ a, q a = x.val := by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp x.property
    exact ⟨a, ha⟩
  let qPre (x : U) := Classical.choose (q_exists x)
  have qPre_spec (x : U) : q (qPre x) = x.val := Classical.choose_spec (q_exists x)
  let eFun (x : U) : V :=
    ⟨r (qPre x), Finset.mem_image_of_mem r (Finset.mem_univ _)⟩
  have hcoord (a : α) :
      eFun ⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩ =
        ⟨r a, Finset.mem_image_of_mem r (Finset.mem_univ a)⟩ := by
    apply Subtype.ext
    apply (heq (qPre ⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩) a).1
    rw [qPre_spec]
  have hinj : Function.Injective eFun := by
    intro x y hxy
    apply Subtype.ext
    have hR : r (qPre x) = r (qPre y) := congrArg Subtype.val hxy
    have hQ := (heq (qPre x) (qPre y)).2 hR
    exact (qPre_spec x).symm.trans (hQ.trans (qPre_spec y))
  have hsurj : Function.Surjective eFun := by
    intro y
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp y.property
    refine ⟨⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩, ?_⟩
    apply Subtype.ext
    have hQ :
        q (qPre ⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩) = q a := by
      rw [qPre_spec]
    have hR := (heq _ _).1 hQ
    exact hR.trans ha
  have hstrict : StrictMono eFun := by
    intro x y hxy
    apply (hlt (qPre x) (qPre y)).1
    rw [qPre_spec x, qPre_spec y]
    exact hxy
  refine ⟨{
    toEquiv := Equiv.ofBijective eFun ⟨hinj, hsurj⟩
    map_rel_iff' := ?_
  }, hcoord⟩
  intro x y
  change eFun x ≤ eFun y ↔ x ≤ y
  constructor
  · intro h
    by_contra hnot
    exact (not_lt_of_ge h) (hstrict (lt_of_not_ge hnot))
  · intro h
    exact hstrict.monotone h

/-- In the colimit of any chart kind, the relative order of finite-stage points depends only on
the joint order pattern of their finite support lists. -/
theorem chPointMap_patternKind {α : Type v} {I J : Type u} [Finite α] [Nonempty α]
    [LinearOrder I] [LinearOrder J] (k : α → ℕ)
    (kind : Fin 3) (p : ∀ a, G Hc kind (k a))
    (q : ∀ a, Fin (k a + 1) → I) (r : ∀ a, Fin (k a + 1) → J)
    (hq : ∀ a, StrictMono (q a)) (hr : ∀ a, StrictMono (r a))
    (heq : ∀ a b i j, q a i = q b j ↔ r a i = r b j)
    (hlt : ∀ a b i j, q a i < q b j ↔ r a i < r b j) :
    (∀ a b, chPointMap Hc kind (k a) (q a) (hq a) (p a) =
        chPointMap Hc kind (k b) (q b) (hq b) (p b) ↔
      chPointMap Hc kind (k a) (r a) (hr a) (p a) =
        chPointMap Hc kind (k b) (r b) (hr b) (p b)) ∧
    (∀ a b, chPointMap Hc kind (k a) (q a) (hq a) (p a) <
        chPointMap Hc kind (k b) (q b) (hq b) (p b) ↔
      chPointMap Hc kind (k a) (r a) (hr a) (p a) <
        chPointMap Hc kind (k b) (r b) (hr b) (p b)) := by
  classical
  let := Fintype.ofFinite α
  let α' := Σ a, Fin (k a + 1)
  let q' : α' → I := fun z => q z.1 z.2
  let r' : α' → J := fun z => r z.1 z.2
  have heq' : ∀ a b, q' a = q' b ↔ r' a = r' b := by
    intro a b
    exact heq a.1 b.1 a.2 b.2
  have hlt' : ∀ a b, q' a < q' b ↔ r' a < r' b := by
    intro a b
    exact hlt a.1 b.1 a.2 b.2
  obtain ⟨e, he⟩ := finiteConfig_orderIso q' r' heq' hlt'
  let U := Finset.univ.image q'
  let V := Finset.univ.image r'
  let a0 : α := Classical.arbitrary α
  let z0 : α' := ⟨a0, 0⟩
  let : Nonempty U :=
    ⟨⟨q' z0, Finset.mem_image_of_mem q' (Finset.mem_univ z0)⟩⟩
  let : Nonempty V :=
    ⟨⟨r' z0, Finset.mem_image_of_mem r' (Finset.mem_univ z0)⟩⟩
  let incU : U ↪o I :=
    { toFun := fun x => x.val
      inj' := Subtype.val_injective
      map_rel_iff' := fun {a b} => Iff.rfl }
  let incV : V ↪o J :=
    { toFun := fun x => x.val
      inj' := Subtype.val_injective
      map_rel_iff' := fun {a b} => Iff.rfl }
  let qU (a : α) (i : Fin (k a + 1)) : U :=
    ⟨q a i, Finset.mem_image_of_mem q' (Finset.mem_univ ⟨a, i⟩)⟩
  let rV (a : α) (i : Fin (k a + 1)) : V :=
    ⟨r a i, Finset.mem_image_of_mem r' (Finset.mem_univ ⟨a, i⟩)⟩
  have hqU (a : α) : StrictMono (qU a) := fun i j hij => hq a hij
  have hrV (a : α) : StrictMono (rV a) := fun i j hij => hr a hij
  have hecoord (a : α) (i : Fin (k a + 1)) : e (qU a i) = rV a i := by
    exact he ⟨a, i⟩
  have hincU (a : α) :
      chMap Hc kind incU (chPointMap Hc kind (k a) (qU a) (hqU a) (p a)) =
        chPointMap Hc kind (k a) (q a) (hq a) (p a) := by
    have hcomp := chPointMap_comp Hc kind incU (k a) (qU a) (hqU a)
    have hfun : incU ∘ qU a = q a := by
      funext i
      rfl
    calc
      _ = ((chPointMap Hc kind (k a) (qU a) (hqU a)).trans
          (chMap Hc kind incU)) (p a) := rfl
      _ = (chPointMap Hc kind (k a) (incU ∘ qU a)
          (incU.strictMono.comp (hqU a))) (p a) := congrArg (fun f => f (p a)) hcomp
      _ = chPointMap Hc kind (k a) (q a) (hq a) (p a) := by
        exact congrArg (fun f => f (p a))
          (chPointMap_congr Hc kind (k a)
            (q := incU ∘ qU a) (r := q a)
            (incU.strictMono.comp (hqU a)) (hq a) hfun)
  have hincV (a : α) :
      chMap Hc kind incV (chPointMap Hc kind (k a) (rV a) (hrV a) (p a)) =
        chPointMap Hc kind (k a) (r a) (hr a) (p a) := by
    have hcomp := chPointMap_comp Hc kind incV (k a) (rV a) (hrV a)
    have hfun : incV ∘ rV a = r a := by
      funext i
      rfl
    calc
      _ = ((chPointMap Hc kind (k a) (rV a) (hrV a)).trans
          (chMap Hc kind incV)) (p a) := rfl
      _ = (chPointMap Hc kind (k a) (incV ∘ rV a)
          (incV.strictMono.comp (hrV a))) (p a) := congrArg (fun f => f (p a)) hcomp
      _ = chPointMap Hc kind (k a) (r a) (hr a) (p a) := by
        exact congrArg (fun f => f (p a))
          (chPointMap_congr Hc kind (k a)
            (q := incV ∘ rV a) (r := r a)
            (incV.strictMono.comp (hrV a)) (hr a) hfun)
  have hemap (a : α) :
      chMap Hc kind e.toOrderEmbedding (chPointMap Hc kind (k a) (qU a) (hqU a) (p a)) =
        chPointMap Hc kind (k a) (rV a) (hrV a) (p a) := by
    have hcomp := chPointMap_comp Hc kind e.toOrderEmbedding (k a) (qU a) (hqU a)
    have hfun : e.toOrderEmbedding ∘ qU a = rV a := funext fun i => hecoord a i
    calc
      _ = ((chPointMap Hc kind (k a) (qU a) (hqU a)).trans
          (chMap Hc kind e.toOrderEmbedding)) (p a) := rfl
      _ = (chPointMap Hc kind (k a) (e.toOrderEmbedding ∘ qU a)
          (e.strictMono.comp (hqU a))) (p a) := congrArg (fun f => f (p a)) hcomp
      _ = chPointMap Hc kind (k a) (rV a) (hrV a) (p a) := by
        exact congrArg (fun f => f (p a))
          (chPointMap_congr Hc kind (k a)
            (q := e.toOrderEmbedding ∘ qU a) (r := rV a)
            (e.toOrderEmbedding.strictMono.comp (hqU a)) (hrV a) hfun)
  refine ⟨?_, ?_⟩
  · intro a b
    rw [← hincU a, ← hincU b, ← hincV a, ← hincV b]
    constructor
    · intro hab
      have hA := (chMap Hc kind incU).injective hab
      have hB := congrArg (chMap Hc kind e.toOrderEmbedding) hA
      have hB' : chPointMap Hc kind (k a) (rV a) (hrV a) (p a) =
          chPointMap Hc kind (k b) (rV b) (hrV b) (p b) := by
        rw [← hemap a, ← hemap b]
        exact hB
      exact congrArg (chMap Hc kind incV) hB'
    · intro hab
      have hB := (chMap Hc kind incV).injective hab
      have hE : chMap Hc kind e.toOrderEmbedding
          (chPointMap Hc kind (k a) (qU a) (hqU a) (p a)) =
        chMap Hc kind e.toOrderEmbedding
          (chPointMap Hc kind (k b) (qU b) (hqU b) (p b)) := by
        rw [hemap a, hemap b, hB]
      exact congrArg (chMap Hc kind incU)
        ((chMap Hc kind e.toOrderEmbedding).injective hE)
  · intro a b
    rw [← hincU a, ← hincU b, ← hincV a, ← hincV b]
    rw [(chMap Hc kind incU).lt_iff_lt, (chMap Hc kind incV).lt_iff_lt]
    rw [← hemap a, ← hemap b]
    exact (chMap Hc kind e.toOrderEmbedding).lt_iff_lt.symm

/-- Relative order of finite-stage points in the chart colimit depends only on the joint order
pattern of the finite support lists. -/
theorem chPointMap_pattern {α : Type v} {I J : Type u} [Finite α] [Nonempty α]
    [LinearOrder I] [LinearOrder J] (k : α → ℕ)
    (p : ∀ a, G Hc 0 (k a))
    (q : ∀ a, Fin (k a + 1) → I) (r : ∀ a, Fin (k a + 1) → J)
    (hq : ∀ a, StrictMono (q a)) (hr : ∀ a, StrictMono (r a))
    (heq : ∀ a b i j, q a i = q b j ↔ r a i = r b j)
    (hlt : ∀ a b i j, q a i < q b j ↔ r a i < r b j) :
    (∀ a b, chPointMap Hc 0 (k a) (q a) (hq a) (p a) =
        chPointMap Hc 0 (k b) (q b) (hq b) (p b) ↔
      chPointMap Hc 0 (k a) (r a) (hr a) (p a) =
        chPointMap Hc 0 (k b) (r b) (hr b) (p b)) ∧
    (∀ a b, chPointMap Hc 0 (k a) (q a) (hq a) (p a) <
        chPointMap Hc 0 (k b) (q b) (hq b) (p b) ↔
      chPointMap Hc 0 (k a) (r a) (hr a) (p a) <
        chPointMap Hc 0 (k b) (r b) (hr b) (p b)) :=
  chPointMap_patternKind Hc k 0 p q r hq hr heq hlt

/-- Map a supporting position of a pulled-back term into the base chart colimit. -/
noncomputable def chPullPoint (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I]
    (a : ChPullLabel Hc fs v) (q : Fin (a.stage + 1) → I)
    (hq : StrictMono q) (x : Fin (fs.arity v a.term.label)) : Ch Hc 0 I :=
  chPointMap Hc 0 a.stage q hq (a.term.pos x)

theorem chPointMap_pair_pattern (fs : W.template.FiniteSupport) (v : S.Vertex)
    {a a' b b' : ChPullLabel Hc fs v} (ha : a = a') (hb : b = b')
    {I : Type u} [LinearOrder I]
    (q₀ : Fin (a.stage + 1) → I) (r₀ : Fin (a'.stage + 1) → I)
    (q₁ : Fin (b.stage + 1) → I) (r₁ : Fin (b'.stage + 1) → I)
    (hq₀ : StrictMono q₀) (hr₀ : StrictMono r₀)
    (hq₁ : StrictMono q₁) (hr₁ : StrictMono r₁)
    (heq : ∀ x y, q₀ x = q₁ y ↔
      r₀ (Fin.cast (congrArg (fun l : ChPullLabel Hc fs v => l.stage + 1) ha) x) =
        r₁ (Fin.cast (congrArg (fun l : ChPullLabel Hc fs v => l.stage + 1) hb) y))
    (hlt : ∀ x y, q₀ x < q₁ y ↔
      r₀ (Fin.cast (congrArg (fun l : ChPullLabel Hc fs v => l.stage + 1) ha) x) <
        r₁ (Fin.cast (congrArg (fun l : ChPullLabel Hc fs v => l.stage + 1) hb) y))
    (hltRev : ∀ x y, q₁ y < q₀ x ↔
      r₁ (Fin.cast (congrArg (fun l : ChPullLabel Hc fs v => l.stage + 1) hb) y) <
        r₀ (Fin.cast (congrArg (fun l : ChPullLabel Hc fs v => l.stage + 1) ha) x))
    (x : Fin (fs.arity v a.term.label)) (y : Fin (fs.arity v b.term.label)) :
    (chPullPoint Hc fs v a q₀ hq₀ x = chPullPoint Hc fs v b q₁ hq₁ y ↔
      chPullPoint Hc fs v a' r₀ hr₀
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) ha)) x) =
       chPullPoint Hc fs v b' r₁ hr₁
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) hb)) y)) ∧
    (chPullPoint Hc fs v a q₀ hq₀ x < chPullPoint Hc fs v b q₁ hq₁ y ↔
      chPullPoint Hc fs v a' r₀ hr₀
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) ha)) x) <
       chPullPoint Hc fs v b' r₁ hr₁
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) hb)) y)) := by
  cases ha
  cases hb
  let stage : Bool → ℕ
    | false => a.stage
    | true => b.stage
  let point : ∀ z : Bool, G Hc 0 (stage z)
    | false => a.term.pos x
    | true => b.term.pos y
  let q : ∀ z : Bool, Fin (stage z + 1) → I
    | false => q₀
    | true => q₁
  let r : ∀ z : Bool, Fin (stage z + 1) → I
    | false => r₀
    | true => r₁
  have hq : ∀ z, StrictMono (q z) := by intro z; cases z <;> assumption
  have hr : ∀ z, StrictMono (r z) := by intro z; cases z <;> assumption
  have heq' : ∀ z z' i j, q z i = q z' j ↔ r z i = r z' j := by
    intro z z' i j
    cases z <;> cases z'
    · constructor
      · intro h
        have hij := hq₀.injective h
        subst j
        rfl
      · intro h
        have hij := hr₀.injective h
        subst j
        rfl
    · exact heq i j
    · constructor
      · intro h
        exact ((heq j i).mp h.symm).symm
      · intro h
        exact ((heq j i).mpr h.symm).symm
    · constructor
      · intro h
        have hij := hq₁.injective h
        subst j
        rfl
      · intro h
        have hij := hr₁.injective h
        subst j
        rfl
  have hlt' : ∀ z z' i j, q z i < q z' j ↔ r z i < r z' j := by
    intro z z' i j
    cases z <;> cases z'
    · exact hq₀.lt_iff_lt.trans hr₀.lt_iff_lt.symm
    · exact hlt i j
    · exact hltRev j i
    · exact hq₁.lt_iff_lt.trans hr₁.lt_iff_lt.symm
  have hpat := chPointMap_pattern (Hc := Hc) (α := Bool) (I := I)
    stage point q r hq hr heq' hlt'
  exact ⟨hpat.1 false true, hpat.2 false true⟩

/-- The pulled-back template inherits finite support from the original template. -/
noncomputable def chPullFS (fs : W.template.FiniteSupport) :
      (chPullTemplate Hc).FiniteSupport where
    Lab v := ChPullLabel Hc fs v
    arity _ a := a.stage + 1
    realize := fun {I} _ _ v t => chPullRealize Hc fs v t
    realize_surjective := chPullRealize_surjective Hc fs
    realize_map := chPullRealize_map Hc fs
    pattern_vertex := by
      intro I _ _ v n t s hlabel hpos hlt
      classical
      have pairPattern (i j : Fin n)
          (a : Fin (fs.arity v ((t i).label.term.label)))
          (b : Fin (fs.arity v ((t j).label.term.label))) :
          ((chPullTerm Hc fs v (t i)).pos a = (chPullTerm Hc fs v (t j)).pos b ↔
            (chPullTerm Hc fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel i))) a) =
            (chPullTerm Hc fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel j))) b)) ∧
          ((chPullTerm Hc fs v (t i)).pos a < (chPullTerm Hc fs v (t j)).pos b ↔
            (chPullTerm Hc fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel i))) a) <
            (chPullTerm Hc fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel j))) b)) := by
        exact chPointMap_pair_pattern Hc fs v (hlabel i) (hlabel j)
          (t i).pos (s i).pos (t j).pos (s j).pos
          (t i).increasing (s i).increasing (t j).increasing (s j).increasing
          (fun x y => hpos i j x y) (fun x y => hlt i j x y)
          (fun x y => hlt j i y x) a b
      have hpos' : ∀ i j (a : Fin (fs.arity v ((t i).label.term.label)))
          (b : Fin (fs.arity v ((t j).label.term.label))),
          (chPullTerm Hc fs v (t i)).pos a = (chPullTerm Hc fs v (t j)).pos b ↔
            (chPullTerm Hc fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel i))) a) =
            (chPullTerm Hc fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel j))) b) := by
        intro i j a b
        exact (pairPattern i j a b).1
      have hlt' : ∀ i j (a : Fin (fs.arity v ((t i).label.term.label)))
          (b : Fin (fs.arity v ((t j).label.term.label))),
          (chPullTerm Hc fs v (t i)).pos a < (chPullTerm Hc fs v (t j)).pos b ↔
            (chPullTerm Hc fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel i))) a) <
            (chPullTerm Hc fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel j))) b) := by
        intro i j a b
        exact (pairPattern i j a b).2
      have hlabel' : ∀ i, (chPullTerm Hc fs v (t i)).label =
          (chPullTerm Hc fs v (s i)).label :=
        fun i => congrArg (fun l : ChPullLabel Hc fs v => l.term.label) (hlabel i)
      have hresult := fs.pattern_vertex (I := Ch Hc 0 I) v
        (fun i => chPullTerm Hc fs v (t i)) (fun i => chPullTerm Hc fs v (s i))
        hlabel' hpos' hlt'
      simp only [chPullRealize_eq]
      exact hresult
    pattern_edge := by
      intro I _ _ i j h a b p p' q q' hp hp' hq hq' hpat
      classical
      let stage : Bool → ℕ
        | false => a.stage
        | true => b.stage
      let qpos : ∀ z : Bool, Fin (stage z + 1) → I
        | false => p
        | true => q
      let rpos : ∀ z : Bool, Fin (stage z + 1) → I
        | false => p'
        | true => q'
      have hqpos : ∀ z, StrictMono (qpos z) := by
        intro z
        cases z with
        | false => exact hp
        | true => exact hq
      have hrpos : ∀ z, StrictMono (rpos z) := by
        intro z
        cases z with
        | false => exact hp'
        | true => exact hq'
      have hEq : ∀ x y k l, qpos x k = qpos y l ↔ rpos x k = rpos y l := by
        intro x y k l
        cases x with
        | false =>
          cases y with
          | false =>
            constructor
            · intro hxy
              have hkl := hp.injective hxy
              subst l
              rfl
            · intro hxy
              have hkl := hp'.injective hxy
              subst l
              rfl
          | true => exact hpat k l |>.1
        | true =>
          cases y with
          | false =>
            constructor
            · intro hxy
              exact ((hpat l k).1.mp hxy.symm).symm
            · intro hxy
              exact ((hpat l k).1.mpr hxy.symm).symm
          | true =>
            constructor
            · intro hxy
              have hkl := hq.injective hxy
              subst l
              rfl
            · intro hxy
              have hkl := hq'.injective hxy
              subst l
              rfl
      have hLt : ∀ x y k l, qpos x k < qpos y l ↔ rpos x k < rpos y l := by
        intro x y k l
        cases x with
        | false =>
          cases y with
          | false =>
            change p k < p l ↔ p' k < p' l
            exact hp.lt_iff_lt.trans hp'.lt_iff_lt.symm
          | true => exact hpat k l |>.2.1
        | true =>
          cases y with
          | false => exact hpat l k |>.2.2
          | true =>
            change q k < q l ↔ q' k < q' l
            exact hq.lt_iff_lt.trans hq'.lt_iff_lt.symm
      let ta : SupportTerm (ChPullLabel Hc fs i) (fun x => x.stage + 1) I :=
        ⟨a, p, hp⟩
      let ta' : SupportTerm (ChPullLabel Hc fs i) (fun x => x.stage + 1) I :=
        ⟨a, p', hp'⟩
      let tb : SupportTerm (ChPullLabel Hc fs j) (fun x => x.stage + 1) I :=
        ⟨b, q, hq⟩
      let tb' : SupportTerm (ChPullLabel Hc fs j) (fun x => x.stage + 1) I :=
        ⟨b, q', hq'⟩
      have hposPattern : ∀ x y,
          ((chPullTerm Hc fs i ta).pos x = (chPullTerm Hc fs j tb).pos y ↔
            (chPullTerm Hc fs i ta').pos x = (chPullTerm Hc fs j tb').pos y) ∧
          ((chPullTerm Hc fs i ta).pos x < (chPullTerm Hc fs j tb).pos y ↔
            (chPullTerm Hc fs i ta').pos x < (chPullTerm Hc fs j tb').pos y) ∧
          ((chPullTerm Hc fs j tb).pos y < (chPullTerm Hc fs i ta).pos x ↔
            (chPullTerm Hc fs j tb').pos y < (chPullTerm Hc fs i ta').pos x) := by
        intro x y
        have hpointPattern := chPointMap_pattern (Hc := Hc) (α := Bool) (I := I)
          stage (fun
            | false => a.term.pos x
            | true => b.term.pos y)
          qpos rpos hqpos hrpos hEq hLt
        exact ⟨hpointPattern.1 false true, hpointPattern.2 false true,
          hpointPattern.2 true false⟩
      have hresult := fs.pattern_edge (I := Ch Hc 0 I) h
        a.term.label b.term.label (chPullTerm Hc fs i ta).pos
        (chPullTerm Hc fs i ta').pos (chPullTerm Hc fs j tb).pos
        (chPullTerm Hc fs j tb').pos
        (chPullTerm Hc fs i ta).increasing (chPullTerm Hc fs i ta').increasing
        (chPullTerm Hc fs j tb).increasing (chPullTerm Hc fs j tb').increasing
        hposPattern
      change
        (((W.template.present (Ch Hc 0 I)).edge h)
          (chPullRealize Hc fs i ta) = chPullRealize Hc fs j tb ↔
          ((W.template.present (Ch Hc 0 I)).edge h)
            (chPullRealize Hc fs i ta') = chPullRealize Hc fs j tb')
      simp only [chPullRealize_eq]
      exact hresult

/-- The inclusions of the evaluation on the values of the old template `F` (3364
"X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"; 3368 "X_H → Y_H → L_H componentwise strong over
X_H → L_H"): `ι : F(J_I) → F(Z_I)` and `λ : F(Z_I) → F(J_I + W_I)` with `λ ∘ ι = F(inl)`. -/
structure XYTrans83G (Hc : Hulls83G SL) : Type (u + 1) where
  /-- The vertexwise embedding from the base diagram to the upper diagram. -/
  ι : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((W.template.present (Ch Hc 0 I)).obj v).carrier ↪[K.τ]
      ((W.template.present (Ch Hc 1 I)).obj v).carrier
  /-- The vertexwise embedding from the upper diagram to the enlarged chart. -/
  lam : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((W.template.present (Ch Hc 1 I)).obj v).carrier ↪[K.τ]
      ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).obj v).carrier
  ι_strong : ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)
  lam_strong : ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v)
  ι_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
    (ι I j).comp ((W.template.present (Ch Hc 0 I)).edge h) =
      ((W.template.present (Ch Hc 1 I)).edge h).comp (ι I i)
  lam_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
    (lam I j).comp ((W.template.present (Ch Hc 1 I)).edge h) =
      ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h).comp (lam I i)
  ι_nat : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
    (f : I ↪o J) v x,
    ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) =
      (W.template.onOrder (chMap Hc 1 f)).onVertex v (ι I v x)
  lam_ι : ∀ (I : Type u) [LinearOrder I] [Nonempty I] v x,
    lam I v (ι I v x) =
      (W.template.onOrder (sumLexEmbedLeftIncl (Ch Hc 0 I) (Ch Hc 2 I))).onVertex v x

/-- The doubled-shape system of the pair template at `I`: base copy `F(J_I)`, extension copy
`F(Z_I)`, edge the inclusion `ι_I` (any-scheme form of `pairPresent83`). -/
noncomputable def FbPresent (Hc : Hulls83G SL) (XY : XYTrans83G Hc)
    (I : Type u) [LinearOrder I] [Nonempty I] : SystemObject K S.doubled where
  obj
    | Sum.inl v => (W.template.present (Ch Hc 0 I)).obj v
    | Sum.inr v => (W.template.present (Ch Hc 1 I)).obj v
  inK
    | Sum.inl v => (W.template.present (Ch Hc 0 I)).inK v
    | Sum.inr v => (W.template.present (Ch Hc 1 I)).inK v
  edge {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact XY.ι I i
    | Sum.inl i, Sum.inl j, h => (W.template.present (Ch Hc 0 I)).edge h
    | Sum.inr i, Sum.inr j, h => (W.template.present (Ch Hc 1 I)).edge h
    | Sum.inr _, Sum.inl _, h => False.elim h
  edge_strong {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact XY.ι_strong I i
    | Sum.inl i, Sum.inl j, h => (W.template.present (Ch Hc 0 I)).edge_strong h
    | Sum.inr i, Sum.inr j, h => (W.template.present (Ch Hc 1 I)).edge_strong h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- The order maps of the pair template (any-scheme form of `pairOnOrder83`). -/
noncomputable def FbOnOrder (Hc : Hulls83G SL) (XY : XYTrans83G Hc)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J) :
    SystemArrow K S.doubled (FbPresent Hc XY I) (FbPresent Hc XY J) where
  onVertex
    | Sum.inl v => (W.template.onOrder (chMap Hc 0 f)).onVertex v
    | Sum.inr v => (W.template.onOrder (chMap Hc 1 f)).onVertex v
  onVertex_strong
    | Sum.inl v => (W.template.onOrder (chMap Hc 0 f)).onVertex_strong v
    | Sum.inr v => (W.template.onOrder (chMap Hc 1 f)).onVertex_strong v
  comm {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        ext x
        exact (XY.ι_nat I J f i x).symm
    | Sum.inl i, Sum.inl j, h => (W.template.onOrder (chMap Hc 0 f)).comm h
    | Sum.inr i, Sum.inr j, h => (W.template.onOrder (chMap Hc 1 f)).comm h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- **The pair template `F^b`** (any-scheme form of `pairTemplate83`): values `F(J_I) → F(Z_I)`,
order maps `F(J_f)`, `F(Z_f)`. Functoriality from `infra_83_colMap_functor` and the template
laws of `W.template`. -/
noncomputable def Fb (Hc : Hulls83G SL) (XY : XYTrans83G Hc)
    (hfun : (∀ (I : Type u) [LinearOrder I],
        chMap Hc 0 (OrderIso.refl I).toOrderEmbedding = (OrderIso.refl _).toOrderEmbedding ∧
        chMap Hc 1 (OrderIso.refl I).toOrderEmbedding = (OrderIso.refl _).toOrderEmbedding) ∧
      (∀ (I I' I'' : Type u) [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
        (f : I ↪o I') (g : I' ↪o I''),
        chMap Hc 0 (f.trans g) = (chMap Hc 0 f).trans (chMap Hc 0 g) ∧
        chMap Hc 1 (f.trans g) = (chMap Hc 1 f).trans (chMap Hc 1 g))) :
    TermTemplate K S.doubled where
  present I _ _ := FbPresent Hc XY I
  onOrder f := FbOnOrder Hc XY f
  onOrder_id
    | Sum.inl v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.1 _).1
        exact (show _ = _ from this).trans (W.template.onOrder_id v x)
    | Sum.inr v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.1 _).2
        exact (show _ = _ from this).trans (W.template.onOrder_id v x)
  onOrder_comp f g
    | Sum.inl v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.2 _ _ _ f g).1
        exact this.trans (W.template.onOrder_comp _ _ v x)
    | Sum.inr v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.2 _ _ _ f g).2
        exact this.trans (W.template.onOrder_comp _ _ v x)


end Charts83G
end AEC
