/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralCharts
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart orders on H have the size of H and are padded.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The chart sorts are small: a hull of `k + 1` sample points is a quotient of the terms in
`(k + 1) · r` variables, so it has size at most `|L| + ℵ₀`. -/
theorem charts83_G_card_le {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) (k : ℕ) (κ : Cardinal.{u})
    (h0 : ℵ₀ ≤ κ) (hL : SL.L.card ≤ κ) : #(Charts83G.G Hc t k) ≤ κ := by
  refine (Cardinal.mk_subtype_le _).trans ?_
  refine (Cardinal.mk_le_of_surjective (Quotient.mk_surjective (s := Hull83.hullSetoid
    (L := SL.L) (Charts83G.wit Hc k).v))).trans ?_
  refine (Language.Term.card_le).trans (max_le h0 ?_)
  rw [Cardinal.mk_sum, Cardinal.lift_uzero]
  have hv : Cardinal.lift.{u} #(Fin (k + 1) × Fin SL.r) ≤ κ :=
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := Fin (k + 1) × Fin SL.r))).trans h0
  have hf : #(Σ i, SL.L.Functions i) ≤ κ := by
    refine le_trans ?_ hL
    rw [Language.card_eq_card_functions_add_card_relations, Cardinal.mk_sigma]
    simp only [Cardinal.lift_id]
    exact le_self_add
  exact (add_le_add hv hf).trans (Cardinal.add_eq_self h0).le

/-- The slot entries move along the transition maps (`hullMap` relabels variables). -/
theorem charts83_hG_slotEl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) {k l : ℕ}
    (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)) :
    Charts83G.hG Hc t e (Charts83G.slotEl Hc t k a) = Charts83G.slotEl Hc t l (e a) := rfl

/-- The slot entries are increasing (`Hc.hρ`, 3366). -/
theorem charts83_slotEl_mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) (k : ℕ) {a b : Fin (k + 1)}
    (hab : a < b) : Charts83G.slotEl Hc t k a < Charts83G.slotEl Hc t k b := by
  rw [Charts83G.lt_iff]
  have h := (SL.realize_slotρ (Charts83G.slot t) _ _).1
    (Hull83.witB_realize2 Hc.hJ Hc.hρ k hab (Charts83G.slot t))
  fin_cases t
  · exact h.1 rfl
  · exact h.2.1 rfl
  · exact h.2.2 rfl

/-- `I` embeds in each chart order through the slot entries of the singletons. -/
theorem charts83_coord_emb {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) (I : Type u) [LinearOrder I] :
    Nonempty (I ↪o Charts83G.Ch Hc t I) := by
  obtain ⟨g, -⟩ := OCol83.exists_coord_embedding (OCol83.phiH (Charts83G.hG Hc t) I)
    (OCol83.phiH_comp (Charts83G.hG Hc t) (Charts83G.hG_comp Hc t) I)
    (OCol83.phiH_id (Charts83G.hG Hc t) (Charts83G.hG_id Hc t) I)
    (fun s i hi => Charts83G.slotEl Hc t _ (OCol83.pos s i hi))
    (fun {s t'} hst i hi => by
      change Charts83G.hG Hc t (placeSucc hst s.property t'.property) _ = _
      rw [charts83_hG_slotEl, OCol83.pos_place])
    (fun s i i' hi hi' hii' => charts83_slotEl_mono Hc t _ (OCol83.pos_strictMono s i i' hi hi'
      hii'))
  exact ⟨g⟩

/-- English (Lemma 8.3 proof, 3362-3366): "Let H be a well-order of a sufficiently closed input
size λ ... The increasing distinguished sequences pad the chart orders." On a well-order `I` with
`ℵ₀ ≤ |I|` and `|L| ≤ |I|` the chart orders `J_I, Z_I, W_I` and `J_I + W_I` have size `|I|` (at
most `|I|` finite subsets, each hull of size at most `|L| + ℵ₀`; at least `|I|` slot entries) and
are padded (the slot entries of the singletons form an increasing copy of `I`, by `Hc.hρ`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`. -/
theorem infra_83_charts_size_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] [WellFoundedLT I]
 (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    (∀ t, #(Charts83G.Ch Hc t I) = #I ∧ IsPadded (Charts83G.Ch Hc t I)) ∧
    #(Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) = #I ∧
      IsPadded (Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) := by
  classical
  have hinf : Infinite I := Cardinal.infinite_iff.mpr h0
  have hpI : IsPadded I := ⟨⟨Set.univ, Cardinal.mk_univ, (Subrelation.wf (fun {a b} h => h)
    (InvImage.wf (fun x : (Set.univ : Set I) => x.val) wellFounded_lt))⟩⟩
  have hc : ∀ t, #(Charts83G.Ch Hc t I) = #I := by
    intro t
    refine le_antisymm ?_ (Cardinal.mk_le_of_injective (charts83_coord_emb Hc t I).some.injective)
    refine (OCol83.card_col_le (OCol83.phiH (Charts83G.hG Hc t) I)
      (OCol83.phiH_comp (Charts83G.hG Hc t) (Charts83G.hG_comp Hc t) I) #I (fun s =>
        charts83_G_card_le Hc t _ _ h0 hL)).trans ?_
    refine (mul_le_mul_left (Cardinal.mk_subtype_le _) _).trans ?_
    rw [Cardinal.mk_finset_of_infinite]
    exact (Cardinal.mul_eq_self h0).le
  have hs : #(Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) = #I := by
    change #(Charts83G.Ch Hc 0 I ⊕ Charts83G.Ch Hc 2 I) = #I
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hc, hc]
    exact Cardinal.add_eq_self h0
  refine ⟨fun t => ⟨hc t, General.isPadded_of_embedding hpI (charts83_coord_emb Hc t I).some (hc
    t)⟩, hs, ?_⟩
  exact General.isPadded_of_embedding hpI ((charts83_coord_emb Hc 0 I).some.trans
    (OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x)) (fun a b h =>
      Sum.Lex.inl_lt_inl_iff.2 h))) hs

/-- Chart orders retain the input cardinal and padding for any padded input order; well-foundedness
is needed only when padding must be obtained from the input itself. -/
theorem infra_83_charts_size_padded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (I : Type u) [LinearOrder I]
 (hI : IsPadded I) (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    ∀ t, #(Charts83G.Ch Hc t I) = #I ∧ IsPadded (Charts83G.Ch Hc t I) := by
  classical
  have hinf : Infinite I := Cardinal.infinite_iff.mpr h0
  have hc : ∀ t, #(Charts83G.Ch Hc t I) = #I := by
    intro t
    refine le_antisymm ?_ (Cardinal.mk_le_of_injective (charts83_coord_emb Hc t I).some.injective)
    refine (OCol83.card_col_le (OCol83.phiH (Charts83G.hG Hc t) I)
      (OCol83.phiH_comp (Charts83G.hG Hc t) (Charts83G.hG_comp Hc t) I)
      #I (fun s => charts83_G_card_le Hc t _ _ h0 hL)).trans ?_
    refine (mul_le_mul_left (Cardinal.mk_subtype_le _) _).trans ?_
    rw [Cardinal.mk_finset_of_infinite]
    exact (Cardinal.mul_eq_self h0).le
  intro t
  exact ⟨hc t, General.isPadded_of_embedding hI (charts83_coord_emb Hc t I).some (hc t)⟩

end
end AEC
