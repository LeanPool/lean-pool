/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.OrderColimit83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the order maps of the chart colimits are functorial.
-/

@[expose] public section

namespace AEC
section

universe u


/-- Order embeddings between finite ordinals of the same size are equal. -/
theorem fin_emb_eq83 {a b : ℕ} (hab : a = b) (e1 e2 : Fin a ↪o Fin b) : e1 = e2 := by
  subst hab
  exact DFunLike.coe_injective ((StrictMono.eq_id e1.strictMono).trans
    (StrictMono.eq_id e2.strictMono).symm)

/-- Equal index sets of the same size as `s` receive `ι_s x` along any order cast. -/
theorem iota_cast83 {H : ℕ → Type u} [∀ k, LinearOrder (H k)]
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
    (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p))
    {I J : Type u} [LinearOrder J] {s : OCol83.Idx I} {t1 t2 : OCol83.Idx J}
    (h12 : t1 = t2)
    (hc : t1.val.card = s.val.card) (e1 : Fin (s.val.card.pred + 1) ↪o Fin (t1.val.card.pred + 1))
    (e2 : Fin (s.val.card.pred + 1) ↪o Fin (t2.val.card.pred + 1)) (x : H s.val.card.pred) :
    OCol83.iota (OCol83.phiH h J) (OCol83.phiH_comp h hcomp J)
      (OCol83.phiH_id h hid J) t1 (h e1 x) =
      OCol83.iota (OCol83.phiH h J) (OCol83.phiH_comp h hcomp J)
        (OCol83.phiH_id h hid J) t2 (h e2 x) := by
  subst h12
  rw [fin_emb_eq83 (by rw [hc]) e1 e2]

/-- English (Lemma 8.3, 3339): "a fixed set-sized finitary term template F^b" (a template is
functorial in order embeddings, Definition 5.2). The order maps `OCol83.colMap` of the chart colimit
over the nonempty finite subsets send the identity to the identity and compose.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(`onOrder_id`/`onOrder_comp` of `F^b`); model-independent, about the shared `OCol83`. -/
theorem infra_83_colMap_functor {H : ℕ → Type u} [∀ k, LinearOrder (H k)]
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
    (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)) :
    (∀ (I : Type u) [LinearOrder I],
      OCol83.colMap h hid hcomp (OrderIso.refl I).toOrderEmbedding =
        (OrderIso.refl _).toOrderEmbedding) ∧
    (∀ (I I' I'' : Type u) [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
      (f : I ↪o I') (g : I' ↪o I''),
      OCol83.colMap h hid hcomp (f.trans g) =
        (OCol83.colMap h hid hcomp f).trans (OCol83.colMap h hid hcomp g)) := by
  refine ⟨fun I _ => ?_, fun I I' I'' _ _ _ f g => ?_⟩
  · refine DFunLike.ext _ _ fun j => ?_
    obtain ⟨s, x, rfl⟩ := OCol83.iota_surj _ _ (OCol83.phiH_id h hid I) j
    rw [OCol83.colMap_iota]
    conv_rhs => rw [← hid _ x]
    exact iota_cast83 h hid hcomp (s := s) (Subtype.ext (by ext a; simp [imageIndex]))
      (imageIndex_card (OrderIso.refl I).toOrderEmbedding s) _ _ x
  · refine DFunLike.ext _ _ fun j => ?_
    obtain ⟨s, x, rfl⟩ := OCol83.iota_surj _ _ (OCol83.phiH_id h hid I) j
    rw [RelEmbedding.trans_apply, OCol83.colMap_iota, OCol83.colMap_iota, OCol83.colMap_iota,
      ← hcomp]
    exact iota_cast83 h hid hcomp (s := s) (imageIndex_trans f g s)
      (imageIndex_card (f.trans g) s) _ _ x

end
end AEC
