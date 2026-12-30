/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83SampleLikeY

/-!
# Lemma 8.3: directed colimits of chart orders

For a functor of linear orders indexed by the nonempty finite subsets of `I` (along `⊆`),
the directed colimit `J_I` is a linear order with compatible order embeddings
`ι_s : G s ↪o J_I` covering it. Applied to the chart orders of the `X`/`Y`-pieces this gives
`F_X(I) ≅ F(J_I)` and `F_Y(I) ≅ F(Z_I)`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

namespace OCol83

variable {I : Type u} [LinearOrder I]

/-- Nonempty finite supports. -/
abbrev Idx (I : Type u) := {s : Finset I // s.Nonempty}

/-- Union of supports. -/
def up (s t : Idx I) : Idx I := ⟨s.val ∪ t.val, s.property.mono Finset.subset_union_left⟩

/-- Position of a point of a support in its successor-length enumeration. -/
noncomputable def pos (s : Idx I) (i : I) (hi : i ∈ s.val) : Fin (s.val.card.pred + 1) :=
  Fin.cast (Nat.succ_pred (Finset.card_pos.mpr s.property).ne').symm
    ((s.val.orderIsoOfFin rfl).symm ⟨i, hi⟩)

theorem pos_place {s t : Idx I} (hst : s.val ⊆ t.val) (i : I) (hi : i ∈ s.val) :
    placeSucc hst s.property t.property (pos s i hi) = pos t i (hst hi) := by
  apply Fin.ext
  simp [placeSucc, placeEmb_apply, pos, Finset.orderEmbOfFin]

/-- Positions are preserved by the cast along the image of an index under an order embedding. -/
theorem pos_indexCast {I' : Type u} [LinearOrder I'] (f : I ↪o I') (s : Idx I) (i : I)
    (hi : i ∈ s.val) :
    indexCast f s (pos s i hi) = pos (imageIndex f s) (f i)
      (Finset.mem_map_of_mem f.toEmbedding hi) := by
  apply Fin.ext
  have key : ((imageIndex f s).val.orderIsoOfFin rfl).symm ⟨f i,
    Finset.mem_map_of_mem f.toEmbedding hi⟩ =
      Fin.cast (imageIndex_card f s).symm ((s.val.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
    rw [OrderIso.symm_apply_eq]
    apply Subtype.ext
    have h1 := orderEmbOfFin_orderMap f s.val ((s.val.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    have h2 : s.val.orderEmbOfFin rfl ((s.val.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [h2] at h1
    rw [Finset.coe_orderIsoOfFin_apply]
    exact h1.symm
  simp only [indexCast, pos, Fin.val_cast, OrderIso.coe_toOrderEmbedding,
    Fin.castOrderIso_apply, key]

theorem pos_strictMono (s : Idx I) (i i' : I) (hi : i ∈ s.val) (hi' : i' ∈ s.val) (h : i < i') :
    pos s i hi < pos s i' hi' := by
  have : (s.val.orderIsoOfFin rfl).symm ⟨i, hi⟩ < (s.val.orderIsoOfFin rfl).symm ⟨i', hi'⟩ :=
    (s.val.orderIsoOfFin rfl).symm.strictMono (show (⟨i, hi⟩ : s.val) < ⟨i', hi'⟩ from h)
  exact this


variable {G : Idx I → Type u} [∀ s, LinearOrder (G s)]
  (φ : ∀ {s t : Idx I}, s.val ⊆ t.val → G s ↪o G t)

omit [LinearOrder I] in
theorem le_iff_push (hcomp : ∀ {s t u : Idx I} (h1 : s.val ⊆ t.val) (h2 : t.val ⊆ u.val) (x : G s),
      φ (h1.trans h2) x = φ h2 (φ h1 x))
    {s t u w : Idx I} (hs : s.val ⊆ u.val) (ht : t.val ⊆ u.val) (huw : u.val ⊆ w.val)
    (a : G s) (b : G t) :
    φ (hs.trans huw) a ≤ φ (ht.trans huw) b ↔ φ hs a ≤ φ ht b := by
  rw [hcomp hs huw, hcomp ht huw]
  exact (φ huw).le_iff_le

theorem le_indep (hcomp : ∀ {s t u : Idx I} (h1 : s.val ⊆ t.val) (h2 : t.val ⊆ u.val) (x : G s),
      φ (h1.trans h2) x = φ h2 (φ h1 x))
    {s t u u' : Idx I} (hs : s.val ⊆ u.val) (ht : t.val ⊆ u.val) (hs' : s.val ⊆ u'.val)
    (ht' : t.val ⊆ u'.val)
    (a : G s) (b : G t) : φ hs a ≤ φ ht b ↔ φ hs' a ≤ φ ht' b :=
  (le_iff_push φ hcomp (w := up u u') hs ht Finset.subset_union_left a b).symm.trans
    (le_iff_push φ hcomp (w := up u u') hs' ht' Finset.subset_union_right a b)

theorem eq_indep (hcomp : ∀ {s t u : Idx I} (h1 : s.val ⊆ t.val) (h2 : t.val ⊆ u.val) (x : G s),
      φ (h1.trans h2) x = φ h2 (φ h1 x))
    {s t u u' : Idx I} (hs : s.val ⊆ u.val) (ht : t.val ⊆ u.val) (hs' : s.val ⊆ u'.val)
    (ht' : t.val ⊆ u'.val)
    (a : G s) (b : G t) : φ hs a = φ ht b ↔ φ hs' a = φ ht' b := by
  rw [le_antisymm_iff, le_antisymm_iff, le_indep φ hcomp hs ht hs' ht',
    le_indep φ hcomp ht hs ht' hs']

/-- Canonical comparison at the union of the supports. -/
def leS (a b : Σ s, G s) : Prop :=
  φ (t := up a.1 b.1) Finset.subset_union_left a.2 ≤
    φ (t := up a.1 b.1) Finset.subset_union_right b.2

/-- Canonical identification at the union of the supports. -/
def eqS (a b : Σ s, G s) : Prop :=
  φ (t := up a.1 b.1) Finset.subset_union_left a.2 =
    φ (t := up a.1 b.1) Finset.subset_union_right b.2

variable (hcomp : ∀ {s t u : Idx I} (h1 : s.val ⊆ t.val) (h2 : t.val ⊆ u.val) (x : G s),
      φ (h1.trans h2) x = φ h2 (φ h1 x))
include hcomp

theorem leS_iff {a b : Σ s, G s} {u : Idx I} (ha : a.1.val ⊆ u.val) (hb : b.1.val ⊆ u.val) :
    leS φ a b ↔ φ ha a.2 ≤ φ hb b.2 :=
  le_indep φ hcomp _ _ ha hb a.2 b.2

theorem eqS_iff {a b : Σ s, G s} {u : Idx I} (ha : a.1.val ⊆ u.val) (hb : b.1.val ⊆ u.val) :
    eqS φ a b ↔ φ ha a.2 = φ hb b.2 :=
  eq_indep φ hcomp _ _ ha hb a.2 b.2

/-- The colimit setoid. -/
def setoid : Setoid (Σ s, G s) where
  r := eqS φ
  iseqv := by
    refine ⟨fun a => rfl, fun {a b} h => ?_, fun {a b c} hab hbc => ?_⟩
    · exact ((eqS_iff φ hcomp (u := up a.1 b.1) Finset.subset_union_right
        Finset.subset_union_left).2 ((eqS_iff φ hcomp _ _).1 h).symm)
    · let w : Idx I := up (up a.1 b.1) c.1
      have ha : a.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
      have hb : b.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
      have hc : c.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
      exact (eqS_iff φ hcomp ha hc).2 (((eqS_iff φ hcomp ha hb).1 hab).trans
        ((eqS_iff φ hcomp hb hc).1 hbc))


/-- **The directed colimit `J_I` of the orders.** -/
def Col : Type u := Quotient (setoid φ hcomp)

/-- The colimit order. -/
def leC : Col φ hcomp → Col φ hcomp → Prop :=
  Quotient.lift₂ (leS φ) fun a b a' b' haa hbb => by
    let w : Idx I := up (up a.1 b.1) (up a'.1 b'.1)
    have ha : a.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
    have hb : b.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
    have ha' : a'.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
    have hb' : b'.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
    have e1 := (eqS_iff φ hcomp ha ha').1 haa
    have e2 := (eqS_iff φ hcomp hb hb').1 hbb
    apply propext
    rw [leS_iff φ hcomp ha hb, leS_iff φ hcomp ha' hb', e1, e2]

noncomputable instance instLinearOrderCol : LinearOrder (Col φ hcomp) :=
  { le := leC φ hcomp
    le_refl := fun x => Quotient.inductionOn x fun a => le_refl _
    le_trans := fun x y z => Quotient.inductionOn₃ x y z fun a b c hab hbc => by
      let w : Idx I := up (up a.1 b.1) c.1
      have ha : a.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
      have hb : b.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
      have hc : c.1.val ⊆ w.val := fun x hx => by simp [w, up, hx]
      exact (leS_iff φ hcomp ha hc).2 (((leS_iff φ hcomp ha hb).1 hab).trans
        ((leS_iff φ hcomp hb hc).1 hbc))
    le_antisymm := fun x y => Quotient.inductionOn₂ x y fun a b hab hba =>
      Quotient.sound (le_antisymm hab ((leS_iff φ hcomp (u := up a.1 b.1)
        Finset.subset_union_right Finset.subset_union_left).1 hba))
    le_total := fun x y => Quotient.inductionOn₂ x y fun a b =>
      (le_total (φ (t := up a.1 b.1) Finset.subset_union_left a.2)
        (φ (t := up a.1 b.1) Finset.subset_union_right b.2)).imp id
        (fun h => (leS_iff φ hcomp (u := up a.1 b.1) Finset.subset_union_right
          Finset.subset_union_left).2 h)
    toDecidableLE := Classical.decRel _ }

instance instNonemptyCol [Nonempty I] [∀ s, Nonempty (G s)] : Nonempty (Col φ hcomp) :=
  let s0 : Idx I := ⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩
  ⟨Quotient.mk _ ⟨s0, Classical.arbitrary _⟩⟩

variable (hid : ∀ (s : Idx I) (x : G s), φ (Finset.Subset.refl s.val) x = x)
include hid

/-- The colimit injections `ι_s : G s ↪o J_I`. -/
noncomputable def iota (s : Idx I) : G s ↪o Col φ hcomp :=
  OrderEmbedding.ofMapLEIff (fun x => Quotient.mk (setoid φ hcomp) ⟨s, x⟩) fun x y => by
    change leS φ ⟨s, x⟩ ⟨s, y⟩ ↔ x ≤ y
    rw [leS_iff φ hcomp (u := s) (Finset.Subset.refl _) (Finset.Subset.refl _), hid, hid]

theorem iota_comp {s t : Idx I} (hst : s.val ⊆ t.val) (x : G s) :
    iota φ hcomp hid t (φ hst x) = iota φ hcomp hid s x :=
  Quotient.sound ((eqS_iff φ hcomp (u := t) (Finset.Subset.refl _) hst).2 (hid t _))

/-- **Compatibility of the colimit injections.** -/
theorem iota_compat {s t : Idx I} (hst : s.val ⊆ t.val) :
    (φ hst).trans (iota φ hcomp hid t) = iota φ hcomp hid s := by
  ext x
  exact iota_comp φ hcomp hid hst x

theorem iota_surj (j : Col φ hcomp) : ∃ s x, iota φ hcomp hid s x = j :=
  Quotient.inductionOn j fun a => ⟨a.1, a.2, rfl⟩

/-- **Finitely many points of `J_I` lie in one `ι_u`.** -/
theorem exists_common [Nonempty I] {m : ℕ} (j : Fin m → Col φ hcomp) :
    ∃ (u : Idx I) (x : Fin m → G u), ∀ i, iota φ hcomp hid u (x i) = j i := by
  classical
  choose s x hx using fun i => iota_surj φ hcomp hid (j i)
  let s0 : Idx I := ⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩
  let u : Idx I :=
    ⟨(Finset.univ.sup fun i => (s i).val) ∪ s0.val, s0.property.mono Finset.subset_union_right⟩
  have hsub : ∀ i, (s i).val ⊆ u.val := fun i y hy =>
    Finset.mem_union_left _ (Finset.mem_sup.2 ⟨i, Finset.mem_univ _, hy⟩)
  exact ⟨u, fun i => φ (hsub i) (x i), fun i => (iota_comp φ hcomp hid (hsub i) (x i)).trans (hx i)⟩


/-- **Universal property of `J_I`**: compatible order embeddings `κ_s : G s ↪o T` factor
through a unique-on-generators order embedding `J_I ↪o T`. -/
noncomputable def lift {T : Type*} [LinearOrder T] (κ : ∀ s, G s ↪o T)
    (hκ : ∀ {s t : Idx I} (hst : s.val ⊆ t.val) (x : G s), κ t (φ hst x) = κ s x) :
    Col φ hcomp ↪o T :=
  OrderEmbedding.ofMapLEIff
    (Quotient.lift (fun a : Σ s, G s => κ a.1 a.2) fun a b hab => by
      have h1 := (eqS_iff φ hcomp (u := up a.1 b.1) Finset.subset_union_left
        Finset.subset_union_right).1 hab
      exact (hκ _ a.2).symm.trans ((congrArg _ h1).trans (hκ _ b.2)))
    fun x y => Quotient.inductionOn₂ x y fun a b => by
      change κ a.1 a.2 ≤ κ b.1 b.2 ↔ leS φ a b
      rw [← hκ (t := up a.1 b.1) Finset.subset_union_left a.2,
        ← hκ (t := up a.1 b.1) Finset.subset_union_right b.2]
      exact (κ _).le_iff_le


omit hid in
/-- **Size of the colimit order**: if every `G s` has size at most `κ`, then
`#J_I ≤ #(finite supports of I) · κ`. -/
theorem card_col_le (κ : Cardinal.{u}) (hG : ∀ s, #(G s) ≤ κ) :
    #(Col φ hcomp) ≤ #(Idx I) * κ := by
  refine (Cardinal.mk_le_of_surjective (Quotient.mk_surjective (s := setoid φ hcomp))).trans ?_
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ hG).trans (Cardinal.sum_const' _ _).le

/-- **`I` embeds in the colimit order through coherent coordinates**: if each `G s` carries
coordinates `cs s i` (`i ∈ s`), strictly increasing in `i` and moved by the transition maps
to the coordinates of the same point, then `i ↦ ι_{{i}} (cs {i} i)` is an order embedding
`I ↪o J_I`. -/
theorem exists_coord_embedding
    (cs : ∀ (s : Idx I) (i : I), i ∈ s.val → G s)
    (hcs : ∀ {s t : Idx I} (hst : s.val ⊆ t.val) (i : I) (hi : i ∈ s.val),
      φ hst (cs s i hi) = cs t i (hst hi))
    (hmono : ∀ (s : Idx I) (i i' : I) (hi : i ∈ s.val) (hi' : i' ∈ s.val),
      i < i' → cs s i hi < cs s i' hi') :
    ∃ g : I ↪o Col φ hcomp, ∀ (s : Idx I) (i : I) (hi : i ∈ s.val),
      g i = iota φ hcomp hid s (cs s i hi) := by
  classical
  let sg : I → Idx I := fun i => ⟨{i}, Finset.singleton_nonempty i⟩
  let g0 : I → Col φ hcomp := fun i => iota φ hcomp hid (sg i)
    (cs (sg i) i (Finset.mem_singleton_self i))
  have hg0 : ∀ (s : Idx I) (i : I) (hi : i ∈ s.val), g0 i = iota φ hcomp hid s (cs s i hi) := by
    intro s i hi
    have hsub : (sg i).val ⊆ s.val := Finset.singleton_subset_iff.2 hi
    exact (iota_comp φ hcomp hid hsub _).symm.trans (by rw [hcs])
  have hlt : StrictMono g0 := by
    intro i i' hii'
    let u : Idx I := up (sg i) (sg i')
    have hi : i ∈ u.val := by simp [u, up, sg]
    have hi' : i' ∈ u.val := by simp [u, up, sg]
    rw [hg0 u i hi, hg0 u i' hi']
    exact (iota φ hcomp hid u).strictMono (hmono u i i' hi hi' hii')
  exact ⟨OrderEmbedding.ofStrictMono g0 hlt, fun s i hi => hg0 s i hi⟩


end OCol83

namespace OCol83

section Natural

variable {H : ℕ → Type u} [∀ k, LinearOrder (H k)]
  (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
  (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
  (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
    (p : H k), h (e.trans f) p = h f (h e p))

/-- The transition maps of the chart orders over the supports of `I`. -/
noncomputable def phiH (I : Type u) [LinearOrder I] :
    ∀ {s t : Idx I}, s.val ⊆ t.val → H s.val.card.pred ↪o H t.val.card.pred :=
  fun {s t} hst => h (placeSucc hst s.property t.property)

include hcomp in
theorem phiH_comp (I : Type u) [LinearOrder I] {s t u : Idx I} (h1 : s.val ⊆ t.val)
    (h2 : t.val ⊆ u.val)
    (x : H s.val.card.pred) : phiH h I (h1.trans h2) x = phiH h I h2 (phiH h I h1 x) := by
  change h (placeSucc (h1.trans h2) s.property u.property) x = _
  rw [placeSucc_trans h1 h2 s.property t.property u.property]
  exact hcomp _ _ x

include hid in
theorem phiH_id (I : Type u) [LinearOrder I] (s : Idx I) (x : H s.val.card.pred) :
    phiH h I (Finset.Subset.refl s.val) x = x := by
  change h (placeSucc (Finset.Subset.refl s.val) s.property s.property) x = x
  rw [placeSucc_refl s.val s.property]
  exact hid _ x

/-- **Naturality of the chart colimit in `I`**: an order embedding `f : I ↪o I'` induces an
order embedding `J_f : J_I ↪o J_I'` sending `ι_s x` to `ι_{f(s)} (h (indexCast f s) x)`. -/
noncomputable def colMap {I I' : Type u} [LinearOrder I] [LinearOrder I'] (f : I ↪o I') :
    Col (phiH h I) (phiH_comp h hcomp I) ↪o Col (phiH h I') (phiH_comp h hcomp I') :=
  lift (phiH h I) (phiH_comp h hcomp I)
    (fun s => (h (indexCast f s)).trans
      (iota (phiH h I') (phiH_comp h hcomp I') (phiH_id h hid I') (imageIndex f s)))
    (fun {s t} hst x => by
      change iota (phiH h I') (phiH_comp h hcomp I') (phiH_id h hid I') (imageIndex f t)
          (h (indexCast f t) (h (placeSucc hst s.property t.property) x)) =
        iota (phiH h I') (phiH_comp h hcomp I') (phiH_id h hid I') (imageIndex f s)
          (h (indexCast f s) x)
      have e1 := (hcomp (placeSucc hst s.property t.property) (indexCast f t) x).symm.trans
        ((congrArg (fun e => h e x) (placeSucc_map f hst s.property t.property)).trans
          (hcomp _ _ x))
      refine (congrArg _ e1).trans ?_
      exact iota_comp (phiH h I') (phiH_comp h hcomp I') (phiH_id h hid I')
        (s := imageIndex f s) (t := imageIndex f t)
        (Finset.map_subset_map.mpr hst) _)

theorem colMap_iota {I I' : Type u} [LinearOrder I] [LinearOrder I'] (f : I ↪o I') (s : Idx I)
    (x : H s.val.card.pred) :
    colMap h hid hcomp f (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s x) =
      iota (phiH h I') (phiH_comp h hcomp I') (phiH_id h hid I') (imageIndex f s)
        (h (indexCast f s) x) := rfl

end Natural

end OCol83


variable {K : AbstractElementaryClass.{u}}


/-- The `i`-th mark constant as an element of the `Y`-piece at `k` (the hull class of the
constant term of the mark language). -/
noncomputable def pairMS2MarkY (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
    (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
    (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
    (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ =>
          pairMAdmittedS2 P.E Pr.n N)) (k : ℕ) (i : Fin Pr.n) : ((Hull83.subLangPieces (psiM P.E
            Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
          (fun i : Fin 2 => i.castSucc) hY).obj k).carrier :=
  Quotient.mk _ (Term.func (Sum.inr (Sum.inr ⟨⟨i⟩,
    rfl⟩) : (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0)


/-- The doubled-shape system of the pair template at `I`: base copy `F_X(I)`, extension copy
`F_Y(I)`, edge the template inclusion `η_I`. -/
noncomputable def pairPresent83 (FX FY : EM83.FinPieces K) (η : EM83.PiecesHom FX FY)
    (I : Type u) [LinearOrder I] [Nonempty I] : SystemObject K oneVertexShape.{u}.doubled where
  obj := Sum.elim (fun _ => (FX.limit I).obj) (fun _ => (FY.limit I).obj)
  inK
    | Sum.inl _ => (FX.limit_spec I).1
    | Sum.inr _ => (FY.limit_spec I).1
  edge {i j} h :=
    match i, j, h with
    | Sum.inl _, Sum.inr _, _ => η.limMap I
    | Sum.inl _, Sum.inl _, h => False.elim h
    | Sum.inr _, Sum.inr _, h => False.elim h
    | Sum.inr _, Sum.inl _, h => False.elim h
  edge_strong {i j} h :=
    match i, j, h with
    | Sum.inl _, Sum.inr _, _ => η.limMap_strong I
    | Sum.inl _, Sum.inl _, h => False.elim h
    | Sum.inr _, Sum.inr _, h => False.elim h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- The doubled-shape arrow of an order embedding: `F_X(f)` and `F_Y(f)`. -/
noncomputable def pairOnOrder83 (FX FY : EM83.FinPieces K) (η : EM83.PiecesHom FX FY)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J) :
    SystemArrow K oneVertexShape.{u}.doubled (pairPresent83 FX FY η I)
      (pairPresent83 FX FY η J) where
  onVertex
    | Sum.inl _ => EM83.gEmMap (F := FX) f
    | Sum.inr _ => EM83.gEmMap (F := FY) f
  onVertex_strong
    | Sum.inl _ => EM83.gEmMap_strong f
    | Sum.inr _ => EM83.gEmMap_strong f
  comm {i j} h :=
    match i, j, h with
    | Sum.inl _, Sum.inr _, _ => (η.limMap_natural f).symm
    | Sum.inl _, Sum.inl _, h => False.elim h
    | Sum.inr _, Sum.inr _, h => False.elim h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- **The pair template `F^b` as a `TermTemplate` on the doubled shape** (Lemma 8.3): values
`F_X(I) → F_Y(I)`, order maps `F_X(f)`, `F_Y(f)`; functorial by `gEmMap_id` / `gEmMap_comp`. -/
noncomputable def pairTemplate83 (FX FY : EM83.FinPieces K) (η : EM83.PiecesHom FX FY) :
    TermTemplate K oneVertexShape.{u}.doubled where
  present I _ _ := pairPresent83 FX FY η I
  onOrder f := pairOnOrder83 FX FY η f
  onOrder_id
    | Sum.inl _, x => by
        change EM83.gEmMap (F := FX) _ x = x
        rw [EM83.gEmMap_id]; rfl
    | Sum.inr _, x => by
        change EM83.gEmMap (F := FY) _ x = x
        rw [EM83.gEmMap_id]; rfl
  onOrder_comp f g
    | Sum.inl _, x => by
        change EM83.gEmMap (F := FX) _ x = EM83.gEmMap (F := FX) g (EM83.gEmMap (F := FX) f x)
        rw [EM83.gEmMap_comp]; rfl
    | Sum.inr _, x => by
        change EM83.gEmMap (F := FY) _ x = EM83.gEmMap (F := FY) g (EM83.gEmMap (F := FY) f x)
        rw [EM83.gEmMap_comp]; rfl

end AEC
