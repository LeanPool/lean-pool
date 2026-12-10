/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Setup

/-!
# The vertex deficit of overlapping bad structures

For a set `T` of bad labels write `R = ⋃_{b ∈ T} req b` for the stub pairs they require
and `V(R)` for the vertices they touch. Each single structure is balanced
(`|V(req b)| = |req b|`). We prove

  `|V(R)| + [T is not vertex-disjoint] ≤ |R|`,

which is the combinatorial heart of the method-of-moments proof of Janson's formula:
overlapping configurations span fewer vertices than stub pairs, hence contribute `O(1/N)`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] (f : α → V)

/-- The vertices touched by a set of stub pairs. -/
def vset (R : Finset (Sym2 α)) : Finset V := (matchSupport R).image f

/-- `T` is not vertex-disjoint: two distinct labels of `T` share a vertex. -/
def Overlapping (T : Finset (BadLabel α)) : Prop :=
  ∃ b ∈ T, ∃ b' ∈ T, b ≠ b' ∧ ¬ Disjoint (vset f (req b)) (vset f (req b'))

variable {f}

omit [Fintype V] [Fintype α] [LinearOrder V] [LinearOrder α] in
theorem vset_union (R R' : Finset (Sym2 α)) : vset f (R ∪ R') = vset f R ∪ vset f R' := by
  simp [vset, matchSupport, union_biUnion, image_union]

omit [Fintype V] [Fintype α] [LinearOrder V] [LinearOrder α] in
theorem vset_biUnion (T : Finset (BadLabel α)) :
    vset f (T.biUnion req) = T.biUnion fun b => vset f (req b) := by
  ext w
  simp only [vset, matchSupport, mem_image, mem_biUnion, Sym2.mem_toFinset]
  constructor
  · rintro ⟨x, ⟨e, ⟨b, hb, he⟩, hx⟩, rfl⟩
    exact ⟨b, hb, x, ⟨e, he, hx⟩, rfl⟩
  · rintro ⟨b, hb, x, ⟨e, he, hx⟩, rfl⟩
    exact ⟨x, ⟨e, ⟨b, hb, he⟩, hx⟩, rfl⟩

omit [Fintype V] [Fintype α] [LinearOrder V] [LinearOrder α] in
theorem image_toFinset_subset_vset {R : Finset (Sym2 α)} {e : Sym2 α} (he : e ∈ R) :
    e.toFinset.image f ⊆ vset f R := by
  intro w hw
  simp only [mem_image, Sym2.mem_toFinset] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  exact mem_image.mpr ⟨x, mem_matchSupport.mpr ⟨e, he, hx⟩, rfl⟩

/-! ### Decoding labels -/

omit [DecidableEq α] [Fintype V] [LinearOrder V] in
theorem mem_loopLabels {p : α × α} : p ∈ loopLabels f ↔ p.1 < p.2 ∧ f p.1 = f p.2 := by
  classical
  simp [loopLabels]

omit [DecidableEq α] [Fintype V] in
theorem mem_doubleLabels {t : (α × α) × (α × α) × Bool} :
    t ∈ doubleLabels f ↔ t.1 ∈ loopLabels f ∧ t.2.1 ∈ loopLabels f ∧ f t.1.1 < f t.2.1.1 := by
  classical
  simp [doubleLabels, and_assoc]

omit [Fintype V] in
theorem mem_badLabels {b : BadLabel α} :
    b ∈ badLabels f ↔ (∃ p ∈ loopLabels f, b = Sum.inl p) ∨
      (∃ t ∈ doubleLabels f, b = Sum.inr t) := by
  simp only [badLabels, mem_union, mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩

/-- Data of a double label: four distinct stubs, two at each of two distinct vertices. -/
structure DoubleData (p q : α × α) : Prop where
  hp : p.1 < p.2
  hq : q.1 < q.2
  fp : f p.1 = f p.2
  fq : f q.1 = f q.2
  lt : f p.1 < f q.1

omit [DecidableEq α] [Fintype V] in
theorem doubleData_of_mem {p q : α × α} {c : Bool} (h : (p, q, c) ∈ doubleLabels f) :
    DoubleData (f := f) p q := by
  classical
  rw [mem_doubleLabels, mem_loopLabels, mem_loopLabels] at h
  exact ⟨h.1.1, h.2.1.1, h.1.2, h.2.1.2, h.2.2⟩

namespace DoubleData

variable {p q : α × α} (h : DoubleData (f := f) p q)
include h

omit [DecidableEq V] [DecidableEq α] [Fintype V] [Fintype α] in
theorem ne11 : p.1 ≠ q.1 := by
  classical
  exact fun e => (ne_of_lt h.lt) (by rw [e])
omit [DecidableEq V] [DecidableEq α] [Fintype V] [Fintype α] in
theorem ne12 : p.1 ≠ q.2 := by
  classical
  exact fun e => (ne_of_lt h.lt) (by rw [e, h.fq])
omit [DecidableEq V] [DecidableEq α] [Fintype V] [Fintype α] in
theorem ne21 : p.2 ≠ q.1 := by
  classical
  exact fun e => (ne_of_lt h.lt) (by rw [h.fp, e])
omit [DecidableEq V] [DecidableEq α] [Fintype V] [Fintype α] in
theorem ne22 : p.2 ≠ q.2 := by
  classical
  exact fun e => (ne_of_lt h.lt) (by rw [h.fp, e, h.fq])

end DoubleData

/-! ### Balanced structures -/

omit [Fintype α] [LinearOrder α] in
theorem req_inl (p : α × α) : req (Sum.inl p) = {s(p.1, p.2)} := rfl

omit [Fintype V] in
theorem card_req {b : BadLabel α} (hb : b ∈ badLabels f) :
    (req b).card = if b.isLeft then 1 else 2 := by
  rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
  · simp [req]
  · have h := doubleData_of_mem ht
    cases c <;> simp only [req, Sum.isLeft_inr, Bool.false_eq_true, ite_false] <;>
      rw [card_pair] <;> intro e <;> rw [Sym2.eq_iff] at e
    · rcases e with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact ne_of_lt h.hp e1
      · exact h.ne12 e1
    · rcases e with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact ne_of_lt h.hp e1
      · exact h.ne11 e1

omit [Fintype V] [Fintype α] in
theorem vset_req_inr {p q : α × α} (h : DoubleData (f := f) p q) (c : Bool) :
    vset f (req (Sum.inr (p, q, c))) = {f p.1, f q.1} := by
  ext w
  simp only [vset, mem_image, mem_matchSupport, mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
    cases c <;> simp only [req, mem_insert, mem_singleton] at he <;>
      rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hx <;> rcases hx with rfl | rfl <;>
      simp [h.fp, h.fq]
  · rintro (rfl | rfl)
    · cases c
      · exact ⟨p.1, ⟨s(p.1, q.1), by simp [req], Sym2.mem_mk_left _ _⟩, rfl⟩
      · exact ⟨p.1, ⟨s(p.1, q.2), by simp [req], Sym2.mem_mk_left _ _⟩, rfl⟩
    · cases c
      · exact ⟨q.1, ⟨s(p.1, q.1), by simp [req], Sym2.mem_mk_right _ _⟩, rfl⟩
      · exact ⟨q.1, ⟨s(p.2, q.1), by simp [req], Sym2.mem_mk_right _ _⟩, rfl⟩

omit [Fintype V] in
theorem vset_req {b : BadLabel α} (hb : b ∈ badLabels f) :
    vset f (req b) = match b with
      | Sum.inl p => {f p.1}
      | Sum.inr (p, q, _) => {f p.1, f q.1} := by
  rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
  · rw [mem_loopLabels] at hp
    ext w
    simp only [vset, mem_image, mem_matchSupport, req, mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact hp.2.symm
    · rintro rfl; exact ⟨p.1, Sym2.mem_mk_left _ _, rfl⟩
  · exact vset_req_inr (doubleData_of_mem ht) c

omit [Fintype V] in
theorem card_vset_req {b : BadLabel α} (hb : b ∈ badLabels f) :
    (vset f (req b)).card = (req b).card := by
  rw [card_req hb, vset_req hb]
  rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
  · simp
  · have h := doubleData_of_mem ht
    simp [card_pair (ne_of_lt h.lt)]

omit [Fintype V] in
/-- Every pair required by a double label joins its two vertices. -/
theorem image_toFinset_of_mem_req_inr {p q : α × α} {c : Bool}
    (ht : (p, q, c) ∈ doubleLabels f) {e : Sym2 α} (he : e ∈ req (Sum.inr (p, q, c))) :
    e.toFinset.image f = {f p.1, f q.1} := by
  have h := doubleData_of_mem ht
  cases c <;> simp only [req, mem_insert, mem_singleton] at he <;>
    rcases he with rfl | rfl <;> ext w <;> simp [h.fp, h.fq] <;> tauto

omit [Fintype V] in
/-- A loop pair (both stubs at one vertex) required by a bad label comes from a loop label. -/
theorem eq_inl_of_loop_pair {b : BadLabel α} (hb : b ∈ badLabels f) {x y : α}
    (he : s(x, y) ∈ req b) (hxy : f x = f y) :
    ∃ p ∈ loopLabels f, b = Sum.inl p ∧ s(x, y) = s(p.1, p.2) := by
  rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
  · exact ⟨p, hp, rfl, by simpa [req] using he⟩
  · exfalso
    have h := doubleData_of_mem ht
    have := image_toFinset_of_mem_req_inr ht he
    have hx : f x ∈ ({f p.1, f q.1} : Finset V) := this ▸ mem_image.mpr ⟨x, by simp, rfl⟩
    rw [Sym2.toFinset_mk_eq, image_insert, image_singleton, hxy, insert_eq_of_mem
      (mem_singleton_self _)] at this
    have hc := congrArg Finset.card this
    rw [card_singleton, card_pair (ne_of_lt h.lt)] at hc
    exact absurd hc (by norm_num)

omit [DecidableEq α] [Fintype V] in
omit [LinearOrder V] in
theorem loopLabel_ext {p p' : α × α} (hp : p ∈ loopLabels f) (hp' : p' ∈ loopLabels f)
    (h : s(p.1, p.2) = s(p'.1, p'.2)) : p = p' := by
  classical
  rw [mem_loopLabels] at hp hp'
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ h2 ▸ hp.1) (not_lt.mpr hp'.1.le)

theorem pair_eq_of_lt {β : Type*} [LinearOrder β] [DecidableEq β] {a b a' b' : β} (h : a < b) (h' :
    a' < b')
    (e : ({a, b} : Finset β) = {a', b'}) : a = a' ∧ b = b' := by
  have ha : a ∈ ({a', b'} : Finset β) := e ▸ mem_insert_self _ _
  have hb : b ∈ ({a', b'} : Finset β) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  have ha' : a' ∈ ({a, b} : Finset β) := e.symm ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at ha hb ha'
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with h1 | h1
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (exfalso; subst_vars; exact lt_irrefl _ (by assumption))
    | (exfalso; exact lt_asymm h (by assumption))

omit [Fintype α] [LinearOrder α] in
theorem matchSupport_req_inr (p q : α × α) (c : Bool) :
    matchSupport (req (Sum.inr (p, q, c))) = {p.1, p.2, q.1, q.2} := by
  ext x
  rw [mem_matchSupport]
  cases c <;> simp [req, Sym2.mem_iff] <;> tauto

omit [Fintype V] [Fintype α] in
theorem stubs_at_req_inr {p q : α × α} (h : DoubleData (f := f) p q) (c : Bool) :
    (matchSupport (req (Sum.inr (p, q, c)))).filter (fun x => f x = f p.1) = {p.1, p.2} := by
  rw [matchSupport_req_inr]
  ext x
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hx | hx | hx | hx, hf⟩
    · exact Or.inl hx
    · exact Or.inr hx
    · subst hx; exact absurd hf (ne_of_lt h.lt).symm
    · subst hx; rw [← h.fq] at hf; exact absurd hf (ne_of_lt h.lt).symm
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), h.fp.symm⟩

omit [Fintype V] [Fintype α] in
theorem stubs_at_req_inr' {p q : α × α} (h : DoubleData (f := f) p q) (c : Bool) :
    (matchSupport (req (Sum.inr (p, q, c)))).filter (fun x => f x = f q.1) = {q.1, q.2} := by
  rw [matchSupport_req_inr]
  ext x
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hx | hx | hx | hx, hf⟩
    · subst hx; exact absurd hf (ne_of_lt h.lt)
    · subst hx; rw [← h.fp] at hf; exact absurd hf (ne_of_lt h.lt)
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h.fq.symm⟩

omit [Fintype V] in
/-- Distinct bad labels require distinct sets of stub pairs. -/
theorem req_injOn {b b' : BadLabel α} (hb : b ∈ badLabels f) (hb' : b' ∈ badLabels f)
    (h : req b = req b') : b = b' := by
  have hc := congrArg Finset.card h
  rw [card_req hb, card_req hb'] at hc
  rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩ <;>
    rcases mem_badLabels.mp hb' with ⟨p', hp', rfl⟩ | ⟨⟨p', q', c'⟩, ht', rfl⟩
  · simp only [req, singleton_inj] at h
    rw [loopLabel_ext hp hp' h]
  · simp at hc
  · simp at hc
  · have d := doubleData_of_mem ht
    have d' := doubleData_of_mem ht'
    have hv := congrArg (vset f) h
    rw [vset_req_inr d, vset_req_inr d'] at hv
    obtain ⟨hu, hw⟩ := pair_eq_of_lt d.lt d'.lt hv
    have hs := congrArg matchSupport h
    have hP : ({p.1, p.2} : Finset α) = {p'.1, p'.2} := by
      rw [← stubs_at_req_inr d c, ← stubs_at_req_inr d' c', hs, hu]
    have hQ : ({q.1, q.2} : Finset α) = {q'.1, q'.2} := by
      rw [← stubs_at_req_inr' d c, ← stubs_at_req_inr' d' c', hs, hw]
    obtain ⟨h1, h2⟩ := pair_eq_of_lt d.hp d'.hp hP
    obtain ⟨h3, h4⟩ := pair_eq_of_lt d.hq d'.hq hQ
    have hpp : p = p' := Prod.ext h1 h2
    have hqq : q = q' := Prod.ext h3 h4
    subst hpp hqq
    rcases c with _ | _ <;> rcases c' with _ | _
    · rfl
    · exfalso
      have key : s(p.1, q.1) ∈ req (Sum.inr (p, q, true)) := h ▸ (by simp [req])
      simp only [req, mem_insert, mem_singleton, Sym2.eq_iff] at key
      rcases key with (⟨-, e⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩)
      · exact ne_of_lt d.hq e
      · exact d.ne12 e
      · exact ne_of_lt d.hp e
      · exact d.ne11 e
    · exfalso
      have key : s(p.1, q.2) ∈ req (Sum.inr (p, q, false)) := h ▸ (by simp [req])
      simp only [req, mem_insert, mem_singleton, Sym2.eq_iff] at key
      rcases key with (⟨-, e⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩)
      · exact ne_of_lt d.hq e.symm
      · exact d.ne11 e
      · exact ne_of_lt d.hp e
      · exact d.ne12 e
    · rfl

omit [Fintype V] [Fintype α] in
omit [LinearOrder V] [LinearOrder α] in
theorem overlapping_insert {s : BadLabel α} {T : Finset (BadLabel α)} (hs : s ∉ T) :
    Overlapping f (insert s T) ↔
      Overlapping f T ∨ ¬ Disjoint (vset f (req s)) (vset f (T.biUnion req)) := by
  rw [vset_biUnion]
  constructor
  · rintro ⟨b, hb, b', hb', hne, hd⟩
    rw [mem_insert] at hb hb'
    rcases hb with rfl | hb <;> rcases hb' with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inr fun hdis => hd (hdis.mono_right (subset_biUnion_of_mem (fun b =>
      vset f (req b)) hb'))
    · exact Or.inr fun hdis => hd (hdis.mono_right (subset_biUnion_of_mem (fun b =>
      vset f (req b)) hb)).symm
    · exact Or.inl ⟨b, hb, b', hb', hne, hd⟩
  · rintro (⟨b, hb, b', hb', hne, hd⟩ | hd)
    · exact ⟨b, mem_insert_of_mem hb, b', mem_insert_of_mem hb', hne, hd⟩
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨w, hw1, hw2⟩ := hd
      rw [mem_biUnion] at hw2
      obtain ⟨b', hb', hw⟩ := hw2
      refine ⟨s, mem_insert_self _ _, b', mem_insert_of_mem hb', fun h => hs (h ▸ hb'), ?_⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨w, hw1, hw⟩

omit [Fintype α] [LinearOrder α] in
theorem toFinset_nonempty (e : Sym2 α) : e.toFinset.Nonempty := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, by simp⟩

omit [Fintype V] in
theorem card_req_le_two {b : BadLabel α} (hb : b ∈ badLabels f) : (req b).card ≤ 2 := by
  rw [card_req hb]; split_ifs <;> omega

open Classical in
omit [Fintype V] in
/-- **Vertex deficit.** `|V(⋃ T)| + [T overlapping] ≤ |⋃ T|` for sets of bad labels. -/
theorem deficit (T : Finset (BadLabel α)) (hT : T ⊆ badLabels f) :
    (vset f (T.biUnion req)).card + (if Overlapping f T then 1 else 0) ≤
      (T.biUnion req).card := by
  induction T using Finset.induction_on with
  | empty => simp [Overlapping, vset, matchSupport]
  | insert s T hs ih =>
    have hsB : s ∈ badLabels f := hT (mem_insert_self _ _)
    have hTB : T ⊆ badLabels f := (subset_insert _ _).trans hT
    have ih := ih hTB
    rw [biUnion_insert, vset_union]
    have e1 := card_sdiff_add_card (vset f (req s)) (vset f (T.biUnion req))
    have e2 := card_sdiff_add_card (req s) (T.biUnion req)
    suffices key : (vset f (req s) \ vset f (T.biUnion req)).card +
        (if Overlapping f (insert s T) then 1 else 0) ≤
        (req s \ T.biUnion req).card + (if Overlapping f T then 1 else 0) by
      have h1 : (vset f (req s) ∪ vset f (T.biUnion req)).card =
          (vset f (req s) \ vset f (T.biUnion req)).card + (vset f (T.biUnion req)).card := by
        rw [← e1]
      have h2 : (req s ∪ T.biUnion req).card =
          (req s \ T.biUnion req).card + (T.biUnion req).card := by
        rw [← e2]
      rw [h1, h2]
      omega
    by_cases hd : Disjoint (vset f (req s)) (vset f (T.biUnion req))
    · have hov : Overlapping f (insert s T) ↔ Overlapping f T := by
        rw [overlapping_insert hs]; simp [hd]
      have hAR : Disjoint (req s) (T.biUnion req) := by
        rw [disjoint_left]
        intro e he1 he2
        obtain ⟨x, hx⟩ := toFinset_nonempty e
        exact disjoint_left.mp hd (image_toFinset_subset_vset he1 (mem_image_of_mem f hx))
          (image_toFinset_subset_vset he2 (mem_image_of_mem f hx))
      rw [sdiff_eq_self_of_disjoint hAR, sdiff_eq_self_of_disjoint hd, card_vset_req hsB]
      simp only [hov, le_refl]
    · have hov : Overlapping f (insert s T) := (overlapping_insert hs).mpr (Or.inr hd)
      rw [ite_eq_left hov]
      by_cases hAR : Disjoint (req s) (T.biUnion req)
      · rw [sdiff_eq_self_of_disjoint hAR, ← card_vset_req hsB]
        have h3 := card_sdiff_add_card_inter (vset f (req s)) (vset f (T.biUnion req))
        have hne := (not_disjoint_iff_nonempty_inter.mp hd).card_pos
        split_ifs <;> omega
      · obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hAR
        rcases mem_badLabels.mp hsB with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
        · exfalso
          rw [req_inl, mem_singleton] at he1
          subst he1
          obtain ⟨b1, hb1, he⟩ := mem_biUnion.mp he2
          obtain ⟨p', hp', rfl, hpp⟩ :=
            eq_inl_of_loop_pair (hTB hb1) he (mem_loopLabels.mp hp).2
          rw [loopLabel_ext hp hp' hpp] at hs
          exact hs hb1
        · have d := doubleData_of_mem ht
          have hV : vset f (req (Sum.inr (p, q, c))) ⊆ vset f (T.biUnion req) := by
            rw [vset_req_inr d, ← image_toFinset_of_mem_req_inr ht he1]
            exact image_toFinset_subset_vset he2
          rw [sdiff_eq_empty_iff_subset.mpr hV, card_empty]
          by_cases hsub : req (Sum.inr (p, q, c)) ⊆ T.biUnion req
          · have hovT : Overlapping f T := by
              obtain ⟨x, y, hxy, hreq⟩ := card_eq_two.mp
                (by rw [card_req hsB]; rfl : (req (Sum.inr (p, q, c))).card = 2)
              have hx : x ∈ req (Sum.inr (p, q, c)) := hreq ▸ mem_insert_self _ _
              have hy : y ∈ req (Sum.inr (p, q, c)) :=
                hreq ▸ mem_insert_of_mem (mem_singleton_self _)
              obtain ⟨b1, hb1, hx1⟩ := mem_biUnion.mp (hsub hx)
              obtain ⟨b2, hb2, hy2⟩ := mem_biUnion.mp (hsub hy)
              by_cases h12 : b1 = b2
              · exfalso
                subst h12
                have hsub' : req (Sum.inr (p, q, c)) ⊆ req b1 := by
                  rw [hreq]; intro z hz
                  rw [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hx1
                  · exact hy2
                have heq := eq_of_subset_of_card_le hsub'
                  (by rw [card_req hsB]; exact card_req_le_two (hTB hb1))
                rw [req_injOn hsB (hTB hb1) heq] at hs
                exact hs hb1
              · refine ⟨b1, hb1, b2, hb2, h12, ?_⟩
                rw [Finset.not_disjoint_iff]
                refine ⟨f p.1, ?_, ?_⟩
                · apply image_toFinset_subset_vset hx1
                  rw [image_toFinset_of_mem_req_inr ht hx]; simp
                · apply image_toFinset_subset_vset hy2
                  rw [image_toFinset_of_mem_req_inr ht hy]; simp
            rw [ite_eq_left hovT]
            omega
          · have := (sdiff_nonempty.mpr hsub).card_pos
            split_ifs <;> omega

end SharpSingularity
