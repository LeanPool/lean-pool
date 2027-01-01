/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Chain

/-! # One plain triangle is taken out

Lemma 4.7. If a plain triangle `t` is taken out, the rest has a good set of `k` vertices
after some flips that do not change `t` (`Min.drop_wt`). It cannot be good for `S`, so `t` is not
supported (`Min.drop_lean`). Hence certain neighbors of `t` are junctions and not the root
(`Min.T1`, `Min.T2`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y : D}
  {K : Finset D} {G : Finset V}

/-- A plain triangle, given by its wall `c : a → b`: this wall carries no demand, and `nx c : b → z`
and `pv c : z → a` are links. The vertex `z` is its apex. -/
def WT (S : Reg D V) (c : D) : Prop := S.Post c ∧ S.Link (S.nx c) ∧ S.Link (S.pv c)
/-- a junction: a triangle with three links -/
def Jn (S : Reg D V) (x : D) : Prop := ∀ y ∈ S.tri x, S.Link y

theorem not_jn : ¬ S.Jn x ↔ ∃ y ∈ S.tri x, ¬ S.Link y := by
  unfold Jn
  push Not
  rfl

omit [DecidableEq D] in
/-- whether a link is reflex at an end depends only on its two triangles -/
theorem Mk.same {K : Finset D} (hs : Same K S T) (hA : T.A = S.A) (_hx : S.Link x) (h1 : x ∈ K)
    (h2 : S.lk x ∈ K) (h3 : S.nx (S.lk x) ∈ K) : T.Mk x ↔ S.Mk x := by
  classical
  have e4 : T.Link x ↔ S.Link x := by unfold Link; rw [hA, hs.lk x h1]
  unfold Mk
  rw [e4, hs.lk x h1, hs.nx _ h2, hs.ang _ h3, hs.ang x h1]

/-- the sides of a plain triangle carry no demands -/
theorem WT.dm (hc : S.WT c) (h : S.Glued) (hx : x ∈ S.tri c) : S.dm x = 0 := by
  obtain ⟨⟨⟨hcA, _⟩, hc0⟩, hc1, hc2⟩ := hc
  rcases mem_tri.1 hx with e | e | e
  · rw [e, hc0]
  · by_contra hne
    exact h.dmW x (h.tri_sub hcA hx) (Nat.pos_of_ne_zero hne) (e ▸ hc1)
  · by_contra hne
    exact h.dmW x (h.tri_sub hcA hx) (Nat.pos_of_ne_zero hne) (e ▸ hc2)

/-- a plain triangle that is supported has everything that a good set needs there -/
theorem Min.wt_fed (M : Min r S d k) (hc : S.WT c) (hK : S.TSet K) (hr : Reach r d S T)
    (hs : Same K S T) (hsub : S.tri c ⊆ K) (hL : T.Leans G c) (hx : x ∈ S.tri c) :
    T.Fed G x := by
  classical
  have h := M.glued
  have hc' := hc
  obtain ⟨⟨⟨hcA, hcW⟩, hc0⟩, hc1, hc2⟩ := hc
  obtain ⟨f1, f2, f3, f4⟩ := hr.frame
  have hxA := h.tri_sub hcA hx
  have e1 : T.tri x = S.tri c := (hs.tri hK.2 (hsub hx)).trans (h.tri_eq hcA hx)
  have e2 : T.tri c = S.tri c := hs.tri hK.2 (hsub mem_tri_self)
  have eL : ∀ w, T.Link w ↔ S.Link w := fun w => by unfold Link; rw [f1, f2]
  refine ⟨Or.inr ?_, fun hl => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · unfold Leans at hL ⊢
    rwa [e1, ← e2]
  · exfalso
    have a1 := hl.2
    rw [e1] at a1
    have a2 : ({S.nx c, S.pv c} : Finset D) ⊆ (S.tri c).filter fun y => T.Link y := by
      refine insert_subset (mem_filter.2 ⟨nx_mem_tri, (eL _).2 hc1⟩)
        (singleton_subset_iff.2 (mem_filter.2 ⟨pv_mem_tri, (eL _).2 hc2⟩))
    have a3 := card_le_card a2
    rw [card_pair (h.nx_ne_pv hcA)] at a3
    omega
  · rw [f3, hc'.dm h hx] at h0
    exact (Nat.lt_irrefl 0 h0).elim
  · rw [f4, M.no_am x hxA] at h0
    exact (Nat.lt_irrefl 0 h0).elim

/-- A reflex triangle (both links reflex at the apex) is supported as soon as the triangles behind
both links are hit, if the flips have not changed any of the three. -/
theorem Min.wt_leans (M : Min r S d k) (hc : S.WT c) (hr : Reach r d S T)
    (h2 : Same (S.tri c) S T) (a1 : Same (S.tri (S.lk (S.nx c))) S T)
    (b1 : Same (S.tri (S.lk (S.pv c))) S T) (m1 : S.Mk (S.pv c)) (m2 : S.Mk (S.lk (S.nx c)))
    (a2 : T.Hit G (S.lk (S.nx c))) (b2 : T.Hit G (S.lk (S.pv c))) : T.Leans G c := by
  have h := M.glued
  have hcA := hc.1.1.1
  have hK := h.tset_tri hcA
  have h9 : Same (S.tri c ∪ (S.tri (S.lk (S.nx c)) ∪ S.tri (S.lk (S.pv c)))) S T :=
    h2.union (a1.union b1)
  have ec := h2.three hK mem_tri_self
  have epv : T.pv (S.pv c) = S.nx c := by
    rw [(h2.three hK pv_mem_tri).2.1, h.pv_pv hcA]
  have e1 : T.rot (S.pv c) = S.lk (S.nx c) := by
    change T.lk (T.pv (S.pv c)) = _
    rw [epv, hr.frame.2.1]
  refine Or.inr ⟨S.pv c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ec.2.2]
    exact pv_mem_tri
  · refine (Mk.same h9 hr.frame.1 hc.2.2 (mem_union_left _ pv_mem_tri)
      (mem_union_right _ (mem_union_right _ mem_tri_self))
      (mem_union_right _ (mem_union_right _ nx_mem_tri))).2 m1
  · rw [e1]
    have e2 : S.lk (S.lk (S.nx c)) = S.nx c := h.lk2 _ hc.2.1.1
    refine (Mk.same h9 hr.frame.1 (hc.2.1.symm h)
      (mem_union_right _ (mem_union_left _ mem_tri_self)) ?_ ?_).2 m2
    · rw [e2]
      exact mem_union_left _ nx_mem_tri
    · rw [e2]
      exact mem_union_left _ pv_mem_tri
  · rwa [hr.frame.2.1]
  · rwa [e1]

/-- a plain triangle alone has weight 3, and it has two links to the rest -/
theorem Min.wt_val (M : Min r S d k) (hc : S.WT c) :
    (S.res (S.tri c)).val6 = 12 ∧ S.exits (S.tri c) = {S.nx c, S.pv c} := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hc' := hc
  obtain ⟨⟨⟨hcA, hcW⟩, hc0⟩, hc1, hc2⟩ := hc
  have hK := h.tset_tri hcA
  have o1 : S.lk (S.nx c) ∉ S.tri c := hP.lk_not_mem_tri' hcA nx_mem_tri hc1
  have o2 : S.lk (S.pv c) ∉ S.tri c := hP.lk_not_mem_tri' hcA pv_mem_tri hc2
  have e1 : S.exits (S.tri c) = {S.nx c, S.pv c} := by
    ext x
    rw [mem_exits, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a1, a2, _⟩
      rcases mem_tri.1 a1 with e | e | e
      · exact (hcW (e ▸ a2)).elim
      · exact Or.inl e
      · exact Or.inr e
    · rintro (e | e)
      · exact e ▸ ⟨nx_mem_tri, hc1, o1⟩
      · exact e ▸ ⟨pv_mem_tri, hc2, o2⟩
  refine ⟨?_, e1⟩
  have e2 : (S.exits (S.tri c)).card = 2 := by rw [e1, card_pair (h.nx_ne_pv hcA)]
  have a1 := val6_res hK.1
  have a2 : S.W ∩ S.tri c = {c} := by
    ext x
    rw [mem_inter, mem_W, mem_singleton]
    constructor
    · rintro ⟨b1, b2⟩
      rcases mem_tri.1 b2 with e | e | e
      · exact e
      · exact (b1.2 (e ▸ hc1)).elim
      · exact (b1.2 (e ▸ hc2)).elim
    · rintro rfl
      exact ⟨⟨hcA, hcW⟩, mem_tri_self⟩
  have a3 : ∑ x ∈ S.tri c, S.dm x = 0 := sum_eq_zero fun x hx => hc'.dm h hx
  have a4 : ∑ x ∈ S.tri c, S.am x = 0 := sum_eq_zero fun x hx => M.no_am x (hK.1 hx)
  rw [a1, a2, a3, a4, e2, h.tri_card hcA, card_singleton]

/-- **A neighbor outside of what is taken out that is no junction, or is the root**, is not changed
by the flips, and it is hit: it is the root or a leaf of the rest. -/
theorem Min.hit_out (M : Min r S d k) (hK : S.TSet K) (hr : Reach r d S T)
    (leaf : ∀ x ∈ S.A \ K, (S.res (S.A \ K)).Leaf x → Same (S.tri x) S T)
    (fed : ∀ x ∈ S.A \ K, (T.res (S.A \ K)).Fed G x) (hd : d ∈ S.A \ K → T.Hit G d)
    (hl : S.Link x) (hx : x ∈ K) (ho : S.lk x ∉ K)
    (hn : ¬ (S.Jn (S.lk x) ∧ d ∉ S.tri (S.lk x))) :
    Same (S.tri (S.lk x)) S T ∧ T.Hit G (S.lk x) := by
  classical
  have h := M.glued
  have hY : S.TSet (S.A \ K) := Reg.TSet.compl h hK
  have h1 : S.lk x ∈ S.A \ K := mem_sdiff.2 ⟨hl.2.1, ho⟩
  by_cases hd' : d ∈ S.tri (S.lk x)
  · have h2 := (hr.frozen M.ok hl.2.1 (Or.inl hd')).1
    refine ⟨h2, ?_⟩
    obtain ⟨y, hy, hyG⟩ := hd (hY.tri_sub h1 hd')
    have h3 := h2.three (h.tset_tri hl.2.1) hd'
    rw [h3.2.2, h.tri_eq hl.2.1 hd'] at hy
    exact ⟨y, (h2.three (h.tset_tri hl.2.1) Reg.mem_tri_self).2.2 ▸ hy, hyG⟩
  · have h2 : ¬ S.Jn (S.lk x) := fun h2 => hn ⟨h2, hd'⟩
    obtain ⟨y, hy, hyl⟩ := Reg.not_jn.1 h2
    have hsub : S.tri (S.lk x) ⊆ S.A \ K := hY.tri_sub h1
    -- at most one side of it is a link of the rest
    have h3 : (S.res (S.A \ K)).Leaf (S.lk x) := by
      refine ⟨h1, ?_⟩
      have h4 : ((S.tri (S.lk x)).filter fun y => (S.res (S.A \ K)).Link y) ⊆
          ((S.tri (S.lk x)).erase y).erase (S.lk x) := by
        intro w hw
        obtain ⟨h5, h6⟩ := mem_filter.1 hw
        obtain ⟨_, h7, h8⟩ := (Reg.link_res hY.1).1 h6
        refine mem_erase.2 ⟨fun e => ?_, mem_erase.2 ⟨fun e => hyl (e ▸ h7), h5⟩⟩
        rw [e, h.lk2 x hl.1] at h8
        exact (mem_sdiff.1 h8).2 hx
      refine (card_le_card h4).trans ?_
      have h5 : S.lk x ∈ (S.tri (S.lk x)).erase y :=
        mem_erase.2 ⟨fun e => hyl (e ▸ hl.symm h), Reg.mem_tri_self⟩
      rw [card_erase_of_mem h5, card_erase_of_mem hy, h.tri_card hl.2.1]
    have h4 := leaf _ h1 h3
    refine ⟨h4, ?_⟩
    have h5 : (T.res (S.A \ K)).Leaf (S.lk x) := by
      obtain ⟨h6, h7⟩ := h3
      refine ⟨h6, ?_⟩
      have e1 : (T.res (S.A \ K)).tri (S.lk x) = S.tri (S.lk x) :=
        (h4.three (h.tset_tri hl.2.1) Reg.mem_tri_self).2.2
      have e2 : ∀ w, (T.res (S.A \ K)).Link w ↔ (S.res (S.A \ K)).Link w := by
        intro w
        unfold Reg.Link
        rw [Reg.res_A, Reg.res_A, Reg.res_lk, Reg.res_lk, hr.frame.2.1]
      rw [e1, filter_congr fun w _ => e2 w]
      exact h7
    exact (fed _ h1).2.1 h5

/-- Without a plain triangle that is not the root, `S` has a good set of at most `k` vertices, after
flips that change neither this triangle nor the leaves of the rest. -/
theorem Min.drop_wt (M : Min r S d k) (hc : S.WT c) (hd : d ∉ S.tri c) :
    ∃ T, Reach r d S T ∧ Same (S.tri c) S T ∧
      (∀ x ∈ S.A \ S.tri c, (S.res (S.A \ S.tri c)).Leaf x → Same (S.tri x) S T) ∧
      ∃ G : Finset V, G.card ≤ k ∧ T.Hit G d ∧
        ∀ x ∈ S.A \ S.tri c, (T.res (S.A \ S.tri c)).Fed G x := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨v1, e1⟩ := M.wt_val hc
  obtain ⟨⟨⟨hcA, hcW⟩, hc0⟩, hc1, hc2⟩ := hc
  have hK := h.tset_tri hcA
  have hY := Reg.TSet.compl h hK
  obtain ⟨T, h1, h2, h3, G, h4, _, h7, h8⟩ :=
    M.serve_all' hK ⟨c, Reg.mem_tri_self⟩ (Q := ∅) fun q hq => (notMem_empty q hq).elim
  refine ⟨T, h1, h2, h3, G, h4.trans ?_, h8 (mem_sdiff.2 ⟨M.hd, hd⟩), h7⟩
  have e2 : (S.exits (S.tri c)).card = 2 := by rw [e1, card_pair (h.nx_ne_pv hcA)]
  have v2 := h.val6_split hK
  rw [v1, e2, M.val] at v2
  -- there is only one group
  have g1 : ∀ g ∈ S.clss (S.A \ S.tri c ∪ ∅),
      g = S.cls (S.A \ S.tri c ∪ ∅) (S.org (S.lk (S.pv c))) := by
    intro g hg
    obtain ⟨x, hx, hxg⟩ := Reg.mem_clss.1 hg
    rw [union_empty] at hx
    set B := (S.A \ S.tri c).filter fun x => S.cls (S.A \ S.tri c ∪ ∅) (S.org x) = g with hB
    have b1 : S.TSet B := by
      refine ⟨(filter_subset _ _).trans hY.1, fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨hY.2 y h1, ?_⟩
      rw [← h2]
      exact Reg.cls_side (mem_union_left _ h1)
    have b2 : B ≠ S.A := fun e =>
      (mem_sdiff.1 (mem_filter.1 (e.symm ▸ hcA : c ∈ B)).1).2 Reg.mem_tri_self
    have b3 := M.two_exits b1 ⟨x, mem_filter.2 ⟨hx, hxg⟩⟩ b2
    have b4 : S.exits B ⊆ {S.lk (S.nx c), S.lk (S.pv c)} := by
      intro y hy
      obtain ⟨c1, c2, c3⟩ := Reg.mem_exits.1 hy
      obtain ⟨c4, c5⟩ := mem_filter.1 c1
      have c6 : S.lk y ∈ S.tri c := by
        by_contra hc
        refine c3 (mem_filter.2 ⟨mem_sdiff.2 ⟨c2.2.1, hc⟩, ?_⟩)
        rw [h.org_lk c2, ← c5]
        exact Reg.cls_side (mem_union_left _ c4)
      have c7 : S.lk y ∈ S.exits (S.tri c) :=
        Reg.mem_exits.2 ⟨c6, c2.symm h, by rw [h.lk2 y c2.1]; exact (mem_sdiff.1 c4).2⟩
      rw [e1, mem_insert, mem_singleton] at c7
      rw [mem_insert, mem_singleton, ← h.lk2 y c2.1]
      exact c7.imp (congrArg S.lk) (congrArg S.lk)
    have b5 : S.exits B = {S.lk (S.nx c), S.lk (S.pv c)} :=
      eq_of_subset_of_card_le b4 (card_le_two.trans b3)
    have b6 : S.lk (S.pv c) ∈ S.exits B :=
      b5 ▸ mem_insert_of_mem (mem_singleton_self _)
    exact (mem_filter.1 (Reg.mem_exits.1 b6).1).2.symm
  have g2 := Reg.sum_clv h (sdiff_subset : S.A \ S.tri c ⊆ S.A) ∅
  have g3 : S.clss (S.A \ S.tri c ∪ ∅) ⊆
      {S.cls (S.A \ S.tri c ∪ ∅) (S.org (S.lk (S.pv c)))} := fun g hg =>
    mem_singleton.2 (g1 g hg)
  rcases subset_singleton_iff.1 g3 with g4 | g4
  · rw [g4, sum_empty]
    exact Nat.zero_le _
  · rw [g4, sum_singleton] at g2 ⊢
    rw [card_empty] at g2
    omega

/-- in the situation of `Min.drop_wt`, the triangle taken out is not supported -/
theorem Min.drop_lean (M : Min r S d k) (hc : S.WT c) (hr : Reach r d S T)
    (hs : Same (S.tri c) S T) (hG : G.card ≤ k) (hd : T.Hit G d)
    (fed : ∀ x ∈ S.A \ S.tri c, (T.res (S.A \ S.tri c)).Fed G x) : ¬ T.Leans G c := fun hL =>
  have hK := M.glued.tset_tri hc.1.1.1
  M.bad ⟨T, hr, G, hG, M.good_lift hK hr hs
    (fun _ hx => M.wt_fed hc hK hr hs (Subset.refl _) hL hx) fed hd⟩

/-- **Lemma 4.7(a).** The triangle behind a flippable link of a plain triangle is a
junction and not the root. -/
theorem Min.T1 (M : Min r S d k) (hc : S.WT c) (hd : d ∉ S.tri c) (hx : x ∈ S.tri c)
    (hf : S.Flp x) : S.Jn (S.lk x) ∧ d ∉ S.tri (S.lk x) := by
  by_contra hn
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hcA := hc.1.1.1
  have hK := h.tset_tri hcA
  obtain ⟨T, h1, h2, h3, G, h4, h5, h6⟩ := M.drop_wt hc hd
  have hl := hf.1
  have ho := hP.lk_not_mem_tri' hcA hx hl
  obtain ⟨h7, h8⟩ := M.hit_out hK h1 h3 h6 (fun _ => h5) hl hx ho hn
  refine M.drop_lean hc h1 h2 h4 h5 h6 (Or.inl ⟨x, ?_, ?_, ?_⟩)
  · rwa [(h2.three hK Reg.mem_tri_self).2.2]
  · have h9 : Same (S.tri c ∪ S.tri (S.lk x)) S T := h2.union h7
    have m1 := Reg.Mk.same h9 h1.frame.1 hl (mem_union_left _ hx)
      (mem_union_right _ Reg.mem_tri_self) (mem_union_right _ Reg.nx_mem_tri)
    have m2 := Reg.Mk.same h9 h1.frame.1 (hl.symm h) (mem_union_right _ Reg.mem_tri_self)
      (by rw [h.lk2 x hl.1]; exact mem_union_left _ hx)
      (by rw [h.lk2 x hl.1]; exact mem_union_left _ (hK.2 x hx))
    refine ⟨?_, fun h => hf.2.1 (m1.1 h), fun h => hf.2.2 (m2.1 ?_)⟩
    · unfold Reg.Link
      rw [h1.frame.1, h1.frame.2.1]
      exact hl
    · rwa [h1.frame.2.1] at h
  · rwa [h1.frame.2.1]

/-- **Lemma 4.7(b).** If both links of a plain triangle are reflex at its apex, one of
the two triangles behind them is a junction and not the root. -/
theorem Min.T2 (M : Min r S d k) (hc : S.WT c) (hd : d ∉ S.tri c) (m1 : S.Mk (S.pv c))
    (m2 : S.Mk (S.lk (S.nx c))) :
    (S.Jn (S.lk (S.pv c)) ∧ d ∉ S.tri (S.lk (S.pv c))) ∨
      (S.Jn (S.lk (S.nx c)) ∧ d ∉ S.tri (S.lk (S.nx c))) := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n1, n2⟩ := hn
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hcA := hc.1.1.1
  have hK := h.tset_tri hcA
  obtain ⟨T, h1, h2, h3, G, h4, h5, h6⟩ := M.drop_wt hc hd
  have o1 := hP.lk_not_mem_tri' hcA Reg.nx_mem_tri hc.2.1
  have o2 := hP.lk_not_mem_tri' hcA Reg.pv_mem_tri hc.2.2
  obtain ⟨a1, a2⟩ := M.hit_out hK h1 h3 h6 (fun _ => h5) hc.2.1 Reg.nx_mem_tri o1 n2
  obtain ⟨b1, b2⟩ := M.hit_out hK h1 h3 h6 (fun _ => h5) hc.2.2 Reg.pv_mem_tri o2 n1
  exact M.drop_lean hc h1 h2 h4 h5 h6 (M.wt_leans hc h1 h2 a1 b1 m1 m2 a2 b2)

end Reg
end VertexGuards
