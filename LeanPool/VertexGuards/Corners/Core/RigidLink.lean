/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidDefs

/-! # Rigid fragments: critical pairs and flips next to them

* `MinS.front_free` and `MinS.flag_item`: the exception of `X` that belongs to a critical pair in
`X`. It is
  the target, or the loaded wall of the triangle beside `J`, and this wall lies in `X`; see
  Lemma 6.7.
* `flag_keep` and `MinS.keep_wish`: a flip that does not touch the triangles of a critical pair
keeps this
  pair. If the target is the apex of a plain triangle after the flip, there is an exceptional wall
  in `X`.
* `MinS.link_marked`: Lemma 9.4(b). In a reflex pair in `X`, the link between the target and
  the apex is reflex at the target, if the triangle behind it lies in `X`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s x y e q : D} {k : ℕ}
  {X K : Finset D} {p v : V} {κ : Gate D} {j : ℕ}

/-! ## 1. The loaded wall beside the junction -/

/-- the triangle behind a link that leads out of a fragment is plain or a junction, so it is not
loaded -/
theorem Side.exit_dm (M : Min r S d k) (H : S.Side d X x y κ) (hj : κ.jins = 0)
    (he : e ∈ S.exits X) (hq : q ∈ S.tri (S.lk e)) : S.dm q = 0 := by
  have h := M.glued
  rcases H.exit_cases (mem_exits.1 he).1 (mem_exits.1 he).2.1 (mem_exits.1 he).2.2 with e1 | e1
  · rw [e1] at hq
    have l := H.x_mem.2.1
    refine H.gx.dm h ?_
    rwa [h.tri_pv l.2.1]
  · rw [e1] at hq
    have l := H.y_mem.2.1
    have hg := H.gy
    cases κ with
    | wall =>
      have hg : S.WT (S.nx (S.lk y)) := hg
      refine hg.dm h ?_
      rwa [h.tri_nx l.2.1]
    | jout c =>
      obtain ⟨f, _, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := hg
      have hbA := f.wt.nbA
      have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
      have ly : S.lk y = S.pv (S.nb c) := by rw [hy, h.lk2 _ l1.1]
      rw [ly, h.tri_pv hbA] at hq
      by_contra h0
      exact h.dmW q (h.tri_sub hbA hq) (Nat.pos_of_ne_zero h0) (f.jn q hq)
    | jin c => simp at hj

theorem MinS.exit_dm (M : Min r S d k) (h : MinS r S d X p 0) (he : e ∈ S.exits X)
    (hq : q ∈ S.tri (S.lk e)) : S.dm q = 0 := by
  rcases h with ⟨x, y, κ, h, -, hj⟩ | ⟨x, y, κ, h, -, hj⟩
  · exact h.side.exit_dm M hj he hq
  · have hl := (mem_exits.1 he).2.1
    have he' : e ∈ S.mir.exits X := by
      rw [mir_exits]
      exact he
    have hq' : q ∈ S.mir.tri (S.mir.lk e) := by
      rw [mir_lk, mir_tri M.glued hl.2.1]
      exact hq
    have h3 : S.mir.dm q = 0 := h.side.exit_dm M.mir hj he' hq'
    exact h3

/-- a loaded wall beside a junction of `X`, as in the second case of Lemma 6.7: it lies in `X`,
and it is exceptional -/
theorem MinS.front_free (M : Min r S d k) (h : MinS r S d X p 0) (hj : S.Jn (S.nb c))
    (hJ : S.nb c ∈ X) (hw : 0 < S.dm (S.frt c)) : S.frt c ∈ X ∧ S.FreeWish (S.frt c) := by
  have hg := M.glued
  have hX := h.ts M
  have hbA := hX.1 hJ
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have h1 : S.lk (S.pv (S.nb c)) ∈ X := by
    by_contra hn
    have h2 := h.exit_dm M (e := S.pv (S.nb c)) (q := S.frt c)
      (mem_exits.2 ⟨hX.pv_mem hJ, l1, hn⟩) pv_mem_tri
    omega
  refine ⟨hX.pv_mem h1, hw, fun h2 => ?_⟩
  have h3 := h2.2.1
  have e1 : S.nx (S.frt c) = S.lk (S.pv (S.nb c)) := hg.nx_pv l1.2.1
  rw [e1, hg.lk2 _ l1.1, hg.nx_pv hbA] at h3
  exact h3.1.1.2 (hj _ mem_tri_self)

/-- an exceptional vertex is not `p`, because `p` is the apex of a plain triangle -/
theorem MinS.idle_ne (M : Min r S d k) (h : MinS r S d X p j) (ht : S.Idle v) : v ≠ p := by
  intro e
  have h1 := h.p_v0 M
  rw [← e, ht.1] at h1
  omega

/-- **Lemma 6.7** for a critical pair in `X`: its target is an exceptional vertex, or the loaded
wall beside its junction lies in `X` and is exceptional -/
theorem MinS.flag_item (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (f : S.FFlag d c ∨ S.DFlag d c) (hc : c ∈ X) :
    S.Idle (S.target c) ∨ S.FrontBeside c ∧ S.frt c ∈ X ∧ S.FreeWish (S.frt c) := by
  have hJ := (h.inner_nb M hi hc (M.flag_jn f).1).1
  rcases (h.flag_inside M rfl f hc hJ).2 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h.front_free M (M.flag_jn f).2.1 hJ h1.1⟩

/-- the same for a critical pair of the mirror image -/
theorem MinS.flag_item' (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (f : S.mir.FFlag d c ∨ S.mir.DFlag d c) (hc : c ∈ X) :
    S.Idle (S.mir.target c) ∨ ∃ q ∈ X, S.FreeWish q := by
  have hX := h.ts M
  rcases MinS.flag_item M.mir (mir_minS.2 h) ((mir_inn M.glued hX).2 hi) f hc with
    h1 | ⟨_, h1, h2⟩
  · exact Or.inl ((mir_idle M _).1 h1)
  · exact Or.inr ⟨_, h1, (mir_freeWish M (hX.1 h1)).1 h2⟩

/-! ## 2. A flip that does not touch a critical pair -/

/-- **A critical pair whose triangles are not touched by a flip is still a critical pair.** The
set `K`
contains the two triangles of the flip -/
theorem flag_keep (M : Min r S d k) (E : S.Six s) (hK : S.TSet K) (h1 : s ∈ K) (h2 : S.lk s ∈ K)
    (f : S.FFlag d c ∨ S.DFlag d c) (n1 : c ∉ K) (n2 : S.nb c ∉ K)
    (n3 : S.DFlag d c → S.ob c ∉ K) :
    ((S.flip r s).FFlag d c ∨ (S.flip r s).DFlag d c) ∧ (S.flip r s).nb c = S.nb c := by
  obtain ⟨hw, hj, hd, hd'⟩ := M.flag_jn f
  have h := M.glued
  have hcA := hw.1.1.1
  have hbA := hw.nbA
  obtain ⟨c1, c2, c3, _, _⟩ := flip_dart (r := r) h E hK h1 h2 hcA n1
  have m1 : S.pv c ∉ K := fun hc => n1 (by
    have := hK.2 _ hc
    rwa [h.nx_pv hcA] at this)
  have m2 : S.nx c ∉ K := fun hc => n1 (by
    have := hK.pv_mem hc
    rwa [h.pv_nx hcA] at this)
  have hnb : (S.flip r s).nb c = S.nb c := by
    change S.lk ((S.flip r s).pv c) = S.lk (S.pv c)
    rw [c2]
  have hwt : (S.flip r s).WT c := (flip_wt h E hK h1 h2 hcA n1).2 hw
  have hnd : d ∉ (S.flip r s).tri c := by
    rw [c3]
    exact hd
  refine ⟨?_, hnb⟩
  rcases f with f | f
  · refine Or.inl ⟨hwt, hnd, ?_⟩
    rw [c2]
    have k1 := flip_mk (r := r) h E hK h1 h2 hw.2.2 m1 n2
    have k2 := flip_mk (r := r) h E hK h1 h2 (hw.nb_link M) n2 (by
      rw [hw.lk_nb h]
      exact m1)
    exact ⟨hw.2.2, fun hc => f.fl.2.1 (k1.1 hc), fun hc => f.fl.2.2 (k2.1 hc)⟩
  · have n4 : S.lk (S.nx c) ∉ K := n3 f
    obtain ⟨_, b2, b3, _, _⟩ := flip_dart (r := r) h E hK h1 h2 hbA n2
    obtain ⟨_, _, e3, _, _⟩ := flip_dart (r := r) h E hK h1 h2 hw.2.1.2.1 n4
    refine Or.inr ⟨hwt, hnd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c2]
      exact (flip_mk h E hK h1 h2 hw.2.2 m1 n2).2 f.m1
    · rw [flip_lk, c1]
      refine (flip_mk h E hK h1 h2 (hw.2.1.symm h) n4 ?_).2 f.m2
      rwa [h.lk2 _ hw.2.1.1]
    · rw [hnb]
      exact (flip_jn h E hK h1 h2 hbA n2).2 hj
    · rw [hnb, b3]
      exact hd'
    · rw [flip_lk, c1, e3, flip_jn h E hK h1 h2 hw.2.1.2.1 n4]
      exact f.free

/-- **A flip that keeps a critical pair of `X`, and after which its target is the apex of a plain
triangle,
shows that there is an exceptional wall in `X`**: the loaded wall beside `J`. It was loaded before
the flip,
too, because by `hw` there is no loaded wall in the triangles of the flip -/
theorem MinS.keep_wish (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hl : S.Link s)
    (M' : Min r (S.flip r s) d k) (h' : MinS r (S.flip r s) d X p 0)
    (hv : 1 ≤ (S.flip r s).v0 (S.target c)) (hK : S.TSet K) (h1 : s ∈ K) (h2 : S.lk s ∈ K)
    (hw : ∀ q ∈ K, S.dm q = 0) (f : S.FFlag d c ∨ S.DFlag d c) (hc : c ∈ X) (n1 : c ∉ K)
    (n2 : S.nb c ∉ K) (n3 : S.DFlag d c → S.ob c ∉ K) : ∃ q ∈ X, S.FreeWish q := by
  have hg := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have E := hP.six hl
  obtain ⟨hwt, hj, _, _⟩ := M.flag_jn f
  have hbA := hwt.nbA
  have hJ := (h.inner_nb M hi hc hwt).1
  obtain ⟨f', e1⟩ := flag_keep (r := r) M E hK h1 h2 f n1 n2 n3
  obtain ⟨_, b2, _, _, _⟩ := flip_dart (r := r) hg E hK h1 h2 hbA n2
  have n4 : S.pv (S.nb c) ∉ K := fun hc => n2 (by
    have := hK.2 _ hc
    rwa [hg.nx_pv hbA] at this)
  have et : (S.flip r s).target c = S.target c := by
    change (S.flip r s).org ((S.flip r s).pv ((S.flip r s).nb c)) = S.org (S.pv (S.nb c))
    rw [e1, b2]
    exact (flip_dart (r := r) hg E hK h1 h2 (hg.pvA hbA) n4).2.2.2.1
  have hJ' : (S.flip r s).nb c ∈ X := by
    rw [e1]
    exact hJ
  rcases (h'.flag_inside M' rfl f' hc hJ').2 with h3 | h3
  · rw [et] at h3
    have := h3.1
    omega
  · have h4 : 0 < S.dm ((S.flip r s).pv (S.lk (S.pv (S.nb c)))) := by
      have h5 : 0 < S.dm ((S.flip r s).pv (S.lk ((S.flip r s).pv ((S.flip r s).nb c)))) := h3.1
      rw [e1, b2] at h5
      exact h5
    have l1 := hj _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
    have n5 : S.lk (S.pv (S.nb c)) ∉ K := fun hc => by
      have h6 := hw _ ((flip_tset (r := r) hK h1 h2).pv_mem hc)
      omega
    rw [(flip_dart (r := r) hg E hK h1 h2 l1.2.1 n5).2.1] at h4
    exact ⟨_, h.front_free M hj hJ h4⟩

/-! ## 3. The link between the target and the apex of a reflex pair -/

section link
variable (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
  (f : S.DFlag d c)
include M h hi hc f

/-- Lemma 9.4(a): the triangle behind the link `z q` lies in `X`, if the target `q` is not
`p` -/
theorem MinS.behind_mem (ht : S.target c ≠ p) :
    S.nx (S.nb c) ∈ X ∧ S.lk (S.nx (S.nb c)) ∈ X := by
  have hX := h.ts M
  have hsX : S.nx (S.nb c) ∈ X := hX.2 _ (h.inner_nb M hi hc f.wt).1
  refine ⟨hsX, ?_⟩
  by_contra hn
  have hl : S.Link (S.nx (S.nb c)) := f.jn _ nx_mem_tri
  rcases h.exit_p M (mem_exits.2 ⟨hsX, hl, hn⟩) with ⟨e1, _⟩ | ⟨e1, _⟩
  · rw [f.wt.org_nx_nb M] at e1
    exact h.quiet M hc f.wt.1 e1
  · exact ht e1

/-- the link `z q` is not flippable: after the flip `c` would be the wall of a reflex pair whose
target is the
third vertex `w` of the triangle behind the link. But `w` is not exceptional, and beside the new
junction
there lies another junction, no loaded triangle -/
theorem MinS.link_not_flp (hs : S.nx (S.nb c) = s) (h2 : S.lk s ∈ X) (hf : S.Flp s) : False := by
  have hg := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hX := h.ts M
  have hcA := hX.1 hc
  have hJ := (h.inner_nb M hi hc f.wt).1
  have hbA := hX.1 hJ
  have hsX : s ∈ X := by
    rw [← hs]
    exact hX.2 _ hJ
  have htr : S.tri s = S.tri (S.nb c) := by
    rw [← hs]
    exact hg.tri_nx hbA
  have j1 : S.Jn s := by
    unfold Jn
    rw [htr]
    exact f.jn
  have j2 : S.Jn (S.lk s) := by
    have := M.behind (Or.inl f)
    rwa [hs] at this
  have E : S.Six s := hP.six hf.1
  have ep : S.pv s = S.nb c := by
    rw [← hs]
    exact hg.pv_nx hbA
  have d1 : d ∉ S.tri s := fun h3 => h.nd (hX.tri_sub hsX h3)
  have d2 : d ∉ S.tri (S.lk s) := fun h3 => h.nd (hX.tri_sub h2 h3)
  obtain ⟨_, h', _⟩ := h.flip M rfl hi hsX h2 hf (Or.inl ⟨j1, j2⟩)
  obtain ⟨hr, v0, jn, _⟩ := M.flip_junctions (r := r) hf j1 j2 d1 d2
  have M' := M.reach hr
  -- the triangles of the flip; those of the critical pair are not among them
  have hK : S.TSet (S.tri s ∪ S.tri (S.lk s)) :=
    (hg.tset_tri hf.1.1).union (hg.tset_tri hf.1.2.1)
  have k1 : s ∈ S.tri s ∪ S.tri (S.lk s) := mem_union_left _ mem_tri_self
  have k2 : S.lk s ∈ S.tri s ∪ S.tri (S.lk s) := mem_union_right _ mem_tri_self
  have kw : ∀ q ∈ S.tri s ∪ S.tri (S.lk s), S.Link q := by
    intro q hq
    rcases mem_union.1 hq with h3 | h3
    · exact j1 q h3
    · exact j2 q h3
  have n1 : c ∉ S.tri s ∪ S.tri (S.lk s) := fun h3 => f.wt.1.1.2 (kw c h3)
  have m1 : S.pv c ∉ S.tri s ∪ S.tri (S.lk s) := fun hc => n1 (by
    have := hK.2 _ hc
    rwa [hg.nx_pv hcA] at this)
  have m2 : S.nx c ∉ S.tri s ∪ S.tri (S.lk s) := fun hc => n1 (by
    have := hK.pv_mem hc
    rwa [hg.pv_nx hcA] at this)
  have n4 : S.lk (S.nx c) ∉ S.tri s ∪ S.tri (S.lk s) := by
    intro h3
    rcases mem_union.1 h3 with h4 | h4
    · rw [htr] at h4
      exact f.far_not M (mem_union_left _ h4)
    · have h5 : S.tri (S.lk (S.nx c)) = S.tri (S.lk s) := hg.tri_eq hf.1.2.1 h4
      refine f.free ⟨?_, ?_⟩
      · unfold Jn
        rw [h5]
        exact j2
      · rw [h5]
        exact d2
  obtain ⟨c1, c2, c3, _, _⟩ := flip_dart (r := r) hg E hK k1 k2 hcA n1
  obtain ⟨_, _, _, _, a1⟩ := flip_dart (r := r) hg E hK k1 k2 f.wt.2.2.1 m1
  obtain ⟨_, _, o3, _, _⟩ := flip_dart (r := r) hg E hK k1 k2 f.wt.2.1.2.1 n4
  -- the new junction behind `pv c`
  have enb : (S.flip r s).nb c = S.nb c := by
    change S.lk ((S.flip r s).pv c) = S.lk (S.pv c)
    rw [c2]
  have e1 : (S.flip r s).pv (S.nb c) = S.s1 r s := by
    rw [← ep]
    exact flip_pv_b E
  have e2 : (S.flip r s).nx (S.nb c) = S.nx (S.lk s) := by
    rw [← ep]
    exact flip_nx_b E
  have e3 : (S.flip r s).target c = S.org (S.pv (S.lk s)) := by
    change (S.flip r s).org ((S.flip r s).pv ((S.flip r s).nb c)) = _
    rw [enb, e1]
    exact flip_org_p E
  -- `c` is the wall of a reflex pair again
  have f' : (S.flip r s).DFlag d c := by
    refine ⟨(flip_wt hg E hK k1 k2 hcA n1).2 f.wt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c3]
      exact f.nd
    · rw [c2]
      refine ⟨f.wt.2.2, ?_⟩
      have a2 : (S.flip r s).ang ((S.flip r s).nx ((S.flip r s).lk (S.pv c))) =
          S.ang s + S.ang (S.nx (S.lk s)) := by
        change (S.flip r s).ang ((S.flip r s).nx (S.nb c)) = _
        rw [e2]
        exact flip_ang_c E
      have a3 : 1 ≤ S.ang (S.pv c) + S.ang (S.nx (S.nb c)) := f.m1.2
      rw [hs] at a3
      have a4 := hP.pos _ E.cA
      rw [a1, a2]
      linarith
    · rw [flip_lk, c1]
      refine (flip_mk hg E hK k1 k2 (f.wt.2.1.symm hg) n4 ?_).2 f.m2
      rwa [hg.lk2 _ f.wt.2.1.1]
    · rw [enb]
      refine jn _ (mem_union_left _ ?_)
      rw [← ep]
      exact pv_mem_tri
    · rw [enb]
      exact fun h3 => h.nd ((h'.ts M').tri_sub hJ h3)
    · rw [flip_lk, c1, o3, flip_jn hg E hK k1 k2 f.wt.2.1.2.1 n4]
      exact f.free
  have hJ' : (S.flip r s).nb c ∈ X := by
    rw [enb]
    exact hJ
  rcases (h'.flag_inside M' rfl (Or.inr f') hc hJ').2 with h3 | h3
  · -- `w` would be exceptional, before the flip, too
    rw [e3] at h3
    have h4 : S.Idle (S.org (S.pv (S.lk s))) := by
      refine ⟨(v0 _).symm.trans h3.1, fun x hx he => ?_⟩
      by_contra h0
      have hw : S.Wall x := ⟨hx, hg.dmW x hx (Nat.pos_of_ne_zero h0)⟩
      obtain ⟨g1, g2⟩ := Reg.flip_wall (r := r) hg hf.1 (hP.lk_not_mem_tri hf.1) hw
      refine h0 (h3.2 x hx ?_)
      rw [g1, g2]
      exact he
    have wX : S.pv (S.lk s) ∈ X := hX.pv_mem h2
    have wn := h.idle_ne M h4
    rcases h.flag_item M hi (Or.inr f) hc with h5 | ⟨_, h5, h6⟩
    · have h6 : S.org (S.pv (S.lk s)) = S.org (S.pv (S.nb c)) :=
        (h.free_unique M rfl hi).2.2 _ wX _ (hX.pv_mem hJ) wn (h.idle_ne M h5) h4 h5
      have h7 : S.org (S.lk s) = S.org (S.pv (S.nb c)) := by
        have h8 : S.dst s = S.org (S.pv (S.nb c)) := by
          subst hs
          rfl
        rw [hg.org_lk hf.1, h8]
      exact (M.corners hf.1.2.1).2.2 (h6.trans h7.symm)
    · exact (h.free_unique M rfl hi).2.1 _ h5 h6 _ wX wn h4
  · -- the loaded wall beside the new junction would be a link
    have h5 : 0 < S.dm ((S.flip r s).pv (S.lk ((S.flip r s).pv ((S.flip r s).nb c)))) := h3.1
    rw [enb, e1, E.lkp r, flip_pv_q E] at h5
    exact hg.dmW _ E.aA h5 (j1 _ nx_mem_tri)

/-- **Lemma 9.4(b)**: in a reflex pair in `X`, the link from the target `q` to the apex `z`
is reflex at `q`, if the triangle behind it lies in `X`. The dart `q → z` is `S.lk (S.nx (S.nb
c))` -/
theorem MinS.link_marked (h2 : S.lk (S.nx (S.nb c)) ∈ X) : S.Mk (S.lk (S.nx (S.nb c))) := by
  have hg := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hl : S.Link (S.nx (S.nb c)) := f.jn _ nx_mem_tri
  have o1 : S.org (S.nx (S.nb c)) = S.org (S.pv c) := f.wt.org_nx_nb M
  have o2 : S.org (S.lk (S.nx c)) = S.org (S.pv c) := by
    rw [hg.org_lk f.wt.2.1]
    rfl
  rcases mk_cases hP hl with ⟨hf, _, _⟩ | ⟨h3, _, _⟩ | ⟨_, h3, _⟩
  · exact (h.link_not_flp M hi hc f rfl h2 hf).elim
  · -- three links would be reflex at `z`
    refine (M.marks_three f.m1 f.m2 h3 o2.symm o1.symm ?_ ?_ ?_).elim
    · intro e
      refine f.far_not M (mem_union_right _ ?_)
      rw [← e]
      exact pv_mem_tri
    · intro e
      refine f.t_not_J M (Reg.pv_mem_tri (S := S) (x := c)) ?_
      rw [e]
      exact nx_mem_tri
    · intro e
      refine f.far_not M (mem_union_left _ ?_)
      rw [e]
      exact nx_mem_tri
  · exact h3

end link

end Reg
end VertexGuards
