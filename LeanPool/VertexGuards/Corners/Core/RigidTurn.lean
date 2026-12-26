/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidDefs

/-! # Rigid fragments: the link between the target and the apex

Tools for Lemma 9.6 and Lemma 9.7.

* `Min.mark_tot`: if a link inside `X` is reflex at `v`, then `v` is not convex in `X`.
* `Min.net_one`: if neither triangle at such a link is plain, `v` still has a charge of at least 1.
* `MinS.turn_doubled` and `MinS.mk_or_idle` are the heart of Lemma 9.4(b). Let `J₁` be the
  junction of a reflex pair, `z` its apex, `q` its target, and `J₂` the junction behind the link
  `z q`. If
  `z q` is flippable, it is flipped. This gives a reflex pair with another target `w`, beside
  whose junction
  there lies no loaded triangle. So `w` is an exceptional vertex by Lemma 6.7, and it is one in
  `S`, too. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c l s x y q : D} {k : ℕ}
  {X : Finset D} {p v a u : V} {j : ℕ}

/-! ## 1. Which triangles are plain -/

theorem Jn.not_hasWT (hj : S.Jn x) : ¬ S.HasWT x := fun ⟨c, hc, hw⟩ => hw.1.1.2 (hj c hc)

theorem Jn.of_tri (h : S.Glued) (hx : x ∈ S.A) (hj : S.Jn x) (hy : y ∈ S.tri x) : S.Jn y := by
  unfold Jn
  rw [h.tri_eq hx hy]
  exact hj

theorem hasWT_tri (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.tri x) : S.HasWT y ↔ S.HasWT x := by
  unfold HasWT
  rw [h.tri_eq hx hy]

/-- a loaded triangle is not plain -/
theorem wish_not_hasWT (h : S.Glued) (hq : q ∈ S.A) (h0 : 0 < S.dm q) (hy : y ∈ S.tri q) :
    ¬ S.HasWT y := by
  rw [hasWT_tri h hq hy]
  rintro ⟨c, hc, hw⟩
  have h1 := hw.dm h (h.mem_tri_symm hq hc)
  omega

/-! ## 2. Reflex links and angles in `X` -/

theorem two_ang_aux {ln : V → ℕ} {o : ℕ} (hP : S.Piece ln o) (hX : X ⊆ S.A)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (e : S.org y = S.org x) :
    S.ang x + S.ang y ≤ (S.res X).tot (S.org x) := by
  classical
  rw [tot_eq]
  have h1 : ({x, y} : Finset D) ⊆ (S.res X).A.filter fun z => (S.res X).org z = S.org x := by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with e1 | e1
    · rw [e1]
      exact mem_filter.2 ⟨hx, rfl⟩
    · rw [e1]
      exact mem_filter.2 ⟨hy, e⟩
  have h2 : ∑ z ∈ ({x, y} : Finset D), (S.res X).ang z ≤
      ∑ z ∈ (S.res X).A.filter (fun z => (S.res X).org z = S.org x), (S.res X).ang z :=
    sum_le_sum_of_subset_of_nonneg h1 fun z hz _ => (hP.pos z (hX (mem_filter.1 hz).1)).le
  rw [sum_pair hxy] at h2
  exact h2

/-- the angles of two triangles of `X` at the same vertex are together at most the angle of `X`
there -/
theorem Min.two_ang (M : Min r S d k) (hX : X ⊆ S.A) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (e : S.org y = S.org x) : S.ang x + S.ang y ≤ (S.res X).tot (S.org x) := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  exact two_ang_aux hP hX hx hy hxy e

/-- if a link inside `X` is reflex at a vertex, this vertex is not convex in `X` -/
theorem Min.mark_tot (M : Min r S d k) (hX : S.TSet X) (h1 : s ∈ X) (h2 : S.lk s ∈ X)
    (hs : S.Mk s) : 1 ≤ (S.res X).tot (S.org s) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have h3 : S.nx (S.lk s) ∈ X := hX.2 _ h2
  have n1 : s ≠ S.nx (S.lk s) := by
    intro e
    refine hP.lk_not_mem_tri hs.1 ?_
    have e1 : S.pv s = S.lk s := by
      have e2 : S.pv s = S.pv (S.nx (S.lk s)) := congrArg S.pv e
      rw [e2, h.pv_nx hs.1.2.1]
    rw [← e1]
    exact Reg.pv_mem_tri
  have h4 := M.two_ang hX.1 h1 h3 n1 (h.dst_lk hs.1)
  exact hs.2.trans h4

/-- a flip inside `X` keeps the angle of `X` at every vertex -/
theorem Min.flip_tot_res (M : Min r S d k) (hX : S.TSet X) (h1 : s ∈ X) (h2 : S.lk s ∈ X)
    (hs : S.Link s) (v : V) : ((S.flip r s).res X).tot v = (S.res X).tot v := by
  obtain ⟨ln, o, hP⟩ := M.ok
  have e : (S.res X).flip r s = (S.flip r s).res X := flip_res ..
  rw [← e]
  exact flip_tot (M.glued.res hX) ((link_res hX.1).2 ⟨h1, hs, h2⟩) (hP.lk_not_mem_tri hs) v

/-! ## 3. A reflex link that does not lower the charge -/

omit [DecidableEq D] in
theorem sum_le_one_of {F : Finset D} {g : D → ℕ} (h0 : ∀ s ∈ F, s = l → g s = 0)
    (h1 : ∀ s ∈ F, g s ≤ 1) (h2 : ∀ s ∈ F, ∀ s' ∈ F, s ≠ l → s' ≠ l → s = s') :
    ∑ s ∈ F, g s ≤ 1 := by
  classical
  by_cases hex : ∃ s ∈ F, s ≠ l
  · obtain ⟨s, hs, hne⟩ := hex
    have e : ∑ s ∈ F, g s = g s := by
      refine sum_eq_single_of_mem s hs fun s' hs' hne' => ?_
      by_cases e : s' = l
      · exact h0 s' hs' e
      · exact (hne' (h2 s' hs' s hs e hne)).elim
    rw [e]
    exact h1 s hs
  · have e : ∑ s ∈ F, g s = 0 := by
      refine sum_eq_zero fun s hs => h0 s hs ?_
      by_contra hne
      exact hex ⟨s, hs, hne⟩
    rw [e]
    exact Nat.zero_le 1

omit [DecidableEq D] in
/-- if no loaded wall ends at `v`, then `E` is 0 -/
theorem Bare.E_zero (hX : X ⊆ S.A) (hb : S.Bare v) : S.E X v = 0 := by
  classical
  unfold E
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro q hq ⟨h1, h2⟩
  have h3 := hb q (hX hq) h2
  omega

/-- **A reflex link between two triangles that are not plain**: if no loaded wall ends at `v`,
then `v` has a
charge of at least 1. For a second link that is reflex at `v` is a side of one of these two
triangles, so at
most one pair counts in `U` -/
theorem Min.net_one (M : Min r S d k) (hX : S.TSet X) (hv : 1 ≤ (S.res X).cop v) (hb : S.Bare v)
    (m : S.Mk l) (ol : S.org l = v) (w1 : ¬ S.HasWT l)
    (w2 : ¬ S.HasWT (S.lk l)) : 1 ≤ S.net X v := by
  classical
  have h := M.glued
  have hlA := m.1.1
  have hU : S.U X v ≤ 1 := by
    rw [M.U_eq hX v]
    refine sum_le_one_of (l := l) ?_ ?_ ?_
    · intro s hs e
      rw [e, ite_eq_right w1, ite_eq_right w2]
    · intro s hs
      obtain ⟨hsX, hsl, hm, ho⟩ := mem_filter.1 hs
      by_cases e : s = l
      · rw [e, ite_eq_right w1, ite_eq_right w2]
        exact Nat.zero_le 1
      · have hsA := hm.1.1
        rcases M.marks_two m hm (ol.trans ho.symm) (Ne.symm e) with e1 | e1
        · have e2 : S.lk s = S.pv l := by
            rw [e1]
            exact h.lk2 _ (h.pvA hlA)
          have w3 : ¬ S.HasWT (S.lk s) := by
            rw [e2, hasWT_tri h hlA Reg.pv_mem_tri]
            exact w1
          rw [ite_eq_right w3]
          split_ifs <;> omega
        · have e2 : S.lk l = S.pv s := by
            rw [e1]
            exact h.lk2 _ (h.pvA hsA)
          have w3 : ¬ S.HasWT s := by
            rw [← hasWT_tri h hsA Reg.pv_mem_tri, ← e2]
            exact w2
          rw [ite_eq_right w3]
          split_ifs <;> omega
    · intro s hs s' hs' n1 n2
      obtain ⟨_, _, hm, ho⟩ := mem_filter.1 hs
      obtain ⟨_, _, hm', ho'⟩ := mem_filter.1 hs'
      by_contra n3
      exact M.marks_three m hm hm' (ol.trans ho.symm) (ol.trans ho'.symm) (Ne.symm n1) (Ne.symm
        n2) n3
  have hE := hb.E_zero hX.1
  unfold net
  rw [hE]
  omega

/-! ## 4. The junction behind the link `z q` -/

/-- the triangle `J₂` behind the link `z q` lies in `X`, if the target is not `p`; see
Lemma 9.4(a) -/
theorem MinS.behind_in (M : Min r S d k) (h : MinS r S d X p j) (hw : S.WT c) (hj : S.Jn (S.nb c))
    (hc : c ∈ X) (hb : S.nb c ∈ X) (hq : S.target c ≠ p) : S.lk (S.nx (S.nb c)) ∈ X := by
  by_contra hn
  have he : S.nx (S.nb c) ∈ S.exits X :=
    Reg.mem_exits.2 ⟨(h.ts M).2 _ hb, hj _ Reg.nx_mem_tri, hn⟩
  rcases h.exit_p M he with ⟨e1, _⟩ | ⟨e1, _⟩
  · exact h.quiet M hc hw.1 ((hw.org_nx_nb M).symm.trans e1)
  · exact hq e1

/-- in a reflex pair the link `z q` is not reflex at the apex `z`, because two other links are -/
theorem DFlag.not_mk (M : Min r S d k) (f : S.DFlag d c) : ¬ S.Mk (S.nx (S.nb c)) := by
  intro hm
  have h := M.glued
  have hcA := f.wt.1.1.1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := M.flag_names (Or.inr f)
  have o1 : S.org (S.pv c) = S.org (S.lk (S.nx c)) := (h.org_lk f.wt.2.1).symm
  have o2 : S.org (S.pv c) = S.org (S.nx (S.nb c)) := (f.wt.org_nx_nb M).symm
  have d1 : S.dst (S.pv c) = S.org c := h.dst_pv hcA
  have d2 : S.dst (S.lk (S.nx c)) = S.dst c := h.dst_lk f.wt.2.1
  have d3 : S.dst (S.nx (S.nb c)) = S.target c := rfl
  refine M.marks_three f.m1 f.m2 hm o1 o2 ?_ ?_ ?_
  · intro e
    exact n6 (d1.symm.trans ((congrArg S.dst e).trans d2))
  · intro e
    exact n2 (d3.symm.trans ((congrArg S.dst e).symm.trans d1))
  · intro e
    exact n3 (d3.symm.trans ((congrArg S.dst e).symm.trans d2))

/-- **The flip of the link `z q`** between the junctions `J₁` and `J₂` of a reflex pair in `X`. In
the new
complex `c` is the wall of a reflex pair again, its target is the third vertex `w` of `J₂`, and
the triangle
beside its junction, which would have to be loaded, is a junction. So `w` is an exceptional
vertex, and it is
not `p` -/
theorem MinS.turn_doubled (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (f : S.DFlag d c) (hc : c ∈ X) (hb : S.nb c ∈ X) (ho : S.ob c ∈ X)
    (hl : S.lk (S.nx (S.nb c)) ∈ X) (hf : S.Flp (S.nx (S.nb c))) :
    S.Idle (S.org (S.pv (S.lk (S.nx (S.nb c))))) ∧ S.org (S.pv (S.lk (S.nx (S.nb c)))) ≠ p := by
  have g := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hX := h.ts M
  have hcA := f.wt.1.1.1
  have hbA := f.wt.nbA
  have hnX : S.nx (S.nb c) ∈ X := hX.2 _ hb
  have hnA : S.nx (S.nb c) ∈ S.A := hX.1 hnX
  have hlA : S.lk (S.nx (S.nb c)) ∈ S.A := hX.1 hl
  have hoA : S.lk (S.nx c) ∈ S.A := hX.1 ho
  have e0 : S.pv (S.nx (S.nb c)) = S.nb c := g.pv_nx hbA
  have j1 : S.Jn (S.nx (S.nb c)) := Jn.of_tri g hbA f.jn Reg.nx_mem_tri
  have j2 : S.Jn (S.lk (S.nx (S.nb c))) := M.behind (Or.inl f)
  have H : S.Six (S.nx (S.nb c)) := hP.six hf.1
  have nd : ∀ {y}, y ∈ X → d ∉ S.tri y := fun hy h1 => h.nd (hX.tri_sub hy h1)
  obtain ⟨k1, k2, -⟩ := h.flip M rfl hi hnX hl hf (Or.inl ⟨j1, j2⟩)
  obtain ⟨-, v1, v2, v3⟩ := M.flip_junctions hf j1 j2 (nd hnX) (nd hl)
  have M' := M.reach k1
  have g' := M'.glued
  -- a triangle that is not a junction is not changed
  have out : ∀ {y}, ¬ S.Jn y → y ∈ S.A → y ∉ S.tri (S.nx (S.nb c)) ∧
      y ∉ S.tri (S.lk (S.nx (S.nb c))) := fun {y} hy _ =>
    ⟨fun h1 => hy (Jn.of_tri g hnA j1 h1), fun h1 => hy (Jn.of_tri g hlA j2 h1)⟩
  have nc : ∀ {y}, y ∈ S.tri c → ¬ S.Jn y := fun {y} hy h1 =>
    f.wt.1.1.2 (h1 c (g.mem_tri_symm hcA hy))
  have nt : ¬ S.Jn (S.lk (S.nx c)) := fun h1 => f.free ⟨h1, nd ho⟩
  obtain ⟨c1, c2⟩ := out (nc Reg.mem_tri_self) hcA
  obtain ⟨t1, t2⟩ := out nt hoA
  obtain ⟨p1, p2⟩ := out (nc Reg.pv_mem_tri) (g.pvA hcA)
  obtain ⟨n1, n2⟩ := out (nc Reg.nx_mem_tri) (g.nxA c hcA)
  have a1 : (S.flip r (S.nx (S.nb c))).nx (S.nb c) = S.nx (S.lk (S.nx (S.nb c))) := by
    have := flip_nx_b (r := r) H
    rwa [e0] at this
  have a2 : (S.flip r (S.nx (S.nb c))).pv (S.nb c) = S.s1 r (S.nx (S.nb c)) := by
    have := flip_pv_b (r := r) H
    rwa [e0] at this
  have a3 := flip_ang_c (r := r) H
  have a4 := flip_org_p (r := r) H
  have a5 := flip_pv_q (r := r) H
  have b1 : (S.flip r (S.nx (S.nb c))).nx c = S.nx c := flip_nx_out c1 c2
  have b2 : (S.flip r (S.nx (S.nb c))).pv c = S.pv c := flip_pv_out g H hcA c1 c2
  have b3 : (S.flip r (S.nx (S.nb c))).tri c = S.tri c := flip_tri_out g H hcA c1 c2
  have b4 : (S.flip r (S.nx (S.nb c))).tri (S.lk (S.nx c)) = S.tri (S.lk (S.nx c)) :=
    flip_tri_out g H hoA t1 t2
  have b5 : (S.flip r (S.nx (S.nb c))).ang (S.pv c) = S.ang (S.pv c) := flip_ang_out p1 p2
  have ks := H.lkp r
  set T := S.flip r (S.nx (S.nb c)) with hT
  have tl : T.lk = S.lk := rfl
  have eb : T.nb c = S.nb c := by
    change T.lk (T.pv c) = _
    rw [b2]
    rfl
  have f' : T.DFlag d c := by
    refine ⟨⟨flip_post.2 f.wt.1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b1]
      exact f.wt.2.1
    · rw [b2]
      exact f.wt.2.2
    · rw [b3]
      exact f.nd
    · rw [b2]
      refine ⟨f.wt.2.2, ?_⟩
      have e1 : T.nx (T.lk (S.pv c)) = S.nx (S.lk (S.nx (S.nb c))) := a1
      have e2 : 1 ≤ S.ang (S.pv c) + S.ang (S.nx (S.nb c)) := f.m1.2
      have e3 := hP.pos _ (g.nxA _ hlA)
      rw [e1, b5, a3]
      linarith
    · rw [b1, tl]
      have hk : ∀ {y}, y ∈ S.A → y ∉ S.tri (S.nx (S.nb c)) ∧ y ∉ S.tri (S.lk (S.nx (S.nb c))) →
          y ∈ S.A \ (S.tri (S.nx (S.nb c)) ∪ S.tri (S.lk (S.nx (S.nb c)))) := fun hy h1 =>
        mem_sdiff.2 ⟨hy, fun h2 => (mem_union.1 h2).elim h1.1 h1.2⟩
      have e1 : S.lk (S.lk (S.nx c)) = S.nx c := g.lk2 _ (g.nxA c hcA)
      refine (Reg.Mk.same v3 rfl (f.wt.2.1.symm g) (hk hoA ⟨t1, t2⟩) ?_ ?_).2 f.m2
      · rw [e1]
        exact hk (g.nxA c hcA) ⟨n1, n2⟩
      · rw [e1]
        exact hk (g.pvA hcA) ⟨p1, p2⟩
    · rw [eb]
      refine v2 _ (mem_union_left _ ?_)
      rw [g.tri_nx hbA]
      exact Reg.mem_tri_self
    · rw [eb]
      exact fun h1 => h.nd ((k2.ts M').tri_sub hb h1)
    · rw [b1, tl]
      rintro ⟨q1, q2⟩
      rw [b4] at q2
      refine f.free ⟨fun y hy => ?_, q2⟩
      exact q1 y (by rw [b4]; exact hy)
  have et : T.target c = S.org (S.pv (S.lk (S.nx (S.nb c)))) := by
    change T.org (T.pv (T.nb c)) = _
    rw [eb, a2, a4]
  obtain ⟨-, q⟩ := k2.flag_inside M' rfl (Or.inr f') hc (by rw [eb]; exact hb)
  rcases q with q | q
  · rw [et] at q
    have hv : S.v0 (S.org (S.pv (S.lk (S.nx (S.nb c))))) = 0 := (v1 _).symm.trans q.1
    refine ⟨⟨hv, fun x hx hxv => ?_⟩, fun e => ?_⟩
    · by_contra hd
      have hw : S.Wall x := ⟨hx, g.dmW x hx (Nat.pos_of_ne_zero hd)⟩
      obtain ⟨o1, o2⟩ := flip_wall (r := r) g hf.1 (hP.lk_not_mem_tri hf.1) hw
      exact hd (q.2 x hx (by rw [hT, o1, o2]; exact hxv))
    · have h1 := h.p_v0 M
      rw [← e, hv] at h1
      omega
  · exfalso
    have q1 := q.1
    rw [eb, a2, tl, ks, a5] at q1
    have h1 : S.Link (S.nx (S.nx (S.nb c))) := j1 _ Reg.nx_mem_tri
    exact g.dmW _ h1.1 q1 h1

/-- **Lemma 9.4(b)** up to its last step: in a reflex pair in `X`, with `J₂` in `X`, the link
`z q` is reflex at `q`, or the third vertex `w` of `J₂` is an exceptional vertex other than `p` -/
theorem MinS.mk_or_idle (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (f : S.DFlag d c) (hc : c ∈ X) (hb : S.nb c ∈ X) (ho : S.ob c ∈ X)
    (hl : S.lk (S.nx (S.nb c)) ∈ X) :
    S.Mk (S.lk (S.nx (S.nb c))) ∨ (S.Idle (S.org (S.pv (S.lk (S.nx (S.nb c))))) ∧
      S.org (S.pv (S.lk (S.nx (S.nb c)))) ≠ p) := by
  obtain ⟨ln, o, hP⟩ := M.ok
  rcases mk_cases hP (f.jn _ (Reg.nx_mem_tri (S := S) (x := S.nb c))) with h1 | h1 | h1
  · exact Or.inr (h.turn_doubled M hi f hc hb ho hl h1.1)
  · exact (f.not_mk M h1.1).elim
  · exact Or.inl h1.2.1

end Reg
end VertexGuards
