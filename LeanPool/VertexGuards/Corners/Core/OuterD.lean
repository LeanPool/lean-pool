/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.OuterC

/-! # The smallest fragment is inner

The last steps in the proof of Lemma 8.3. Let the smallest fragment `X` be outer, and not a Z. By
`OuterC`, the triangles of `X` at its links `x` and `y` are plain with a wall at `p`: the one with
the wall
`pv x` has the apex `dst x`, the one with the wall `nx y` has the apex `org y`. Both apexes have
charge 0, so
at least two pairs count in `U` there (`MinSide.outer_U`). It follows that `x` is reflex at `p`
(`MinSide.outer_mk_x`), and `y`, too. So both links are sides of one triangle behind them.

If `X` is an A, this triangle is both plain and the junction `J`, a contradiction. If `X` is a Q,
the triangle
is all of `S - X`. The paper has no such fragment, because there at least two plain triangles have
the apex
`p`, but the definition `Side` allows it. In this case every vertex of `S` is a vertex of `X`, so
only the two
ends of one loaded wall can be convex in `S`. This contradicts Lemma 2.3(b). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' q q' s x y w : D} {k : ℕ}
  {X : Finset D} {u v p : V} {κ : Gate D} {A : Finset V} {j : ℕ}

/-- a vertex at which a link is reflex is not convex -/
theorem Piece.mk_tot {ln : V → ℕ} {o : ℕ} (hP : S.Piece ln o) (hm : S.Mk s) :
    1 ≤ S.tot (S.org s) := by
  classical
  have h := hP.toGlued
  have hb : S.back s ∈ S.A := h.back_mem hm.1
  have h1 : ({s, S.back s} : Finset D) ⊆ S.A.filter fun z => S.org z = S.org s := by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.2 ⟨hm.1.1, rfl⟩
    · exact mem_filter.2 ⟨hb, h.org_back hm.1⟩
  have h2 := sum_le_sum_of_subset_of_nonneg (f := S.ang) h1 fun z hz _ =>
    (hP.pos z (mem_filter.1 hz).1).le
  rw [sum_pair (hP.back_ne hm.1).symm] at h2
  rw [S.tot_eq (S.org s)]
  exact hm.2.trans h2

/-- the apex of a plain triangle of `X` has charge 0, so `U` is at least 2 there -/
theorem MinSide.outer_U (M : Min r S d k) (h : MinSide r S d X x y κ) (hq : q ∈ X)
    (hd : 0 < S.dm q)
    (h0 : ∀ v ∈ S.nms X, v ≠ S.org x → v ≠ S.org q → v ≠ S.dst q → S.net X v = 0)
    (hc : c ∈ X) (hw : S.WT c) : 2 ≤ S.U X (S.apex c) := by
  classical
  have hg := M.glued
  have H := h.side
  have hcA := H.ts.1 hc
  have hp : S.apex c ≠ S.org x := H.quiet c hc hw.1
  have hb : S.Bare (S.apex c) := by
    refine M.bare (v0_pos (hg.pvA hcA) ?_)
    rw [hg.nx_pv hcA]
    exact hw.1
  have hn : S.apex c ∈ S.nms X := mem_nms.2 ⟨_, H.ts.pv_mem hc, rfl⟩
  have n1 : ∀ v, (S.org q = v ∨ S.dst q = v) → S.apex c ≠ v := by
    intro v hv e
    have := hb q (H.ts.1 hq) (by rwa [e])
    omega
  have h1 := h0 _ hn hp (n1 _ (Or.inl rfl)) (n1 _ (Or.inr rfl))
  have e1 : (S.res X).cop (S.apex c) = 1 := H.cop_one M ⟨_, H.ts.pv_mem hc, rfl⟩ hp
  have e2 : S.E X (S.apex c) = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h4, h5⟩
    have := hb q (H.ts.1 hq) h5
    omega
  unfold net at h1
  rw [e1, e2] at h1
  push_cast at h1
  omega

/-- the link `x` is reflex at `p` -/
theorem MinSide.outer_mk_x (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) (hw : S.WT (S.pv x)) (hU : 2 ≤ S.U X (S.apex (S.pv x))) :
    S.Mk x := by
  classical
  have hg := M.glued
  have H := h.side
  obtain ⟨hx, hl, hlx⟩ := H.x_mem
  have hxA := hl.1
  have hcX := H.ts.pv_mem hx
  have hd : d ∉ S.tri (S.pv x) := fun h1 => H.nd (H.ts.tri_sub hcX h1)
  have e1 : S.nx (S.pv x) = x := hg.nx_pv hxA
  have e2 : S.ob (S.pv x) = S.lk x := congrArg S.lk e1
  have hj := H.behind_x
  obtain ⟨ln, o, hP⟩ := M.ok
  rcases mk_cases hP hl with h1 | h1 | h1
  · exfalso
    have f := (M.turn_flag hw hd).2 (by rw [e1]; exact h1.1)
    have h2 := (M.mir_fflag f).2.2
    rw [e2] at h2
    exact hj h2
  · exact h1.1
  · exfalso
    have h0 : S.U X (S.apex (S.pv x)) = 0 := by
      rw [M.U_eq H.ts]
      refine sum_eq_zero fun s hs => ?_
      obtain ⟨hs1, hs2, hs3, hs4⟩ := mem_filter.1 hs
      exfalso
      have e3 : S.org (S.lk x) = S.org s := by
        rw [hg.org_lk hl, hs4]
        change _ = S.org (S.pv (S.pv x))
        rw [hg.pv_pv hxA]
        rfl
      have hne : S.lk x ≠ s := fun e => hlx (e ▸ hs1)
      rcases M.marks_two h1.2.1 hs3 e3 hne with e | e
      · -- then `lk x` would lie in `X`
        have e4 : S.lk s = S.pv (S.lk x) := by
          rw [e]
          exact hg.lk2 _ (hg.pvA hl.2.1)
        rw [e4] at hs2
        have h2 := H.ts.2 _ hs2
        rw [hg.nx_pv hl.2.1] at h2
        exact hlx h2
      · -- the plain triangle at `x` is reflex
        have hsA := H.ts.1 hs1
        have e4 : x = S.pv s := hg.lk_inj hxA (hg.pvA hsA) e
        have e5 : S.pv (S.pv x) = s := by rw [hg.pv_pv hxA, e4, hg.nx_pv hsA]
        have e6 : S.nb (S.pv x) = S.lk s := congrArg S.lk e5
        rcases M.two_marks hw hd (by rwa [e5]) (by rw [e2]; exact h1.2.1) with f | f | f
        · exact h.outer_flag M ho (Or.inr f) hcX (by rwa [e6])
        · have h2 := (M.mir_dflag f).2.2.2.2.1
          rw [e2] at h2
          exact hj h2
        · have h2 := f.2.1
          rw [e2] at h2
          exact hj h2
    omega

/-- if the link `y` is reflex at its end `org y`, every link inside `X` that is reflex there is
the other link
of the triangle of `X` at `y` -/
theorem Side.mk_at_y (M : Min r S d k) (H : S.Side d X x y κ) (h1 : S.Mk y) (hs : s ∈ X)
    (hs3 : S.Mk s) (e : S.org s = S.org y) (hs2 : S.lk s ∈ X) : s = S.lk (S.pv y) := by
  have hg := M.glued
  obtain ⟨hy, hl, hly⟩ := H.y_mem
  have hne : y ≠ s := fun e1 => hly (e1 ▸ hs2)
  rcases M.marks_two h1 hs3 e.symm hne with e1 | e1
  · exact e1
  · exfalso
    have e2 : S.lk y = S.pv s := by
      rw [e1]
      exact hg.lk2 _ (hg.pvA (H.ts.1 hs))
    exact hly (e2 ▸ H.ts.pv_mem hs)

/-- the link `y` is reflex at `p`, if the triangle behind it is plain -/
theorem MinSide.outer_mk_wall (M : Min r S d k) (h : MinSide r S d X x y .wall)
    (ho : ¬ S.Inn X (S.org x)) (hw : S.WT (S.nx y)) (hU : 2 ≤ S.U X (S.apex (S.nx y))) :
    S.Mk (S.lk y) := by
  classical
  have hg := M.glued
  have H := h.side
  obtain ⟨hy, hl, hly⟩ := H.y_mem
  have hcX := H.ts.2 _ hy
  have hd : d ∉ S.tri (S.nx y) := fun h1 => H.nd (H.ts.tri_sub hcX h1)
  have e1 : S.pv (S.nx y) = y := hg.pv_nx hl.1
  have e2 : S.nb (S.nx y) = S.lk y := congrArg S.lk e1
  have hj : ¬ S.Jn (S.nb (S.nx y)) := by
    rw [e2]
    exact fun h1 => h1.no_wall Reg.nx_mem_tri H.gy.1.1
  obtain ⟨ln, o, hP⟩ := M.ok
  rcases mk_cases hP hl with h1 | h1 | h1
  · exact (hj (((M.turn_flag hw hd).1 (by rw [e1]; exact h1.1)).jn M).1).elim
  · exfalso
    have h0 : S.U X (S.apex (S.nx y)) = 0 := by
      rw [M.U_eq H.ts]
      refine sum_eq_zero fun s hs => ?_
      obtain ⟨hs1, hs2, hs3, hs4⟩ := mem_filter.1 hs
      exfalso
      have hs4 : S.org s = S.org y := by
        rw [hs4]
        exact congrArg S.org e1
      have e : s = S.ob (S.nx y) := H.mk_at_y M h1.1 hs1 hs3 hs4 hs2
      rcases M.two_marks hw hd (by rw [e1]; exact h1.1) (e ▸ hs3) with f | f | f
      · exact hj f.jn
      · exact h.outer_flag' M ho (Or.inr f) hcX (e ▸ hs1)
      · exact hj f.1.1
    omega
  · exact h1.2.1

/-- the link `y` is not flippable, if `J` lies behind it: after the flip, the walls of two plain
triangles
with the same apex would lie on two different boundary curves, against Lemma 5.5 -/
theorem Side.jout_flp (M : Min r S d k) (H : S.Side d X x y (.jout c)) (hw : S.WT (S.nx y)) :
    ¬ S.Flp y := by
  intro hf
  have hg := M.glued
  obtain ⟨hy, hl, hly⟩ := H.y_mem
  obtain ⟨f0, hcX, ey⟩ := H.gy
  have hwc := f0.wt
  have hcA : c ∈ S.A := hwc.1.1.1
  have hn : S.nb c ∈ S.A := hwc.2.2.2.1
  have hnX := H.ts.2 _ hy
  have hd : d ∉ S.tri (S.nx y) := fun h1 => H.nd (H.ts.tri_sub hnX h1)
  have e1 : S.pv (S.nx y) = y := hg.pv_nx hl.1
  have ely : S.lk y = S.pv (S.nb c) := by rw [ey, hg.lk2 _ (hg.pvA hn)]
  have e2 : S.nb (S.nx y) = S.pv (S.nb c) := by
    rw [← ely]
    exact congrArg S.lk e1
  have f : S.FFlag d (S.nx y) := (M.turn_flag hw hd).1 (by rw [e1]; exact hf)
  have tu := f.turned M
  have M' := f.min M
  have et : S.tri (S.nb (S.nx y)) = S.tri (S.nb c) := by rw [e2, hg.tri_pv hn]
  -- the flip does not change the triangle of `c`
  have hK : S.TSet (S.A \ (S.tri (S.nx y) ∪ S.tri (S.nb (S.nx y)))) :=
    TSet.compl hg ((hg.tset_tri (H.ts.1 hnX)).union (hg.tset_tri (e2 ▸ hg.pvA hn)))
  have hcK : c ∈ S.A \ (S.tri (S.nx y) ∪ S.tri (S.nb (S.nx y))) := by
    rw [mem_sdiff, mem_union, not_or]
    refine ⟨hcA, fun h1 => hcX (H.ts.tri_sub hnX h1), fun h1 => ?_⟩
    rw [et] at h1
    exact f0.jn.no_wall h1 hwc.1.1
  have hsame := tu.out
  have a1 : (S.flip r (S.pv (S.nx y))).apex c = S.apex c := by
    unfold Reg.apex
    rw [(hsame.three hK hcK).2.1]
    exact hsame.org _ (hK.pv_mem hcK)
  have a2 : (S.flip r (S.pv (S.nx y))).apex (S.nx y) = S.apex c := by
    rw [tu.apex]
    change S.org (S.pv (S.nb (S.nx y))) = _
    rw [e2, hg.pv_pv hn]
    exact hwc.dst_nb M
  obtain ⟨ln, o, hP⟩ := M.ok
  have hP' := hP.flip (r := r) f.fl
  have h1 := (M'.one_line' hP' (c := S.nx y) (c' := c) tu.wt.1 (flip_post.2 hwc.1)
    (a1.trans a2.symm)).1
  have o1 : (S.flip r (S.pv (S.nx y))).org (S.nx y) = S.org (S.nx y) := by
    refine flip_org_out (fun e => ?_) fun e => ?_
    · exact hw.1.1.2 (e ▸ hw.2.2)
    · exact hw.1.1.2 (e ▸ hw.2.2.symm hg)
  have o2 : (S.flip r (S.pv (S.nx y))).org c = S.org c := hsame.org _ hcK
  have o3 : S.org (S.nx y) = S.target c := by
    change S.dst y = _
    rw [ey]
    exact hg.dst_lk (f0.jn _ Reg.pv_mem_tri)
  rw [o1, o2, o3] at h1
  exact (hwc.lines M f0.jn hP).2.1 h1

/-- the link `y` is reflex at `p`, if `J` lies behind it -/
theorem MinSide.outer_mk_jout (M : Min r S d k) (h : MinSide r S d X x y (.jout c))
    (hw : S.WT (S.nx y)) (hU : 2 ≤ S.U X (S.apex (S.nx y))) : S.Mk (S.lk y) := by
  classical
  have hg := M.glued
  have H := h.side
  obtain ⟨hy, hl, hly⟩ := H.y_mem
  have hcX := H.ts.2 _ hy
  have hd : d ∉ S.tri (S.nx y) := fun h1 => H.nd (H.ts.tri_sub hcX h1)
  have e1 : S.pv (S.nx y) = y := hg.pv_nx hl.1
  obtain ⟨ln, o, hP⟩ := M.ok
  rcases mk_cases hP hl with h1 | h1 | h1
  · exact (H.jout_flp M hw h1.1).elim
  · exfalso
    have h0 : S.U X (S.apex (S.nx y)) ≤ 1 := by
      rw [M.U_eq H.ts]
      have key : ∀ s ∈ X.filter (fun s => S.lk s ∈ X ∧ S.Mk s ∧ S.org s = S.apex (S.nx y)),
          s = S.ob (S.nx y) ∧ ¬ S.HasWT s := by
        intro s hs
        obtain ⟨hs1, hs2, hs3, hs4⟩ := mem_filter.1 hs
        have hs4 : S.org s = S.org y := by
          rw [hs4]
          exact congrArg S.org e1
        have e : s = S.ob (S.nx y) := H.mk_at_y M h1.1 hs1 hs3 hs4 hs2
        refine ⟨e, ?_⟩
        rw [e]
        rcases M.two_marks hw hd (by rw [e1]; exact h1.1) (e ▸ hs3) with f | f | f
        · exact (H.jout_not M e1 f).elim
        · exact (M.mir_dflag f).2.2.2.2.1.no_hasWT
        · exact f.2.1.no_hasWT
      refine (sum_le_card_nsmul _ _ 1 fun s hs => ?_).trans ?_
      · rw [ite_eq_right (key s hs).2]
        split_ifs <;> omega
      · rw [smul_eq_mul, mul_one]
        exact card_le_one.2 fun a ha b hb => (key a ha).1.trans (key b hb).1.symm
    omega
  · exact h1.2.1

/-- if both links are reflex at `p`, the same triangle lies behind both -/
theorem Side.one_behind (M : Min r S d k) (H : S.Side d X x y κ) (hw : S.WT (S.pv x))
    (h1 : S.Mk x) (h2 : S.Mk (S.lk y)) : S.lk x = S.pv (S.lk y) := by
  have hg := M.glued
  obtain ⟨hx, hl, hlx⟩ := H.x_mem
  obtain ⟨hy, hl', hly⟩ := H.y_mem
  have e : S.org x = S.org (S.lk y) := by rw [hg.org_lk hl', H.at_p]
  rcases M.marks_two h1 h2 e (fun e1 => hly (e1 ▸ hx)) with e1 | e1
  · have e2 : y = S.pv x := hg.lk_inj hl'.1 (hg.pvA hl.1) e1
    exact (hw.1.1.2 (e2 ▸ hl')).elim
  · rw [e1]
    exact hg.lk2 _ (hg.pvA hl'.2.1)

/-- **the case that the paper does not have**: `S - X` is a single triangle. Then every vertex of
`S` is a
vertex of `X` -/
theorem Side.names_all (M : Min r S d k) (H : S.Side d X x y .wall)
    (e : S.lk x = S.pv (S.lk y)) (hs : s ∈ S.A) : S.org s ∈ S.nms X := by
  classical
  have hg := M.glued
  obtain ⟨hx, hl, hlx⟩ := H.x_mem
  obtain ⟨hy, hl', hly⟩ := H.y_mem
  have hyA := hl'.2.1
  by_cases hsX : s ∈ X
  · exact mem_nms.2 ⟨s, hsX, rfl⟩
  have tR := TSet.compl hg H.ts
  have hyR : S.lk y ∈ S.A \ X := mem_sdiff.2 ⟨hyA, hly⟩
  have hcl : (S.res (S.A \ X)).Closed (S.tri (S.lk y)) := by
    refine ⟨(hg.tset_tri hyA).res (tR.tri_sub hyR), fun z hz hzl => ?_⟩
    exfalso
    obtain ⟨h1, h2, h3⟩ := (link_res tR.1).1 hzl
    rcases Reg.mem_tri.1 hz with e1 | e1 | e1
    · rw [e1, hg.lk2 _ hl'.1] at h3
      exact (mem_sdiff.1 h3).2 hy
    · exact H.gy.1.1.2 (e1 ▸ h2)
    · rw [e1, ← e, hg.lk2 _ hl.1] at h3
      exact (mem_sdiff.1 h3).2 hx
  have hall := (H.connR M).2 _ hcl ⟨_, Reg.mem_tri_self⟩
  have hs' : s ∈ S.tri (S.lk y) := by
    rw [hall]
    exact mem_sdiff.2 ⟨hs, hsX⟩
  rcases Reg.mem_tri.1 hs' with e1 | e1 | e1
  · refine mem_nms.2 ⟨x, hx, ?_⟩
    rw [e1, hg.org_lk hl', H.at_p]
  · refine mem_nms.2 ⟨y, hy, ?_⟩
    rw [e1]
    exact (hg.dst_lk hl').symm
  · refine mem_nms.2 ⟨S.nx x, H.ts.2 x hx, ?_⟩
    rw [e1, ← e, hg.org_lk hl]
    rfl

/-- **Lemma 8.3**: the smallest fragment is inner, if it is not a Z -/
theorem MinSide.is_inner (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0) :
    S.Inn X (S.org x) := by
  classical
  by_contra ho
  have hg := M.glued
  have H := h.side
  obtain ⟨q, hq, hd, w1, w2, _, h0⟩ := h.ends_outer M hκ ho
  have hx := H.x_mem
  have hy := H.y_mem
  have m1 := h.outer_mk_x M ho w1 (h.outer_U M hq hd h0 (H.ts.pv_mem hx.1) w1)
  have u2 := h.outer_U M hq hd h0 (H.ts.2 _ hy.1) w2
  cases κ with
  | jin c => simp at hκ
  | jout c =>
    have e := H.one_behind M w1 m1 (h.outer_mk_jout M w2 u2)
    obtain ⟨f0, _, ey⟩ := H.gy
    have hn : S.nb c ∈ S.A := f0.wt.2.2.2.1
    refine H.behind_x ?_
    unfold Jn
    rw [e, hg.tri_pv hy.2.1.2.1, ey, hg.lk2 _ (hg.pvA hn), hg.tri_pv hn]
    exact f0.jn
  | wall =>
    have e := H.one_behind M w1 m1 (h.outer_mk_wall M ho w2 u2)
    obtain ⟨ln, o, hP⟩ := M.ok
    have key : ∀ v ∈ S.names ln o, S.tot v < 1 → v = S.org q ∨ v = S.dst q := by
      intro v hv hl
      obtain ⟨z, hz, _, rfl⟩ := mem_names.1 hv
      have hn := H.names_all M e hz
      by_contra hc
      rw [not_or] at hc
      have hp : S.org z ≠ S.org x := by
        intro e1
        have := hP.mk_tot m1
        rw [e1] at hl
        linarith
      have h1 := h0 _ hn hp hc.1 hc.2
      have h2 := (M.net_convex H.ts hn ((hP.res_tot_le H.ts.1 _).trans_lt hl)).2.2
      omega
    obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3, ta, tb, tc⟩ :=
      hP.convex3 fun x y hx hy e _ => M.exact x y hx hy e
    rcases key a ha ta with e1 | e1 <;> rcases key b hb tb with e2 | e2 <;>
      rcases key c hc tc with e3 | e3
    · exact n1 (e1.trans e2.symm)
    · exact n1 (e1.trans e2.symm)
    · exact n2 (e1.trans e3.symm)
    · exact n3 (e2.trans e3.symm)
    · exact n3 (e2.trans e3.symm)
    · exact n2 (e1.trans e3.symm)
    · exact n1 (e1.trans e2.symm)
    · exact n1 (e1.trans e2.symm)

end Reg
end VertexGuards
