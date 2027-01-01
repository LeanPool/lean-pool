/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.NetCount
public import LeanPool.VertexGuards.Corners.Core.NetMir
public import LeanPool.VertexGuards.Corners.Core.NetInner

/-! # Charges: a convex vertex has a share in a charge of 2

This file proves Lemma 7.4 (`MinS.pay_cap`, `MinS.pay`) and the facts behind
Corollary 7.5: the sets of vertices that different convex vertices use are disjoint
(`Pay.disjoint`), and they contain neither an end of an exceptional wall, nor the center, nor an
exceptional
vertex.

**The picture of a trivial fragment.** `q : v → b` is its loaded wall and `z = apex q` its center,
a hub;
`nx q : b → z` and `pv q : z → v` are links. Behind `pv q` lies the plain triangle with the wall
`c = pv (lk (pv q)) : u → v`, behind `nx q` the one with the wall `nx (lk (nx q)) : b → u'`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' x y : D} {k : ℕ}
  {X : Finset D} {p v w : V} {j : ℕ} {A B : Finset V}

/-! `X` is the smallest fragment that is not trivial, in one of its two orientations (`MinS`). -/

/-! ## 1. Small facts -/

/-- two loaded walls with a common end are the same -/
theorem Min.pay_same (M : Min r S d k) {q q' : D} {u : V} (hq : q ∈ S.A) (h1 : 0 < S.dm q)
    (hq' : q' ∈ S.A) (h2 : 0 < S.dm q') (e1 : u = S.org q ∨ u = S.dst q)
    (e2 : u = S.org q' ∨ u = S.dst q') : q = q' := by
  have g := M.glued
  have w1 : S.Wall q := ⟨hq, g.dmW q hq h1⟩
  have w2 : S.Wall q' := ⟨hq', g.dmW q' hq' h2⟩
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact M.exact q q' w1 w2 (e1.symm.trans e2)
  · exact (M.wish_apart hq' h2 hq h1 (e2.symm.trans e1)).elim
  · exact (M.wish_apart hq h1 hq' h2 (e1.symm.trans e2)).elim
  · exact M.exact_dst w1 w2 (e1.symm.trans e2)

/-- the center of a trivial fragment is the apex of a plain triangle, so no loaded wall ends there
-/
theorem Min.pay_apex (M : Min r S d k) {q : D} (hq : q ∈ S.A) (hw : S.CapWish q) :
    1 ≤ S.v0 (S.apex q) ∧ S.Bare (S.apex q) := by
  have g := M.glued
  obtain ⟨l1, _⟩ := M.links_of_wall ⟨hq, g.dmW q hq hw.1⟩
  have h1 : 1 ≤ S.v0 (S.org (S.lk (S.nx q))) := v0_pos l1.2.1 hw.2.1.1
  have e : S.org (S.lk (S.nx q)) = S.apex q := g.org_lk l1
  rw [e] at h1
  exact ⟨h1, M.bare h1⟩

/-- if a link inside `X` is reflex at the vertex `org s`, this vertex is not convex in `X` -/
theorem Min.pay_tot (M : Min r S d k) (hX : S.TSet X) (hs : s ∈ X) (hl : S.lk s ∈ X)
    (hm : S.Mk s) : 1 ≤ (S.res X).tot (S.org s) := by
  have g := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hne : s ≠ S.nx (S.lk s) := fun e => hP.back_ne hm.1 e.symm
  have e2 : S.org (S.nx (S.lk s)) = S.org s := g.dst_lk hm.1
  have h1 : ({s, S.nx (S.lk s)} : Finset D) ⊆ (S.res X).outs (S.org s) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with e | e
    · rw [e]
      exact mem_outs.2 ⟨hs, rfl⟩
    · rw [Finset.mem_singleton.1 e]
      exact mem_outs.2 ⟨hX.2 _ hl, e2⟩
  have h2 : ∑ y ∈ ({s, S.nx (S.lk s)} : Finset D), S.ang y ≤
      ∑ y ∈ (S.res X).outs (S.org s), S.ang y :=
    Finset.sum_le_sum_of_subset_of_nonneg h1 fun y hy _ =>
      (hP.pos y (hX.1 (mem_outs.1 hy).1)).le
  rw [Finset.sum_pair hne] at h2
  rw [tot_outs]
  exact hm.2.trans h2

/-- the fan of the end `b` of the wall of a trivial fragment consists of a plain triangle and the
fragment: a
side that starts at `b` is the link `nx q` or a wall -/
theorem Min.pay_row (M : Min r S d k) {q : D} (hq : q ∈ S.A) (hw : S.CapWish q) (hs : s ∈ S.A)
    (e : S.org s = S.dst q) : s = S.nx q ∨ S.Wall s := by
  have g := M.glued
  have hqW : S.Wall q := ⟨hq, g.dmW q hq hw.1⟩
  obtain ⟨l1, _⟩ := M.links_of_wall hqW
  have hnA : S.nx q ∈ S.A := g.nxA q hq
  have hcW : S.Wall (S.nx (S.lk (S.nx q))) := hw.2.1.1.1
  have hco : S.org (S.nx (S.lk (S.nx q))) = S.org (S.nx q) := g.dst_lk l1
  obtain ⟨m, ρ, R⟩ := M.exists_row hnA
  obtain ⟨i, hi, ei⟩ := R.index hnA rfl
  obtain ⟨l, hl, el⟩ := R.index hs e
  obtain ⟨a, ha, ea⟩ := R.index hcW.1 hco
  have h1 : i = m - 1 := (R.wall_pv_iff hi).1 (by rw [ei, g.pv_nx hq]; exact hqW)
  have h2 : a = 0 := (R.wall_iff g ha).1 (by rw [ea]; exact hcW)
  have h3 : S.pv (ρ 0) = S.lk (S.nx q) := by rw [← h2, ea, g.pv_nx l1.2.1]
  have h4 : 0 + 1 < m := by
    by_contra hc
    have hm := R.pos
    have h5 : 0 = m - 1 := by omega
    have h6 : S.Wall (S.pv (ρ 0)) := (R.wall_pv_iff hm).2 h5
    rw [h3] at h6
    exact h6.2 (l1.symm g)
  have h5 : ρ (0 + 1) = S.nx q := by rw [R.succ h4, h3, g.lk2 _ l1.1]
  have h6 : i = 0 + 1 := R.index_inj hi h4 (ei.trans h5.symm)
  rcases Nat.eq_zero_or_pos l with h7 | h7
  · refine Or.inr ?_
    rw [← el]
    exact (R.wall_iff g hl).2 h7
  · refine Or.inl ?_
    have h8 : l = 0 + 1 := by omega
    rw [← el, h8, h5]

/-- a vertex in a set of Lemma 7.4 is `v`, or an end of the wall of a trivial fragment, or the
center of one -/
theorem Pay.mem_cases (h : S.Pay X v A) {u : V} (hu : u ∈ A) :
    u = v ∨ (∃ q ∈ X, S.CapWish q ∧ (u = S.org q ∨ u = S.dst q)) ∨
      ∃ q ∈ X, S.CapWish q ∧ u = S.apex q := by
  rcases h.who with ⟨h1, _⟩ | ⟨q, hq, hc, _, h1⟩ | ⟨q, hq, hc, h1, _⟩
  · exact Or.inl (h1 u hu)
  · exact Or.inr (Or.inl ⟨q, hq, hc, h1 u hu⟩)
  · rcases h1 u hu with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr ⟨q, hq, hc, e⟩)

/-! ## 2. The charges at a trivial fragment -/

/-- Lemma 7.4, if the convex vertex is the start of the wall `q` of a trivial fragment. The first
alternative stands for the cases (i) and (ii), the second one for case (iii) -/
theorem MinS.pay_cap (M : Min r S d k) (h : MinS r S d X p j) {q : D} (hq : q ∈ X)
    (hw : S.CapWish q) (hl : (S.res X).tot (S.org q) < 1) :
    (∃ A, S.Pay X (S.org q) A) ∨ S.Unc d X (S.org q) := by
  classical
  have g := M.glued
  have hX : S.TSet X := h.ts M
  obtain ⟨ln, o, hP⟩ := M.ok
  have hqA : q ∈ S.A := hX.1 hq
  have hqW : S.Wall q := ⟨hqA, g.dmW q hqA hw.1⟩
  obtain ⟨l1, l2⟩ := M.links_of_wall hqW
  obtain ⟨hzp, i1, i2⟩ := h.capWish_in M hq hw
  have hnX : S.nx q ∈ X := hX.2 q hq
  have hpX : S.pv q ∈ X := hX.pv_mem hq
  obtain ⟨n1, n2, n3⟩ := M.corners hqA
  have b1 : S.lk (S.lk (S.nx q)) = S.nx q := g.lk2 _ l1.1
  have b2 : S.lk (S.lk (S.pv q)) = S.pv q := g.lk2 _ l2.1
  -- the triangle of `q` is neither a junction nor plain
  have nj1 : ¬ S.Jn (S.nx q) := fun h1 => hqW.2 (h1 q (by rw [g.tri_nx hqA]; exact mem_tri_self))
  have nj2 : ¬ S.Jn (S.pv q) := fun h1 => hqW.2 (h1 q (by rw [g.tri_pv hqA]; exact mem_tri_self))
  have nwt : ¬ S.HasWT (S.pv q) := by
    rintro ⟨c, hc, hcw⟩
    rw [g.tri_pv hqA] at hc
    have h1 : S.dm q = 0 := hcw.dm g (g.mem_tri_symm hqA hc)
    have h2 := hw.1
    omega
  -- the plain triangle behind `pv q`
  obtain ⟨c, hc⟩ : ∃ c, c = S.pv (S.lk (S.pv q)) := ⟨_, rfl⟩
  have hcw : S.WT c := by
    rw [hc]
    exact hw.2.2
  have hcA : c ∈ S.A := hcw.1.1.1
  have c1 : S.nx c = S.lk (S.pv q) := by rw [hc, g.nx_pv l2.2.1]
  have c2 : S.ob c = S.pv q := by
    change S.lk (S.nx c) = S.pv q
    rw [c1, b2]
  have c3 : S.dst c = S.org q := by
    change S.org (S.nx c) = S.org q
    rw [c1, g.org_lk l2, g.dst_pv hqA]
  have hcX : c ∈ X := by
    rw [hc]
    exact hX.pv_mem i1
  have hcd : d ∉ S.tri c := fun h1 => h.nd (hX.tri_sub hcX h1)
  -- `pv q` is reflex at the center `z`
  have m1 : S.Mk (S.pv q) := by
    rcases mk_cases hP l2 with ⟨f, _⟩ | ⟨m, _⟩ | ⟨_, m, _⟩
    · exfalso
      have f' : S.Flp (S.nx c) := by
        rw [c1]
        exact ⟨l2.symm g, f.2.2, by rw [b2]; exact f.2.1⟩
      have h1 := (M.T1 hcw hcd nx_mem_tri f').1
      rw [c1, b2] at h1
      exact nj2 h1
    · exact m
    · exfalso
      have h1 := M.pay_tot hX i1 (by rw [b2]; exact hpX) m
      rw [g.org_lk l2, g.dst_pv hqA] at h1
      exact absurd h1 (not_le.2 hl)
  -- `nx q` is reflex at one of its ends
  have m2 : (S.Mk (S.nx q) ∧ ¬ S.Mk (S.lk (S.nx q))) ∨
      (¬ S.Mk (S.nx q) ∧ S.Mk (S.lk (S.nx q))) := by
    rcases mk_cases hP l1 with ⟨f, _⟩ | ⟨m, n, _⟩ | ⟨n, m, _⟩
    · exfalso
      have f' : S.Flp (S.lk (S.nx q)) := ⟨l1.symm g, f.2.2, by rw [b1]; exact f.2.1⟩
      have hd' : d ∉ S.tri (S.nx (S.lk (S.nx q))) := fun h1 =>
        h.nd (hX.tri_sub (hX.2 _ i2) h1)
      have hm : S.lk (S.nx q) ∈ S.tri (S.nx (S.lk (S.nx q))) := by
        rw [g.tri_nx l1.2.1]
        exact mem_tri_self
      have h1 := (M.T1 hw.2.1 hd' hm f').1
      rw [b1] at h1
      exact nj1 h1
    · exact Or.inl ⟨m, n⟩
    · exact Or.inr ⟨n, m⟩
  -- vertices and charges
  have hvN : S.org q ∈ S.nms X := mem_nms.2 ⟨q, hq, rfl⟩
  have hbN : S.dst q ∈ S.nms X := mem_nms.2 ⟨S.nx q, hnX, rfl⟩
  have hzN : S.apex q ∈ S.nms X := mem_nms.2 ⟨S.pv q, hpX, rfl⟩
  have hvp : S.org q ≠ p := fun e => Nat.ne_of_gt hw.1 (h.bare M q hqA (Or.inl e))
  have hbp : S.dst q ≠ p := fun e => Nat.ne_of_gt hw.1 (h.bare M q hqA (Or.inr e))
  have cv : (S.res X).cop (S.org q) = 1 := h.cop_one M (mem_nms.1 hvN) hvp
  have cb : (S.res X).cop (S.dst q) = 1 := h.cop_one M (mem_nms.1 hbN) hbp
  have cz : (S.res X).cop (S.apex q) = 1 := h.cop_one M (mem_nms.1 hzN) hzp
  obtain ⟨ev, eb⟩ := M.E_eq hX hq hw.1
  have nv : S.net X (S.org q) = 1 := by
    have h1 := (M.net_convex hX hvN hl).1
    omega
  rcases m2 with ⟨m2, m3⟩ | ⟨m2, m3⟩
  · -- `nx q` is reflex at `b`
    by_cases hs : ∀ s, S.Mk s → S.org s = S.apex q → s = S.pv q
    · -- `pv q` is the only link that is reflex at `z`
      have uz : S.U X (S.apex q) ≤ 1 := by
        have key : ∀ y, (S.HasWT y ∧ S.lk y ∈ X ∧ ((S.Mk y ∧ S.org y = S.apex q) ∨
            (S.Mk (S.lk y) ∧ S.dst y = S.apex q))) → y ∈ S.A → y = S.lk (S.pv q) := by
          rintro y ⟨h1, _, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ hy
          · rw [hs y h2 h3] at h1
            exact (nwt h1).elim
          · have h4 : S.org (S.lk y) = S.apex q := by
              rw [g.org_lk ((g.link_lk hy).1 h2.1)]
              exact h3
            rw [← hs _ h2 h4, g.lk2 y hy]
        unfold U
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
        exact (key a a2 (hX.1 a1)).trans (key b b2 (hX.1 b1)).symm
      have ez : S.E X (S.apex q) = 0 := by
        unfold E
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
        rintro y hy ⟨h1, h2⟩
        exact Nat.ne_of_gt h1 ((M.pay_apex hqA hw).2 y (hX.1 hy) h2)
      have nz : 1 ≤ S.net X (S.apex q) := by
        have e : S.net X (S.apex q) = 2 * ((S.res X).cop (S.apex q) : ℤ) - S.U X (S.apex q) -
          S.E X (S.apex q) + S.Db X (S.apex q) := rfl
        omega
      refine Or.inl ⟨{S.org q, S.apex q}, ?_, Finset.mem_insert_self _ _, ?_,
        Or.inr (Or.inr ⟨q, hq, hw, ?_, Or.inl ⟨rfl, m1, hs⟩⟩)⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with e | e
        · rw [e]
          exact hvN
        · rw [Finset.mem_singleton.1 e]
          exact hzN
      · rw [Finset.sum_pair (show S.org q ≠ S.apex q from n3.symm)]
        omega
      · intro u hu
        rcases Finset.mem_insert.1 hu with e | e
        · exact Or.inl e
        · exact Or.inr (Finset.mem_singleton.1 e)
    · -- another link is reflex at `z`: the plain triangle with the wall `c` is reflex
      push Not at hs
      obtain ⟨s, h1, h2, h3⟩ := hs
      have h4 : S.pv q = S.rot s ∨ s = S.rot (S.pv q) := M.marks_two h1 m1 h2 h3
      rcases h4 with h4 | h4
      · have hsA : s ∈ S.A := h1.1.1
        have h5 : S.nx c = S.pv s := by
          rw [c1, h4]
          exact g.lk2 _ (g.pvA hsA)
        have h6 : S.pv c = s := by
          change S.nx (S.nx c) = s
          rw [h5, g.nx_pv hsA]
        rcases M.two_marks hcw hcd (by rw [h6]; exact h1) (by rw [c2]; exact m1) with
          f | f | ⟨_, f, _⟩
        · refine Or.inr ⟨c, hcX, f, ?_, ?_, ?_, c3⟩
          · rw [c2]
            exact hpX
          · rw [c2, g.nx_pv hqA]
            exact hqW
          · rw [c2, g.nx_pv hqA]
            exact hw.1
        · have h7 := f.jn
          rw [mir_nb g hcA, c2, mir_jn g (g.pvA hqA)] at h7
          exact (nj2 h7).elim
        · rw [c2] at f
          exact (nj2 f).elim
      · have h5 : s = S.lk (S.nx q) := by
          rw [h4]
          change S.lk (S.pv (S.pv q)) = S.lk (S.nx q)
          rw [g.pv_pv hqA]
        rw [h5] at h1
        exact (m3 h1).elim
  · -- `nx q` is reflex at `z`, so no link is reflex at `b`
    have ub : S.U X (S.dst q) = 0 := by
      have key : ∀ s, S.Mk s → S.org s = S.dst q → False := by
        intro s h1 h2
        rcases M.pay_row hqA hw h1.1.1 h2 with e | e
        · exact m2 (e ▸ h1)
        · exact e.2 h1.1
      unfold U
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      rintro y hy ⟨_, _, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact key y h2 h3
      · refine key _ h2 ?_
        rw [g.org_lk ((g.link_lk (hX.1 hy)).1 h2.1)]
        exact h3
    have nb : 1 ≤ S.net X (S.dst q) := by
      have e : S.net X (S.dst q) = 2 * ((S.res X).cop (S.dst q) : ℤ) - S.U X (S.dst q) -
        S.E X (S.dst q) + S.Db X (S.dst q) := rfl
      omega
    refine Or.inl ⟨{S.org q, S.dst q}, ?_, Finset.mem_insert_self _ _, ?_,
      Or.inr (Or.inl ⟨q, hq, hw, Or.inl rfl, ?_⟩)⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with e | e
      · rw [e]
        exact hvN
      · rw [Finset.mem_singleton.1 e]
        exact hbN
    · rw [Finset.sum_pair n1]
      omega
    · intro u hu
      rcases Finset.mem_insert.1 hu with e | e
      · exact Or.inl e
      · exact Or.inr (Finset.mem_singleton.1 e)

/-- **Lemma 7.4 for every convex vertex `v` other than the center**: `v` has a share in a charge of
2, or it is an end of an exceptional wall, or it is an end of the wall of a reflex pair that is
not counted,
in one of the two orientations -/
theorem MinS.pay (M : Min r S d k) (h : MinS r S d X p j) (hv : v ∈ S.nms X) (hp : v ≠ p)
    (hl : (S.res X).tot v < 1) :
    (∃ A, S.Pay X v A) ∨ (∃ q ∈ X, S.FreeWish q ∧ (S.org q = v ∨ S.dst q = v)) ∨ S.Unc d X v ∨
      S.mir.Unc d X v := by
  classical
  have g := M.glued
  have hX : S.TSet X := h.ts M
  by_cases hc : ∀ q ∈ X, 0 < S.dm q → S.org q ≠ v ∧ S.dst q ≠ v
  · have cv : (S.res X).cop v = 1 := h.cop_one M (mem_nms.1 hv) hp
    have h1 := (M.net_convex hX hv hl).1
    have h2 : S.E X v = 0 := by
      unfold E
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      rintro y hy ⟨h3, h4⟩
      obtain ⟨h5, h6⟩ := hc y hy h3
      exact h4.elim h5 h6
    refine Or.inl ⟨{v}, ?_, Finset.mem_singleton_self v, ?_,
      Or.inl ⟨fun u hu => Finset.mem_singleton.1 hu, hc⟩⟩
    · intro u hu
      rw [Finset.mem_singleton.1 hu]
      exact hv
    · rw [Finset.sum_singleton]
      omega
  · push Not at hc
    obtain ⟨q, hq, hw, hc⟩ := hc
    have e : S.org q = v ∨ S.dst q = v := by
      by_cases h1 : S.org q = v
      · exact Or.inl h1
      · exact Or.inr (hc h1)
    by_cases hf : S.CapWish q
    · rcases e with e | e
      · rw [← e] at hl ⊢
        rcases h.pay_cap M hq hf hl with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h1))
      · have hqA : q ∈ S.A := hX.1 hq
        have e1 : S.mir.org q = v := (mir_org g hqA).trans e
        have hl' : (S.mir.res X).tot (S.mir.org q) < 1 := by
          rw [e1, ← mir_res, mir_tot (g.res hX)]
          exact hl
        have h1 := (mir_minS.2 h).pay_cap M.mir hq ((mir_capWish M hqA).2 hf) hl'
        rw [e1] at h1
        rcases h1 with ⟨A, h1⟩ | h1
        · exact Or.inl ⟨A, (mir_pay M hX).1 h1⟩
        · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inl ⟨q, hq, ⟨hw, hf⟩, e⟩)

/-! ## 3. Nothing is used twice -/

/-- **Nothing is used twice** (Corollary 7.5): the sets of two different convex vertices are
disjoint, unless the two vertices are the ends of one loaded wall. If a hub is used, a link inside
`X` is
reflex there, so the hub is not convex -/
theorem Pay.disjoint (M : Min r S d k) (h : MinS r S d X p j) (h1 : S.Pay X v A) (h2 : S.Pay X w B)
    (hvw : v ≠ w) (lv : (S.res X).tot v < 1) (lw : (S.res X).tot w < 1)
    (hq : ∀ q ∈ X, 0 < S.dm q → ¬ (S.org q = v ∧ S.dst q = w) ∧ ¬ (S.org q = w ∧ S.dst q = v)) :
    Disjoint A B := by
  have g := M.glued
  have hX : S.TSet X := h.ts M
  -- a hub at which a link of the trivial fragment is reflex is not convex
  have conv : ∀ q ∈ X, S.CapWish q → S.Mk (S.pv q) ∨ S.Mk (S.lk (S.nx q)) →
      ¬ (S.res X).tot (S.apex q) < 1 := by
    intro q hqX hc hm
    have hqA : q ∈ S.A := hX.1 hqX
    obtain ⟨l1, _⟩ := M.links_of_wall ⟨hqA, g.dmW q hqA hc.1⟩
    obtain ⟨_, i1, i2⟩ := h.capWish_in M hqX hc
    rcases hm with hm | hm
    · have h3 : 1 ≤ (S.res X).tot (S.apex q) := M.pay_tot hX (hX.pv_mem hqX) i1 hm
      exact not_lt.2 h3
    · have h3 := M.pay_tot hX i2 (by rw [g.lk2 _ l1.1]; exact hX.2 q hqX) hm
      rw [g.org_lk l1] at h3
      exact not_lt.2 h3
  -- `v` and `w` are not the ends of one loaded wall
  have two : ∀ q ∈ X, 0 < S.dm q → ∀ q' ∈ X, 0 < S.dm q' → (S.org q = v ∨ S.dst q = v) →
      (S.org q' = w ∨ S.dst q' = w) → ∀ u, (u = S.org q ∨ u = S.dst q) →
      (u = S.org q' ∨ u = S.dst q') → False := by
    intro q hqX h3 q' hqX' h4 e1 e2 u e3 e4
    have h5 : q = q' := M.pay_same (hX.1 hqX) h3 (hX.1 hqX') h4 e3 e4
    rw [← h5] at e2
    obtain ⟨h6, h7⟩ := hq q hqX h3
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact hvw (e1.symm.trans e2)
    · exact h6 ⟨e1, e2⟩
    · exact h7 ⟨e2, e1⟩
    · exact hvw (e1.symm.trans e2)
  -- no loaded wall ends at the center of a trivial fragment
  have opp : ∀ q ∈ X, S.CapWish q → ∀ q' ∈ X, 0 < S.dm q' → ∀ u, u = S.apex q →
      (u = S.org q' ∨ u = S.dst q') → False := by
    intro q hqX hc q' hqX' h4 u e1 e2
    rw [e1] at e2
    exact Nat.ne_of_gt h4 ((M.pay_apex (hX.1 hqX) hc).2 q' (hX.1 hqX') (e2.imp Eq.symm Eq.symm))
  -- the triangle behind `nx q'` is plain, so it is not the trivial fragment with the wall `q`
  have turn : ∀ q ∈ X, S.CapWish q → ∀ q' ∈ X, S.CapWish q' → S.lk (S.nx q') ≠ S.pv q := by
    intro q hqX hc q' _ hc' e
    have h3 := hc'.2.1
    rw [e, g.nx_pv (hX.1 hqX)] at h3
    exact Nat.ne_of_gt hc.1 h3.1.2
  rw [Finset.disjoint_left]
  intro u hA hB
  rcases h1.who with ⟨a1, a2⟩ | ⟨q, hqX, hc, a2, a1⟩ | ⟨q, hqX, hc, a1, a2⟩ <;>
    rcases h2.who with ⟨b1, b2⟩ | ⟨q', hqX', hc', b2, b1⟩ | ⟨q', hqX', hc', b1, b2⟩
  · exact hvw ((a1 u hA).symm.trans (b1 u hB))
  · obtain ⟨n1, n2⟩ := a2 q' hqX' hc'.1
    rcases b1 u hB with e | e
    · exact n1 (e.symm.trans (a1 u hA))
    · exact n2 (e.symm.trans (a1 u hA))
  · rcases b1 u hB with e | e
    · exact hvw ((a1 u hA).symm.trans e)
    · refine conv q' hqX' hc' (b2.imp (fun h => h.2.1) fun h => h.2.1) ?_
      rw [← e, a1 u hA]
      exact lv
  · obtain ⟨n1, n2⟩ := b2 q hqX hc.1
    rcases a1 u hA with e | e
    · exact n1 (e.symm.trans (b1 u hB))
    · exact n2 (e.symm.trans (b1 u hB))
  · exact two q hqX hc.1 q' hqX' hc'.1 a2 b2 u (a1 u hA) (b1 u hB)
  · have b3 : S.org q' = w ∨ S.dst q' = w := b2.imp (fun h => h.1) fun h => h.1
    rcases b1 u hB with e | e
    · exact two q hqX hc.1 q' hqX' hc'.1 a2 b3 u (a1 u hA)
        (b3.imp (fun h => e.trans h.symm) fun h => e.trans h.symm)
    · exact opp q' hqX' hc' q hqX hc.1 u e (a1 u hA)
  · rcases a1 u hA with e | e
    · exact hvw (e.symm.trans (b1 u hB))
    · refine conv q hqX hc (a2.imp (fun h => h.2.1) fun h => h.2.1) ?_
      rw [← e, b1 u hB]
      exact lw
  · have a3 : S.org q = v ∨ S.dst q = v := a2.imp (fun h => h.1) fun h => h.1
    rcases a1 u hA with e | e
    · exact two q hqX hc.1 q' hqX' hc'.1 a3 b2 u
        (a3.imp (fun h => e.trans h.symm) fun h => e.trans h.symm) (b1 u hB)
    · exact opp q hqX hc q' hqX' hc'.1 u e (b1 u hB)
  · rcases a1 u hA with e | e
    · rcases b1 u hB with e' | e'
      · exact hvw (e.symm.trans e')
      · refine conv q' hqX' hc' (b2.imp (fun h => h.2.1) fun h => h.2.1) ?_
        rw [← e', e]
        exact lv
    · rcases b1 u hB with e' | e'
      · refine conv q hqX hc (a2.imp (fun h => h.2.1) fun h => h.2.1) ?_
        rw [← e, e']
        exact lw
      · -- The only link reflex at the shared center belongs to both fragments.
        have hqA : q ∈ S.A := hX.1 hqX
        have hqA' : q' ∈ S.A := hX.1 hqX'
        obtain ⟨l1, _⟩ := M.links_of_wall ⟨hqA, g.dmW q hqA hc.1⟩
        obtain ⟨l1', _⟩ := M.links_of_wall ⟨hqA', g.dmW q' hqA' hc'.1⟩
        have ez : S.apex q' = S.apex q := e'.symm.trans e
        have o1 : S.org (S.lk (S.nx q)) = S.apex q := g.org_lk l1
        have o1' : S.org (S.lk (S.nx q')) = S.apex q' := g.org_lk l1'
        rcases a2 with ⟨e1, m1, k1⟩ | ⟨e1, m1, k1⟩ <;> rcases b2 with ⟨e2, m2, k2⟩ | ⟨e2, m2, k2⟩
        · have h3 : S.pv q' = S.pv q := k1 _ m2 ez
          have h4 : q' = q := by rw [← g.nx_pv hqA', h3, g.nx_pv hqA]
          rw [h4] at e2
          exact hvw (e1.symm.trans e2)
        · exact turn q hqX hc q' hqX' hc' (k1 _ m2 (o1'.trans ez))
        · exact turn q' hqX' hc' q hqX hc (k2 _ m1 (o1.trans ez.symm))
        · have h3 : S.lk (S.nx q') = S.lk (S.nx q) := k1 _ m2 (o1'.trans ez)
          have h4 : q' = q := g.nx_inj hqA' hqA (g.lk_inj l1'.1 l1.1 h3)
          rw [h4] at e2
          exact hvw (e1.symm.trans e2)

/-- the set of a convex vertex contains no end of an exceptional wall -/
theorem Pay.not_free (M : Min r S d k) (hX : S.TSet X) (h : S.Pay X v A) {q : D} (hq : q ∈ X)
    (hw : S.FreeWish q) : S.org q ∉ A ∧ S.dst q ∉ A := by
  have hqA : q ∈ S.A := hX.1 hq
  have key : ∀ u ∈ A, (u = S.org q ∨ u = S.dst q) → False := by
    intro u hu e
    rcases h.who with ⟨h1, h2⟩ | ⟨q', hq', hc, _, h1⟩ | ⟨q', hq', hc, h1, h2⟩
    · obtain ⟨h3, h4⟩ := h2 q hq hw.1
      rw [h1 u hu] at e
      exact e.elim (fun e => h3 e.symm) fun e => h4 e.symm
    · have h3 : q = q' := M.pay_same hqA hw.1 (hX.1 hq') hc.1 e (h1 u hu)
      rw [h3] at hw
      exact hw.2 hc
    · rcases h1 u hu with h3 | h3
      · have h4 : u = S.org q' ∨ u = S.dst q' :=
          h2.imp (fun h => h3.trans h.1.symm) fun h => h3.trans h.1.symm
        have h5 : q = q' := M.pay_same hqA hw.1 (hX.1 hq') hc.1 e h4
        rw [h5] at hw
        exact hw.2 hc
      · rw [h3] at e
        exact Nat.ne_of_gt hw.1
          ((M.pay_apex (hX.1 hq') hc).2 q hqA (e.imp Eq.symm Eq.symm))
  exact ⟨fun h1 => key _ h1 (Or.inl rfl), fun h1 => key _ h1 (Or.inr rfl)⟩

/-- it does not contain the center -/
theorem Pay.not_p (M : Min r S d k) (h : MinS r S d X p j) (hp : v ≠ p) (h1 : S.Pay X v A) :
    p ∉ A := by
  intro hu
  rcases h1.mem_cases hu with e | ⟨q, hq, hc, e⟩ | ⟨q, hq, hc, e⟩
  · exact hp e.symm
  · exact Nat.ne_of_gt hc.1 (h.bare M q ((h.ts M).1 hq) (e.imp Eq.symm Eq.symm))
  · exact (h.capWish_in M hq hc).1 e.symm

/-- it contains no other vertex that is an exceptional vertex -/
theorem Pay.not_idle (M : Min r S d k) (hX : S.TSet X) (h : S.Pay X v A) (hw : S.Idle w)
    (hvw : w ≠ v) : w ∉ A := by
  intro hu
  rcases h.mem_cases hu with e | ⟨q, hq, hc, e⟩ | ⟨q, hq, hc, e⟩
  · exact hvw e
  · exact Nat.ne_of_gt hc.1 (hw.2 q (hX.1 hq) (e.imp Eq.symm Eq.symm))
  · have h1 := (M.pay_apex (hX.1 hq) hc).1
    have h2 := hw.1
    rw [← e] at h1
    omega

end Reg
end VertexGuards
