/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidFA
public import LeanPool.VertexGuards.Corners.Core.RigidLink

/-! # Rigid fragments: the exception is a vertex, the two cases

The last steps in the proof of Lemma 9.7: `MinS.idle_doubled_of` for reflex pairs only, and
`MinS.idle_flip_of` for one flippable pair. That it is the only critical pair is a hypothesis here
(`ho`); it
is proved in `RigidIdle`.

The count for reflex pairs is arranged a little differently from the paper. `F` is the set of the
links that
are reflex at `y₀` and belong to the reflex pairs in `X`, one for each pair, counted or not. By
`Min.idle_two`, `U + |F| ≤ 2`, so the charge of `y₀` is at least `|F|`. The other vertices besides
`p` have
together at least 2 (`MinS.rest_two`), the whole sum is `2 + r(X)`, and `r(X) ≤ |F|`. So all pairs
are
counted, and the charge of `y₀` is `|F|`. The paper counts with the number of all critical pairs
instead. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' s x y w : D} {k : ℕ}
  {X : Finset D} {p v u : V}

/-! ## 1. The critical pairs with the target `y₀` -/

theorem MinS.idle_no_free (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hv : v ∈ S.nms X) (ht : S.Idle v) : ∀ q ∈ X, ¬ S.FreeWish q := by
  obtain ⟨w, hw, rfl⟩ := mem_nms.1 hv
  exact fun q hq h1 => (h.free_unique M rfl hi).2.1 q hq h1 w hw (h.idle_ne M ht) ht

/-- if there is an exceptional vertex in `X`, it is the target of every critical pair in `X` -/
theorem MinS.idle_same (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hv : v ∈ S.nms X) (ht : S.Idle v) (hc : c ∈ X) (f : S.FFlag d c ∨ S.DFlag d c) :
    S.target c = v := by
  rcases h.flag_item M hi f hc with h1 | ⟨_, h2, h3⟩
  · have hJ := (h.inner_nb M hi hc (M.flag_jn f).1).1
    obtain ⟨w, hw, rfl⟩ := mem_nms.1 hv
    exact (h.free_unique M rfl hi).2.2 _ ((h.ts M).pv_mem hJ) w hw (h.idle_ne M h1)
      (h.idle_ne M ht) h1 ht
  · exact (h.idle_no_free M hi hv ht _ h2 h3).elim

theorem MinS.idle_same' (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hv : v ∈ S.nms X) (ht : S.Idle v) (hc : c ∈ X) (f : S.mir.FFlag d c ∨ S.mir.DFlag d c) :
    S.mir.target c = v := by
  have hX := h.ts M
  refine MinS.idle_same M.mir (mir_minS.2 h) ((mir_inn M.glued hX).2 hi) ?_ ((mir_idle M v).2 ht)
    hc f
  rwa [mir_nms M.glued hX]

/-- the link `y₀ z` of a reflex pair is reflex at `y₀`, lies inside `X`, and lies between two
junctions;
Lemma 9.4 -/
theorem MinS.idle_link (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
    (ht : S.Idle (S.target c)) (f : S.DFlag d c) :
    S.JMk X (S.target c) (S.lk (S.nx (S.nb c))) := by
  have hg := M.glued
  have hb : S.nb c ∈ S.A := f.wt.nbA
  have l : S.Link (S.nx (S.nb c)) := f.jn _ Reg.nx_mem_tri
  obtain ⟨h1, h2⟩ := h.behind_mem M hi hc f (h.idle_ne M ht)
  refine ⟨⟨h2, by rwa [hg.lk2 _ l.1], h.link_marked M hi hc f h2, ?_⟩, M.behind (Or.inl f), ?_⟩
  · rw [hg.org_lk l]
    rfl
  · rw [hg.lk2 _ l.1]
    unfold Jn
    rw [hg.tri_nx hb]
    exact f.jn

theorem MinS.idle_link' (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
    (ht : S.Idle (S.mir.target c)) (f : S.mir.DFlag d c) :
    S.JMk X (S.mir.target c) (S.pv (S.ob c)) := by
  have hg := M.glued
  have hX := h.ts M
  have hcA := hX.1 hc
  obtain ⟨hw, _, _, _, hj, _⟩ := M.mir_dflag f
  have hb : S.ob c ∈ S.A := hw.2.1.2.1
  have l : S.Link (S.pv (S.ob c)) := hj _ Reg.pv_mem_tri
  have k1 := MinS.idle_link M.mir (mir_minS.2 h) ((mir_inn hg hX).2 hi) hc ((mir_idle M _).2 ht) f
  rw [mir_nb hg hcA, mir_nx hg hb] at k1
  obtain ⟨⟨a1, a2, a3, _⟩, a5, a6⟩ := k1
  rw [mir_lk] at a1 a2 a3 a5 a6
  rw [hg.lk2 _ l.1] at a2 a6
  rw [mir_mk_lk hg l] at a3
  rw [mir_jn hg l.2.1] at a5
  rw [mir_jn hg l.1] at a6
  refine ⟨⟨a2, a1, a3, ?_⟩, a6, a5⟩
  change _ = S.mir.org (S.mir.pv (S.mir.nb c))
  rw [mir_nb hg hcA, mir_org_pv hg hb]

/-- a reflex pair of `S` and one of the mirror image do not have the same link `y₀ z`: three links
would be
reflex at `z` -/
theorem Min.idle_cross (M : Min r S d k) (f : S.DFlag d c) (f' : S.mir.DFlag d c')
    (e : S.lk (S.nx (S.nb c)) = S.pv (S.ob c')) : False := by
  have hg := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨hw', _, m1, _, hj', hd'⟩ := M.mir_dflag f'
  have hw := f.wt
  have hcA : c ∈ S.A := hw.1.1.1
  have hcA' : c' ∈ S.A := hw'.1.1.1
  have hb : S.nb c ∈ S.A := hw.nbA
  have hb' : S.ob c' ∈ S.A := hw'.2.1.2.1
  have l : S.Link (S.nx (S.nb c)) := f.jn _ Reg.nx_mem_tri
  have l' : S.Link (S.pv (S.ob c')) := hj' _ Reg.pv_mem_tri
  have o1 : S.org (S.pv c) = S.org (S.ob c) := by
    change _ = S.org (S.lk (S.nx c))
    rw [hg.org_lk hw.2.1]
    rfl
  have o2 : S.org (S.pv c) = S.org (S.ob c') := by
    rw [← hw.org_nx_nb M, ← hg.dst_lk l, e, hg.dst_pv hb']
  refine M.marks_three f.m1 f.m2 m1 o1 o2 ?_ ?_ ?_
  · intro h1
    refine hP.lk_not_mem_tri' hcA Reg.nx_mem_tri hw.2.1 ?_
    rw [← h1]
    exact Reg.pv_mem_tri
  · intro h1
    refine hj'.no_wall (q := c) ?_ hw.1.1
    rw [← h1, hg.tri_pv hcA]
    exact Reg.mem_tri_self
  · intro h1
    have h2 : c = c' := hg.nx_inj hcA hcA' (hg.lk_inj hw.2.1.1 hw'.2.1.1 h1)
    subst h2
    exact f.free ⟨hj', hd'⟩

open Classical in
/-- the links `y₀ z` of all reflex pairs in `X`, one for each pair -/
theorem MinS.idle_marks (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hv : v ∈ S.nms X) (ht : S.Idle v) :
    ∃ F : Finset D, (∀ s ∈ F, S.JMk X v s) ∧
      F.card = (X.filter fun c => S.DFlag d c).card + (X.filter fun c => S.mir.DFlag d c).card := by
  have hg := M.glued
  have hX := h.ts M
  have pvi : ∀ a ∈ S.A, ∀ b ∈ S.A, S.pv a = S.pv b → a = b := by
    intro a ha b hb e
    rw [← hg.nx_pv ha, e, hg.nx_pv hb]
  refine ⟨(X.filter fun c => S.DFlag d c).image (fun c => S.lk (S.nx (S.nb c))) ∪
    (X.filter fun c => S.mir.DFlag d c).image fun c => S.pv (S.ob c), ?_, ?_⟩
  · intro s hs
    rcases mem_union.1 hs with h1 | h1
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 h1
      obtain ⟨hc, f⟩ := mem_filter.1 hc
      have e := h.idle_same M hi hv ht hc (Or.inr f)
      have := h.idle_link M hi hc (by rwa [e]) f
      rwa [e] at this
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 h1
      obtain ⟨hc, f⟩ := mem_filter.1 hc
      have e := h.idle_same' M hi hv ht hc (Or.inr f)
      have := h.idle_link' M hi hc (by rwa [e]) f
      rwa [e] at this
  · rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
    · intro a ha b hb e
      obtain ⟨a1, a2⟩ := mem_filter.1 ha
      obtain ⟨b1, b2⟩ := mem_filter.1 hb
      have wa := (M.mir_dflag a2).1
      have wb := (M.mir_dflag b2).1
      have e1 : S.ob a = S.ob b := pvi _ wa.2.1.2.1 _ wb.2.1.2.1 e
      exact hg.nx_inj wa.1.1.1 wb.1.1.1 (hg.lk_inj wa.2.1.1 wb.2.1.1 e1)
    · intro a ha b hb e
      obtain ⟨a1, a2⟩ := mem_filter.1 ha
      obtain ⟨b1, b2⟩ := mem_filter.1 hb
      have na := a2.wt.nbA
      have nb := b2.wt.nbA
      have e1 : S.nb a = S.nb b := hg.nx_inj na nb (hg.lk_inj (hg.nxA _ na) (hg.nxA _ nb) e)
      exact pvi _ a2.wt.1.1.1 _ b2.wt.1.1.1 (hg.lk_inj a2.wt.2.2.1 b2.wt.2.2.1 e1)
    · rw [disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
      obtain ⟨b, hb, e⟩ := mem_image.1 h2
      exact M.idle_cross (mem_filter.1 ha).2 (mem_filter.1 hb).2 e.symm

/-! ## 2. Reflex pairs only -/

/-- **Lemma 9.7 for reflex pairs**: if there is a reflex pair in `X` with an exceptional
target, and no flippable pair, then `X` is rigid -/
theorem MinS.idle_doubled_of (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hc : c ∈ X) (ht : S.Idle (S.target c)) (f : S.DFlag d c) (hn : S.NoFF d X) :
    S.IsRigid X p := by
  classical
  have hg := M.glued
  have hX := h.ts M
  have hJ := (h.inner_nb M hi hc f.wt).1
  have hv : S.target c ∈ S.nms X := mem_nms.2 ⟨_, hX.pv_mem hJ, rfl⟩
  have hp := h.idle_ne M ht
  obtain ⟨F, hF, cF⟩ := h.idle_marks M hi hv ht
  have hcD : c ∈ X.filter fun c => S.DFlag d c := mem_filter.2 ⟨hc, f⟩
  have hF1 : 1 ≤ F.card := by
    have := card_pos.2 ⟨c, hcD⟩
    omega
  obtain ⟨s, hs⟩ := card_pos.1 hF1
  have hU := M.idle_two hX hF ⟨s, hs⟩
  have hnet := h.idle_net M hv hp ht
  -- `y₀` is not convex
  have hcv : ¬ (S.res X).tot (S.target c) < 1 := by
    obtain ⟨⟨a1, a2, a3, a4⟩, _⟩ := hF s hs
    rw [← a4]
    exact M.idle_tot hX a1 a2 a3
  -- the sums
  have ph : S.phi X = 0 := by
    have e1 : S.cntF d X = ∅ := filter_eq_empty_iff.2 fun c hc k => (hn c hc).1 k.1
    have e2 : S.mir.cntF d X = ∅ := filter_eq_empty_iff.2 fun c hc k => (hn c hc).2 k.1
    rw [M.phi_eq hX h.nd, e1, e2]
    rfl
  have s1 : S.cntD d X ⊆ X.filter fun c => S.DFlag d c := fun a ha =>
    mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.1⟩
  have s2 : S.mir.cntD d X ⊆ X.filter fun c => S.mir.DFlag d c := fun a ha =>
    mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.1⟩
  have c1 := card_le_card s1
  have c2 := card_le_card s2
  have hD := M.DD_eq hX h.nd
  have r1 := h.rest_sum M hi hv hp
  have r2 := h.rest_two M hi hcv
  rw [ph] at r1
  push_cast at r1
  -- so all reflex pairs are counted, and the charge of `y₀` is their number
  have q1 : S.cntD d X = X.filter fun c => S.DFlag d c := eq_of_subset_of_card_le s1 (by omega)
  have q2 : S.mir.cntD d X = X.filter fun c => S.mir.DFlag d c :=
    eq_of_subset_of_card_le s2 (by omega)
  have hnv : S.net X (S.target c) = F.card := by omega
  refine h.idle_finish M hi ht hcv (fun v => ⟨?_, ?_⟩) (by omega) fun x hx e => ?_
  · rintro ⟨q, hq, g, _, _, hwish, _⟩
    have h1 : q ∈ S.cntD d X := by
      rw [q1]
      exact mem_filter.2 ⟨hq, g⟩
    have ho : S.ob q ∈ S.A := g.wt.2.1.2.1
    exact hg.no_hasWT_wish ho Reg.nx_mem_tri hwish (mem_filter.1 h1).2.2.2.2
  · rintro ⟨q, hq, g, _, _, hwish, _⟩
    have h1 : q ∈ S.mir.cntD d X := by
      rw [q2]
      exact mem_filter.2 ⟨hq, g⟩
    have h2 := (mem_filter.1 h1).2.2.2.2
    have ho : S.mir.ob q ∈ S.mir.A := g.wt.2.1.2.1
    exact M.mir.glued.no_hasWT_wish ho Reg.nx_mem_tri hwish h2
  · rcases Nat.lt_or_ge 1 F.card with h1 | h1
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h1
      obtain ⟨⟨a1, a2, a3, a4⟩, _⟩ := hF a ha
      obtain ⟨⟨b1, b2, b3, b4⟩, _⟩ := hF b hb
      exact h.gate_of_two M hx a3 a1 a2 (a4.trans e.symm) b3 b1 b2 (b4.trans e.symm) hab
    · refine h.gate_of_last M hi hx ?_ (by rwa [e]) (Or.inr f) hc e.symm
      rw [e, hnv]
      omega

/-! ## 3. One flippable pair -/

/-- **Lemma 9.7 for a flippable pair**: if it is the only critical pair in `X`, and its
target is exceptional, then `X` is rigid -/
theorem MinS.idle_flip_of (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hc : c ∈ X) (ht : S.Idle (S.target c)) (f : S.FFlag d c) (ho : S.OnlyFlag d X c) :
    S.IsRigid X p := by
  classical
  have hg := M.glued
  have hX := h.ts M
  have hJ := (h.inner_nb M hi hc f.wt).1
  have hbA := hX.1 hJ
  have hv : S.target c ∈ S.nms X := mem_nms.2 ⟨_, hX.pv_mem hJ, rfl⟩
  have hp := h.idle_ne M ht
  have hjn := (f.jn M).1
  -- at most one pair counts in `U` at `y₀`
  have hU : S.U X (S.target c) ≤ 1 := by
    refine M.idle_row_one hX ht (y := S.pv (S.nb c)) (hg.pvA hbA) rfl ?_ ?_
    · unfold Jn
      rw [hg.tri_pv hbA]
      exact hjn
    · rw [hg.pv_pv hbA]
      exact M.behind (Or.inr ⟨f, ht.1⟩)
  have hnet := h.idle_net M hv hp ht
  -- the sums
  have ph : S.phi X ≤ 1 := by
    have e1 : S.cntF d X ⊆ {c} := fun a ha => mem_singleton.2
      (ho.1 a (mem_filter.1 ha).1 (Or.inl (mem_filter.1 ha).2.1))
    have e2 : S.mir.cntF d X = ∅ := filter_eq_empty_iff.2 fun a ha k => (ho.2 a ha).1 k.1
    rw [M.phi_eq hX h.nd, e2, card_empty, add_zero]
    exact (card_le_card e1).trans (card_singleton c).le
  have nD : ∀ a ∈ X, ¬ S.DFlag d a := by
    intro a ha g
    have e := ho.1 a ha (Or.inr g)
    subst e
    exact f.fl.2.1 g.m1
  have dd : S.DD X = 0 := by
    have e1 : S.cntD d X = ∅ := filter_eq_empty_iff.2 fun a ha k => nD a ha k.1
    have e2 : S.mir.cntD d X = ∅ := filter_eq_empty_iff.2 fun a ha k => (ho.2 a ha).2 k.1
    rw [M.DD_eq hX h.nd, e1, e2]
    rfl
  have hun : ∀ v, ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v := by
    refine fun v => ⟨?_, ?_⟩
    · rintro ⟨q, hq, g, _⟩
      exact nD q hq g
    · rintro ⟨q, hq, g, _⟩
      exact (ho.2 q hq).2 g
  have r1 := h.rest_sum M hi hv hp
  rw [dd] at r1
  -- `y₀` is not convex: otherwise it has charge 2, and another convex vertex has a share in a
  -- charge of 2
  have hcv : ¬ (S.res X).tot (S.target c) < 1 := by
    intro hl
    have n2 : S.net X (S.target c) = 2 := by
      have h1 := (M.net_convex hX hv hl).1
      have h2 : S.E X (S.target c) = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
        rintro ⟨h3, h4⟩
        have := ht.2 q (hX.1 hq) h4
        omega
      rw [h1, h.cop_one M (mem_nms.1 hv) hp, h2]
      norm_num
    have last : ∀ w ∈ S.nms X, w ≠ p → w ≠ S.target c → (S.res X).tot w < 1 → False := by
      intro w hw wp wv wl
      rcases h.pay M hw wp wl with ⟨A, hA⟩ | ⟨q, hq, h1, _⟩ | h1 | h1
      · have h2 : A ⊆ (S.nms X).erase p \ {S.target c} := by
          intro a ha
          rw [mem_sdiff, mem_erase, mem_singleton]
          refine ⟨⟨fun e => Pay.not_p M h wp hA (e ▸ ha), hA.sub ha⟩, fun e => ?_⟩
          exact Pay.not_idle M hX hA ht wv.symm (e ▸ ha)
        have h3 := sum_le_sum_of_subset_of_nonneg h2 fun w _ _ => M.net_nonneg hX w
        have h4 := hA.two
        push_cast at r1
        omega
      · exact h.idle_no_free M hi hv ht q hq h1
      · exact (hun w).1 h1
      · exact (hun w).2 h1
    obtain ⟨a, ha, b, hb, e, he, n1, n3, n4, ta, tb, te, _⟩ := h.three M hi
    by_cases a1 : a = p
    · by_cases b1 : b = S.target c
      · exact last e he (fun h1 => n3 (a1.trans h1.symm)) (fun h1 => n4 (b1.trans h1.symm)) te
      · exact last b hb (fun h1 => n1 (a1.trans h1.symm)) b1 tb
    · by_cases a2 : a = S.target c
      · by_cases b1 : b = p
        · exact last e he (fun h1 => n4 (b1.trans h1.symm)) (fun h1 => n3 (a2.trans h1.symm)) te
        · exact last b hb b1 (fun h1 => n1 (a2.trans h1.symm)) tb
      · exact last a ha a1 a2 ta
  have r2 := h.rest_two M hi hcv
  push_cast at r1
  refine h.idle_finish M hi ht hcv hun (by omega) fun x hx e => ?_
  refine h.gate_of_last M hi hx ?_ (by rwa [e]) (Or.inl f) hc e.symm
  rw [e]
  omega

end Reg
end VertexGuards
