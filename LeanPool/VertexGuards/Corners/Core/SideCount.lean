/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideChain

/-! # The first count

Lemma 6.5(a), `MinSide.first_count`. The number of walls of `X` is the number of its
vertices. Every plain triangle is counted at its apex, every loaded wall at its two ends, and by
Lemma 6.4 every loaded wall that is not exceptional belongs to a hub. Before that,
Lemma 6.3(a) for the vertex `a` of a `Z`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K X : Finset D} {i j l : ℕ} {G : Finset V}
  {κ : Gate D}

section
variable (M : Min r S d k)
include M

/-- two walls that end at the same vertex are equal -/
theorem Min.exact_dst (h1 : S.Wall x) (h2 : S.Wall y) (e : S.dst x = S.dst y) : x = y := by
  have h := M.glued
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.nxA x h1.1)
  obtain ⟨i, hi, e1⟩ := R.index (h.nxA x h1.1) rfl
  obtain ⟨j, hj, e2⟩ := R.index (h.nxA y h2.1) e.symm
  have e3 : S.pv (ρ i) = x := by rw [e1, h.pv_nx h1.1]
  have e4 : S.pv (ρ j) = y := by rw [e2, h.pv_nx h2.1]
  rw [← e3, ← e4, (R.wall_pv_iff hi).1 (e3 ▸ h1), (R.wall_pv_iff hj).1 (e4 ▸ h2)]

/-- no loaded wall starts where a loaded wall ends -/
theorem Min.one_wish' (hx : x ∈ S.A) (hy : y ∈ S.A) (h1 : 0 < S.dm x) (h2 : 0 < S.dm y)
    (e : S.org x = S.dst y) : False := by
  have h := M.glued
  have w1 : S.Wall x := ⟨hx, h.dmW x hx h1⟩
  have w2 : S.Wall y := ⟨hy, h.dmW y hy h2⟩
  obtain ⟨m, ρ, R⟩ := M.exists_row hx
  obtain ⟨i, hi, e1⟩ := R.index hx rfl
  obtain ⟨j, hj, e2⟩ := R.index (h.nxA y hy) e.symm
  have e4 : S.pv (ρ j) = y := by rw [e2, h.pv_nx hy]
  have h3 := M.one_wish R
  rw [← (R.wall_iff h hi).1 (e1 ▸ w1), e1, ← (R.wall_pv_iff hj).1 (e4 ▸ w2), e4] at h3
  omega

end

section jin
variable (M : Min r S d k) (H : S.Side d X x y (.jin c))
include M H

/-- the critical pair that defines a `Z`, in the words of `S` -/
theorem Side.jin_facts : S.WT c ∧ c ∈ X ∧ S.Link (S.lk (S.nx c)) ∧
    y = S.nx (S.lk (S.nx c)) ∧ S.pv y = S.lk (S.nx c) ∧ S.Jn y ∧ S.dst c = S.org y := by
  have h := M.glued
  obtain ⟨f, h1, h2⟩ : S.mir.DFlag d c ∧ c ∈ X ∧ y = S.nx (S.lk (S.nx c)) := H.gy
  have hcA := H.ts.1 h1
  have hw := (mir_wt h hcA).1 f.wt
  have hl := hw.2.1.symm h
  have e1 : S.mir.nb c = S.lk (S.nx c) := by
    unfold nb
    rw [mir_lk, mir_pv h hcA]
  have h3 := f.jn
  unfold Jn at h3
  rw [e1, mir_tri h hl.1] at h3
  refine ⟨hw, h1, hl, h2, by rw [h2, h.pv_nx hl.1], ?_, ?_⟩
  · unfold Jn
    rw [h2, h.tri_nx hl.1]
    exact h3
  · rw [h2]
    exact (h.dst_lk hw.2.1).symm

/-- `J` and `t` are the only triangles of `X` with the vertex `a` -/
theorem Side.at_a (hq : q ∈ X) (he : S.org q = S.org y) : q = y ∨ q = S.nx c := by
  have h := M.glued
  obtain ⟨hw, hcX, hl, h2, h3, h4, h5⟩ := H.jin_facts M
  have hya := H.y_mem
  obtain ⟨m, ρ, R⟩ := M.exists_row hya.2.1.1
  obtain ⟨i, hi, ei⟩ := R.index hya.2.1.1 rfl
  obtain ⟨l, hl', el⟩ := R.index (H.ts.1 hq) he
  have hyp : S.org y ≠ S.org x := H.at_p ▸ M.ends_ne hya.2.1.1
  -- the place after `y`
  have n1 : S.Link (S.pv (ρ i)) := by rw [ei, h3]; exact hl
  have n2 : i + 1 < m := by
    by_contra hc
    obtain rfl : i = m - 1 := by omega
    exact R.last.2 n1
  have n3 : ρ (i + 1) = S.nx c := by
    rw [R.succ n2, ei, h3, h.lk2 _ hw.2.1.1]
  have n4 : i + 1 = m - 1 := by
    refine (R.wall_pv_iff n2).1 ?_
    rw [n3, h.pv_nx hw.1.1.1]
    exact hw.1.1
  rcases Nat.lt_or_ge l i with h6 | h6
  · exfalso
    obtain ⟨b, rfl⟩ : ∃ b, i = b + 1 := ⟨i - 1, by omega⟩
    have hA := R.memA (show b < m by omega)
    have h7 : ρ b ∉ X := fun h7 => hya.2.2 (by
      rw [← ei, R.lk_succ h hi]
      exact H.ts.pv_mem h7)
    have h8 : l < b := by
      rcases Nat.lt_or_ge l b with h8 | h8
      · exact h8
      · obtain rfl : l = b := by omega
        exact (h7 (el ▸ hq)).elim
    obtain ⟨a, _, g4, g5, g6⟩ :=
      exists_last_before (P := fun i => ρ i ∈ X) (el ▸ hq : ρ l ∈ X) h8 h7
    obtain ⟨g7, g8⟩ := R.step a (by omega)
    have g8 : ρ (a + 1) = S.lk (S.pv (ρ a)) := g8
    have g9 : S.dst (S.pv (ρ a)) = S.org y := by
      rw [h.dst_pv (R.memA (by omega)), R.org_eq (by omega)]
    rcases H.exit_cases (H.ts.pv_mem g5) g7 (g8 ▸ g6 (a + 1) (by omega) (by omega)) with e | e
    · exact H.ends M (by rw [← e, g9])
    · exact hyp (by rw [← g9, e, H.at_p])
  · rcases Nat.lt_or_ge i l with h7 | h7
    · obtain rfl : l = i + 1 := by omega
      exact Or.inr (by rw [← el, n3])
    · obtain rfl : l = i := by omega
      exact Or.inl (by rw [← el, ei])

/-- no wall of `X` is opposite `a` -/
theorem Side.opp_a (hq : q ∈ X) (hw : S.Wall q) : S.org (S.pv q) ≠ S.org y := by
  have h := M.glued
  obtain ⟨h1, hcX, hl, h2, h3, h4, h5⟩ := H.jin_facts M
  intro he
  have hqA := H.ts.1 hq
  rcases H.at_a M (H.ts.pv_mem hq) he with e | e
  · have e2 : q = S.nx y := by rw [← e, h.nx_pv hqA]
    exact hw.2 (e2 ▸ h4 _ Reg.nx_mem_tri)
  · have e2 : q = S.pv c := by rw [← h.nx_pv hqA, e]; rfl
    exact hw.2 (e2 ▸ h1.2.2)

/-- no loaded wall of `X` ends at `a` -/
theorem Side.wish_a (hq : q ∈ X) (hd : 0 < S.dm q) : S.org q ≠ S.org y ∧ S.dst q ≠ S.org y := by
  have h := M.glued
  obtain ⟨h1, hcX, hl, h2, h3, h4, h5⟩ := H.jin_facts M
  have hqA := H.ts.1 hq
  have hw : S.Wall q := ⟨hqA, h.dmW q hqA hd⟩
  constructor
  · intro he
    rcases H.at_a M hq he with e | e
    · exact hw.2 (e ▸ H.y_mem.2.1)
    · exact hw.2 (e ▸ h1.2.1)
  · intro he
    have := M.exact_dst hw h1.1.1 (he.trans h5.symm)
    rw [this, h1.1.2] at hd
    exact Nat.lt_irrefl 0 hd

end jin

section
variable (M : Min r S d k) (H : MinSide r S d X x y κ)
include M H

/-- the vertex opposite the loaded wall of a trivial fragment `M_j` in `X` is regular -/
theorem MinSide.capWish_regular (hq : q ∈ X) (hc : S.CapWish q) :
    S.Regular X x y κ (S.org (S.pv q)) := by
  have h := M.glued
  have hqA := H.side.ts.1 hq
  have hw : S.Wall q := ⟨hqA, h.dmW q hqA hc.1⟩
  obtain ⟨l1, l2⟩ := M.links_of_wall hw
  have pX := H.side.ts.pv_mem hq
  have nX := H.side.ts.2 q hq
  refine ⟨⟨_, pX, rfl⟩, fun hp => ?_, fun hj => ?_⟩
  · -- opposite `p`: both neighbors are plain triangles with apex `p`, so they lie outside
    have o1 : S.lk (S.nx q) ∉ X := fun h1 => by
      refine H.side.quiet _ (H.side.ts.2 _ h1) hc.2.1.1 ?_
      rw [h.pv_nx l1.2.1, h.org_lk l1]
      exact hp
    have o2 : S.lk (S.pv q) ∉ X := fun h1 => by
      refine H.side.quiet _ (H.side.ts.pv_mem h1) hc.2.2.1 ?_
      rw [h.pv_pv l2.2.1]
      change S.dst (S.lk (S.pv q)) = _
      rw [h.dst_lk l2, hp]
    have hne := h.nx_ne_pv hqA
    have hxy : x ∈ S.tri q ∧ y ∈ S.tri q := by
      rcases H.side.exit_cases nX l1 o1 with e1 | e1 <;>
        rcases H.side.exit_cases pX l2 o2 with e2 | e2
      · exact (hne (e1.trans e2.symm)).elim
      · exact ⟨e1 ▸ Reg.nx_mem_tri, e2 ▸ Reg.pv_mem_tri⟩
      · exact ⟨e2 ▸ Reg.pv_mem_tri, e1 ▸ Reg.nx_mem_tri⟩
      · exact (hne (e1.trans e2.symm)).elim
    have ex : x = S.pv q := by
      rcases Reg.mem_tri.1 hxy.1 with e | e | e
      · exact (hw.2 (e ▸ H.side.x_mem.2.1)).elim
      · refine ((M.corners hqA).2.1 ?_).elim
        rw [hp, e]
        rfl
      · exact e
    have ey : y = S.pv x := by
      rw [ex, h.pv_pv hqA]
      rcases Reg.mem_tri.1 hxy.2 with e | e | e
      · exact (hw.2 (e ▸ H.side.y_mem.2.1)).elim
      · exact e
      · exact (H.side.ne (ex.trans e.symm)).elim
    refine H.big ?_
    rw [H.side.card_of_pv M ey, h.tri_card H.side.x_mem.2.1.1]
  · cases κ with
    | wall => simp at hj
    | jout c => simp at hj
    | jin c => exact H.side.opp_a M hq hw

open Classical in
/-- **Lemma 6.5(a).** The number of vertices of `X` at `p`, plus 1 if `X` is a `Z`, plus
the number of exceptional walls and exceptional vertices, is 2. -/
theorem MinSide.first_count :
    S.copies X (S.org x) + κ.jins + S.fw X + S.fc X x y κ = 2 := by
  have h := M.glued
  have hs := H.side
  set N := X.image S.org with hN
  set Rg := N.filter fun u => S.Regular X x y κ u with hRg
  have hpN : S.org x ∈ N := mem_image.2 ⟨x, hs.x_mem.1, rfl⟩
  have horg : ∀ q ∈ X, S.org q ∈ N := fun q hq => mem_image.2 ⟨q, hq, rfl⟩
  -- the vertices
  have n1 : N.card = Rg.card + 1 + κ.jins := by
    have e1 : N.filter (fun u => ¬ S.Regular X x y κ u) =
        if κ.jins = 1 then {S.org x, S.org y} else {S.org x} := by
      ext u
      rw [mem_filter]
      split_ifs with hj
      · rw [mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hc
          rw [not_or] at hc
          exact h2 ⟨mem_image.1 h1, hc.1, fun _ => hc.2⟩
        · rintro (rfl | rfl)
          · exact ⟨hpN, fun h2 => h2.2.1 rfl⟩
          · exact ⟨horg y hs.y_mem.1, fun h2 => h2.2.2 hj rfl⟩
      · rw [mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hc
          exact h2 ⟨mem_image.1 h1, hc, fun hj' => (hj hj').elim⟩
        · rintro rfl
          exact ⟨hpN, fun h2 => h2.2.1 rfl⟩
    have e2 := card_filter_add_card_filter_not (s := N) (fun u => S.Regular X x y κ u)
    rw [e1] at e2
    have e2 : Rg.card + _ = N.card := e2
    have hyp : S.org y ≠ S.org x := hs.at_p ▸ M.ends_ne hs.y_mem.2.1.1
    have a7 : κ.jins ≤ 1 := by cases κ <;> simp
    split_ifs at e2 with hj
    · rw [card_pair hyp.symm] at e2
      omega
    · rw [card_singleton] at e2
      omega
  -- the walls of `X` by their starts
  set P := X.filter fun q => S.Post q with hP
  set Q := X.filter fun q => 0 < S.dm q with hQ
  have w1 : (S.res X).W.card = P.card + Q.card + 2 := by
    have e1 : S.W ∩ X = P ∪ Q := by
      ext q
      simp only [mem_inter, Reg.mem_W, hP, hQ, mem_union, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_zero_or_pos (S.dm q) with h3 | h3
        · exact Or.inl ⟨h2, h1, h3⟩
        · exact Or.inr ⟨h2, h3⟩
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
        · exact ⟨h2, h1⟩
        · exact ⟨⟨hs.ts.1 h1, h.dmW q (hs.ts.1 h1) h2⟩, h1⟩
    have e2 : Disjoint P Q := disjoint_left.2 fun q h1 h2 => by
      have h3 := (mem_filter.1 h1).2.2
      have h4 := (mem_filter.1 h2).2
      omega
    rw [card_W_res hs.ts.1, e1, card_union_of_disjoint e2, hs.card_exits]
  have w2 : (S.res X).W.card + 1 = S.copies X (S.org x) + N.card := by
    have e1 : (S.res X).W.card = ∑ u ∈ N, (S.res X).cop u := by
      refine (card_eq_sum_card_fiberwise (f := S.org) (t := N) fun q hq => ?_).trans
        (sum_congr rfl fun u _ => ?_)
      · have h1 : (S.res X).Wall q := Reg.mem_W.1 hq
        exact horg q h1.1
      · unfold cop
        refine congrArg card ?_
        ext q
        rw [mem_filter, mem_filter]
        exact Iff.rfl
    have e2 : ∑ u ∈ N.erase (S.org x), (S.res X).cop u = ∑ _u ∈ N.erase (S.org x), 1 :=
      sum_congr rfl fun u hu => by
        obtain ⟨h1, h2⟩ := mem_erase.1 hu
        exact hs.cop_one M (mem_image.1 h2) h1
    rw [e1, ← add_sum_erase N _ hpN, hs.cop_p M, e2, ← card_eq_sum_ones, card_erase_of_mem hpN]
    have := card_pos.2 ⟨_, hpN⟩
    omega
  -- plain triangles and trivial fragments, by the vertex opposite the wall
  have p1 : P.card = ∑ u ∈ Rg, S.v0 u := by
    have e1 : ∀ q ∈ P, S.org (S.pv q) ∈ Rg := by
      intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      refine mem_filter.2 ⟨horg _ (hs.ts.pv_mem h1), ⟨_, hs.ts.pv_mem h1, rfl⟩,
        hs.quiet q h1 h2, fun hj => ?_⟩
      cases κ with
      | wall => simp at hj
      | jout c => simp at hj
      | jin c => exact hs.opp_a M h1 h2.1
    rw [card_eq_sum_card_fiberwise (f := fun q => S.org (S.pv q)) (t := Rg) e1]
    refine sum_congr rfl fun u hu => ?_
    rw [v0_posts h u]
    congr 1
    ext q
    simp only [hP, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨hs.ts.1 h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨hs.posts_in M (mem_filter.1 hu).2 h2 h3, h2⟩, h3⟩
  have p2 : (X.filter fun q => S.CapWish q).card = ∑ u ∈ Rg, (S.v0 u - 1) := by
    have e1 : ∀ q ∈ X.filter fun q => S.CapWish q, S.org (S.pv q) ∈ Rg := by
      intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨horg _ (hs.ts.pv_mem h1), MinSide.capWish_regular M H h1 h2⟩
    rw [card_eq_sum_card_fiberwise (f := fun q => S.org (S.pv q)) (t := Rg) e1]
    exact sum_congr rfl fun u hu => MinSide.cap_count M H (mem_filter.1 hu).2
  -- the ends of the loaded walls
  have b1 : (Rg.filter fun u => ¬ S.Bare u).card = 2 * Q.card := by
    have reg : ∀ q ∈ Q, S.Regular X x y κ (S.org q) ∧ S.Regular X x y κ (S.dst q) := by
      intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      have hb := hs.bare M
      refine ⟨⟨⟨q, h1, rfl⟩, fun e => ?_, fun hj => ?_⟩,
        ⟨S.nx q, hs.ts.2 q h1, rfl⟩, fun e => ?_, fun hj => ?_⟩
      · exact (Nat.ne_of_gt h2) (hb q (hs.ts.1 h1) (Or.inl e))
      · cases κ with
        | wall => simp at hj
        | jout c => simp at hj
        | jin c => exact (hs.wish_a M h1 h2).1
      · exact (Nat.ne_of_gt h2) (hb q (hs.ts.1 h1) (Or.inr e))
      · cases κ with
        | wall => simp at hj
        | jout c => simp at hj
        | jin c => exact (hs.wish_a M h1 h2).2
    have wl : ∀ q ∈ Q, S.Wall q := fun q hq => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact ⟨hs.ts.1 h1, h.dmW q (hs.ts.1 h1) h2⟩
    have e1 : (Rg.filter fun u => ¬ S.Bare u) = Q.image S.org ∪ Q.image S.dst := by
      ext u
      rw [mem_filter, mem_union, mem_image, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        have h1 := (mem_filter.1 h1).2
        unfold Bare at h2
        push Not at h2
        obtain ⟨q, hq, h3, h4⟩ := h2
        have h4 := Nat.pos_of_ne_zero h4
        have h5 : q ∈ Q := mem_filter.2 ⟨hs.wish_in M h1 hq h4 h3, h4⟩
        exact h3.imp (fun e => ⟨q, h5, e⟩) fun e => ⟨q, h5, e⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · refine ⟨mem_filter.2 ⟨mem_image.2 (reg q hq).1.1, (reg q hq).1⟩, fun hb => ?_⟩
          exact (Nat.ne_of_gt (mem_filter.1 hq).2) (hb q (wl q hq).1 (Or.inl rfl))
        · refine ⟨mem_filter.2 ⟨mem_image.2 (reg q hq).2.1, (reg q hq).2⟩, fun hb => ?_⟩
          exact (Nat.ne_of_gt (mem_filter.1 hq).2) (hb q (wl q hq).1 (Or.inr rfl))
    have e2 : Disjoint (Q.image S.org) (Q.image S.dst) := disjoint_left.2 fun u h1 h2 => by
      obtain ⟨a, ha, h3⟩ := mem_image.1 h1
      obtain ⟨b, hb, h4⟩ := mem_image.1 h2
      exact M.one_wish' (wl a ha).1 (wl b hb).1 (mem_filter.1 ha).2 (mem_filter.1 hb).2
        (h3.trans h4.symm)
    rw [e1, card_union_of_disjoint e2, card_image_of_injOn, card_image_of_injOn]
    · omega
    · exact fun a ha b hb e => M.exact_dst (wl a (mem_coe.1 ha)) (wl b (mem_coe.1 hb)) e
    · exact fun a ha b hb e => M.exact a b (wl a (mem_coe.1 ha)) (wl b (mem_coe.1 hb)) e
  -- vertex by vertex
  have s1 : Rg.card + ∑ u ∈ Rg, (S.v0 u - 1) = ∑ u ∈ Rg, S.v0 u +
      (Rg.filter fun u => ¬ S.Bare u).card +
        (Rg.filter fun u => S.v0 u = 0 ∧ S.Bare u).card := by
    rw [card_eq_sum_ones, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases hb : S.Bare u
    · rcases Nat.eq_zero_or_pos (S.v0 u) with h0 | h0
      · simp [hb, h0]
      · have h1 : S.v0 u ≠ 0 := by omega
        simp only [hb, h1, not_true, ite_false, false_and]
        omega
    · have h0 : S.v0 u = 0 := by
        by_contra hc
        exact hb (M.bare (by omega))
      simp [hb, h0]
  -- the exceptions
  have f1 : Q.card = S.fw X + (X.filter fun q => S.CapWish q).card := by
    have e1 : Q = (X.filter fun q => S.FreeWish q) ∪ X.filter fun q => S.CapWish q := by
      ext q
      rw [mem_union, mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hc : S.CapWish q
        · exact Or.inr ⟨h1, hc⟩
        · exact Or.inl ⟨h1, h2, hc⟩
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2.1⟩
    rw [e1, card_union_of_disjoint]
    · rfl
    · refine disjoint_left.2 fun q h1 h2 => ?_
      exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2
  have f2 : S.fc X x y κ = (Rg.filter fun u => S.v0 u = 0 ∧ S.Bare u).card := by
    unfold fc
    refine congrArg card ?_
    ext u
    rw [mem_filter, mem_filter, mem_filter]
    exact ⟨fun h1 => ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩, fun h1 => ⟨h1.1.1, h1.1.2, h1.2⟩⟩
  omega

end
end Reg
end VertexGuards
