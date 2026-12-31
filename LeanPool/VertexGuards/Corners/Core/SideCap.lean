/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideFacts

/-! # Trivial fragments, and the vertices of a fragment

Lemma 6.1(c), and the number of vertices of `X` that come from one vertex of `S`: two
for the center of an outer fragment, otherwise one. `cop u` is the number of walls that start at
`u`; this is the number of vertices that come from `u`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K X : Finset D} {i j l : ℕ} {G : Finset V}
  {κ : Gate D}

section
variable (M : Min r S d k) (H : S.Side d X x y κ)
include M H

/-! ## Trivial fragments -/

/-- if both links belong to one triangle, the fragment is this triangle -/
theorem Side.card_of_pv (e : y = S.pv x) : X = S.tri x := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨x1, x2, x3⟩ := H.x_mem
  obtain ⟨y1, y2, y3⟩ := H.y_mem
  have hxA := x2.1
  have ht := h.tset_tri hxA
  have hsub : S.tri x ⊆ X := H.ts.tri_sub x1
  have hB : S.TSet (X \ S.tri x) := H.ts.sdiff h ht
  by_contra hne
  have h1 : (X \ S.tri x).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    exact fun h2 => hne (Subset.antisymm (sdiff_eq_empty_iff_subset.1 h2) hsub)
  have h2 := M.two_exits hB h1 fun h3 => (mem_sdiff.1 (h3 ▸ hxA)).2 Reg.mem_tri_self
  have h3 : S.exits (X \ S.tri x) ⊆ {S.lk (S.nx x)} := by
    intro q hq
    obtain ⟨h4, h5, h6⟩ := Reg.mem_exits.1 hq
    obtain ⟨h7, h8⟩ := mem_sdiff.1 h4
    have hb := h.lk2 _ h5.1
    rw [mem_singleton]
    by_cases h9 : S.lk q ∈ X
    · have h10 : S.lk q ∈ S.tri x := by
        by_contra hc
        exact h6 (mem_sdiff.2 ⟨h9, hc⟩)
      rcases Reg.mem_tri.1 h10 with e1 | e1 | e1
      · rw [← e1, hb] at x3
        exact (x3 h7).elim
      · rw [← e1, hb]
      · rw [← e, ] at e1
        rw [← e1, hb] at y3
        exact (y3 h7).elim
    · rcases H.exit_cases h7 h5 h9 with e1 | e1
      · exact (h8 (e1 ▸ Reg.mem_tri_self)).elim
      · exact (h8 (by rw [e1, e]; exact Reg.pv_mem_tri)).elim
  have := card_le_card h3
  rw [card_singleton] at this
  omega

omit M H in
/-- **A trivial fragment** is one triangle with a wall that carries one demand; it is inner and not
a `Z`. (The triangle `d'` outside `X` need not be the root.) -/
theorem Side.cap {d' : D} (M : Min r S d k) (H : S.Side d' X x y κ) (hc : X.card = 3) : X = S.tri
  x ∧ y = S.pv x ∧ S.Wall (S.nx x) ∧
    S.dm (S.nx x) = 1 ∧ S.Inn X (S.org x) ∧ κ.jins = 0 := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨x1, x2, x3⟩ := H.x_mem
  obtain ⟨y1, y2, y3⟩ := H.y_mem
  have hxA := x2.1
  have ht := h.tset_tri hxA
  have hX : X = S.tri x :=
    (eq_of_subset_of_card_le (H.ts.tri_sub x1) (by rw [hc, h.tri_card hxA])).symm
  obtain ⟨c1, c2, c3⟩ := M.corners hxA
  have e : y = S.pv x := by
    rcases Reg.mem_tri.1 (hX ▸ y1) with e | e | e
    · exact (H.ne e.symm).elim
    · refine (c3 ?_).elim
      rw [← H.at_p, e]
      rfl
    · exact e
  have hw : S.Wall (S.nx x) := by
    refine ⟨h.nxA x hxA, fun hl => ?_⟩
    rcases H.exit_cases (H.ts.2 x x1) hl
      (hX ▸ hP.lk_not_mem_tri' hxA Reg.nx_mem_tri hl) with e1 | e1
    · exact h.nx1 x hxA e1
    · exact h.nx_ne_pv hxA (e1.trans e)
  have hn : S.Inn X (S.org x) := by
    intro q hq hqw
    rcases Reg.mem_tri.1 (hX ▸ hq) with e1 | e1 | e1
    · exact (hqw.2 (e1 ▸ x2)).elim
    · rw [e1]
      exact ⟨c1.symm, c3⟩
    · exact (hqw.2 (e1 ▸ e ▸ y2)).elim
  have v := H.vi hn
  have a1 := val6_res ht.1
  have a2 : S.W ∩ S.tri x = {S.nx x} := by
    ext q
    rw [mem_inter, Reg.mem_W, mem_singleton]
    constructor
    · rintro ⟨b1, b2⟩
      rcases Reg.mem_tri.1 b2 with e1 | e1 | e1
      · exact (b1.2 (e1 ▸ x2)).elim
      · exact e1
      · exact (b1.2 (e1 ▸ e ▸ y2)).elim
    · rintro rfl
      exact ⟨hw, Reg.nx_mem_tri⟩
  have a3 : ∑ q ∈ S.tri x, S.am q = 0 := sum_eq_zero fun q hq => M.no_am q (ht.1 hq)
  have a4 : ∑ q ∈ S.tri x, S.dm q = S.dm (S.nx x) := by
    refine sum_eq_single_of_mem _ Reg.nx_mem_tri fun q hq hne => ?_
    by_contra hd
    have h1 := h.dmW q (ht.1 hq) (Nat.pos_of_ne_zero hd)
    rcases Reg.mem_tri.1 hq with e1 | e1 | e1
    · exact h1 (e1 ▸ x2)
    · exact hne e1
    · exact h1 (e1 ▸ e ▸ y2)
  have a5 := H.card_exits
  rw [hX] at a5 v
  rw [a2, a3, a4, a5, h.tri_card hxA, card_singleton] at a1
  have a6 := M.dm_le_one (h.nxA x hxA)
  have a7 : κ.jins ≤ 1 := by cases κ <;> simp
  exact ⟨hX, e, hw, by omega, hn, by omega⟩

/-! ## The vertices of a fragment -/

/-- `X` is inner as soon as no wall of `S` in `X` starts at `p` -/
theorem Side.inn_iff : S.Inn X (S.org x) ↔ ∀ q ∈ X, S.Wall q → S.org q ≠ S.org x := by
  classical
  have h := M.glued
  refine ⟨fun h1 q hq hw => (h1 q hq hw).1, fun h1 q hq hw => ⟨h1 q hq hw, fun h2 => ?_⟩⟩
  have s := wall_sum_part h H.ts fun v => if v = S.org x then (1 : ℤ) else 0
  have x1 := M.ends_ne H.x_mem.2.1.1
  have y1 := M.ends_ne H.y_mem.2.1.1
  rw [H.at_p] at y1
  rw [H.ex, sum_pair H.ne, H.at_p, ite_eq_left rfl, ite_eq_right x1.symm, ite_eq_right y1] at s
  have s2 : ∑ p ∈ S.W ∩ X, ((if S.dst p = S.org x then (1 : ℤ) else 0) -
      if S.org p = S.org x then 1 else 0) = ∑ p ∈ S.W ∩ X,
        (if S.dst p = S.org x then (1 : ℤ) else 0) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h3, h4⟩ := mem_inter.1 hp
    rw [ite_eq_right (h1 p h4 (Reg.mem_W.1 h3)), sub_zero]
  rw [s2] at s
  have s3 : (1 : ℤ) ≤ ∑ p ∈ S.W ∩ X, (if S.dst p = S.org x then (1 : ℤ) else 0) := by
    have h5 := single_le_sum (f := fun p => if S.dst p = S.org x then (1 : ℤ) else 0)
      (fun p _ => by split_ifs <;> omega) (mem_inter.2 ⟨Reg.mem_W.2 hw, hq⟩)
    rwa [ite_eq_left h2] at h5
  omega

omit M in
/-- the walls of the part `X`: those of `S`, and the two links -/
theorem Side.wall_res : (S.res X).Wall q ↔ (S.Wall q ∧ q ∈ X) ∨ q = x ∨ q = y := by
  rw [Reg.wall_res H.ts.1, H.ex, mem_insert, mem_singleton]

/-- **The center gives one vertex of an inner fragment and two of an outer one.** -/
theorem Side.cop_p : (S.res X).cop (S.org x) = S.copies X (S.org x) := by
  classical
  have h := M.glued
  have hyp : S.org y ≠ S.org x := H.at_p ▸ M.ends_ne H.y_mem.2.1.1
  have key : ∀ q, (q ∈ (S.res X).W ∧ S.org q = S.org x) ↔
      q = x ∨ (S.Wall q ∧ q ∈ X ∧ S.org q = S.org x) := by
    intro q
    rw [Reg.mem_W, H.wall_res]
    constructor
    · rintro ⟨⟨h1, h2⟩ | h1 | h1, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact (hyp (h1 ▸ h3)).elim
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inr (Or.inl h1), h1 ▸ rfl⟩
      · exact ⟨Or.inl ⟨h1, h2⟩, h3⟩
  unfold copies cop
  split_ifs with hi
  · rw [card_eq_one]
    refine ⟨x, ?_⟩
    ext q
    rw [mem_filter, mem_singleton]
    refine (key q).trans ⟨fun h1 => h1.resolve_right ?_, Or.inl⟩
    rintro ⟨h2, h3, h4⟩
    exact (hi q h3 h2).1 h4
  · rw [H.inn_iff M] at hi
    push Not at hi
    obtain ⟨w, hw, hww, hwp⟩ := hi
    have hxw : x ≠ w := fun e => hww.2 (e ▸ H.x_mem.2.1)
    rw [card_eq_two]
    refine ⟨x, w, hxw, ?_⟩
    ext q
    rw [mem_filter, mem_insert, mem_singleton]
    refine (key q).trans ⟨fun h1 => h1.imp_right ?_, fun h1 => h1.imp_right ?_⟩
    · rintro ⟨h2, h3, h4⟩
      exact M.exact q w h2 hww (h4.trans hwp.symm)
    · rintro rfl
      exact ⟨hww, hw, hwp⟩

/-- **Every other vertex of `S` gives at most one vertex of `X`**: one, if it is a vertex of a
triangle of `X`. -/
theorem Side.cop_one (hu : ∃ q ∈ X, S.org q = u) (hup : u ≠ S.org x) : (S.res X).cop u = 1 := by
  classical
  have h := M.glued
  obtain ⟨q, hq, rfl⟩ := hu
  obtain ⟨m, ρ, R⟩ := M.exists_row (H.ts.1 hq)
  obtain ⟨l, hl, hlq⟩ := R.index (H.ts.1 hq) rfl
  have ex : ((S.res X).W.filter fun p => S.org p = S.org q).Nonempty := by
    by_cases h0 : ρ 0 ∈ X
    · exact ⟨ρ 0, mem_filter.2 ⟨Reg.mem_W.2 ((H.wall_res).2 (Or.inl ⟨R.first, h0⟩)),
        R.org_eq R.pos⟩⟩
    · have h1 : ∃ a, a < l ∧ ρ a ∉ X ∧ ρ (a + 1) ∈ X := by
        by_contra hc
        push Not at hc
        have : ∀ n, n ≤ l → ρ n ∉ X := by
          intro n
          induction n with
          | zero => exact fun _ => h0
          | succ n ih => exact fun h1 => hc n (by omega) (ih (by omega))
        exact this l le_rfl (hlq ▸ hq)
      obtain ⟨a, h2, h3, h4⟩ := h1
      have hA := R.memA (show a < m by omega)
      refine ⟨ρ (a + 1), mem_filter.2 ⟨Reg.mem_W.2 ((H.wall_res).2 (Or.inr ?_)),
        R.org_eq (by omega)⟩⟩
      refine H.exit_cases h4 (R.link_succ h (by omega)) ?_
      rw [R.lk_succ h (by omega)]
      exact fun h7 => h3 (by have := H.ts.2 _ h7; rwa [h.nx_pv hA] at this)
  -- a wall of `S` and the link `y`
  have nb : ∀ w ∈ X, S.Wall w → S.org w = S.org q → S.org y = S.org q → False := by
    intro w hw hww h1 h2
    obtain ⟨i, hi, e1⟩ := R.index H.y_mem.2.1.1 h2
    obtain ⟨i0, hi0, e0⟩ := R.index hww.1 h1
    obtain rfl := (R.wall_iff h hi0).1 (e0 ▸ hww)
    have hi1 : i ≠ 0 := fun e => by
      subst e
      exact R.first.2 (e1 ▸ H.y_mem.2.1)
    obtain ⟨b, rfl⟩ : ∃ b, i = b + 1 := ⟨i - 1, by omega⟩
    have hA := R.memA (show b < m by omega)
    have h3 : ρ b ∉ X := fun h3 => H.y_mem.2.2 (by
      rw [← e1, R.lk_succ h hi]
      exact H.ts.pv_mem h3)
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with e | e
      · subst e
        exact (h3 (e0 ▸ hw)).elim
      · exact e
    obtain ⟨a, _, h4, h5, h6⟩ :=
      exists_last_before (P := fun i => ρ i ∈ X) (e0 ▸ hw : ρ 0 ∈ X) hb0 h3
    obtain ⟨h7, h8⟩ := R.step a (by omega)
    have h8 : ρ (a + 1) = S.lk (S.pv (ρ a)) := h8
    have h9 : S.dst (S.pv (ρ a)) = S.org q := by
      rw [h.dst_pv (R.memA (by omega)), R.org_eq (by omega)]
    rcases H.exit_cases (H.ts.pv_mem h5) h7 (h8 ▸ h6 (a + 1) (by omega) (by omega)) with e | e
    · exact H.ends M (by rw [← e, h9, h2])
    · exact hup (by rw [← h9, e, H.at_p])
  refine Nat.le_antisymm (card_le_one.2 fun a ha b hb => ?_) (card_pos.2 ex)
  obtain ⟨a1, a2⟩ := mem_filter.1 ha
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  have a2 : S.org a = S.org q := a2
  have b2 : S.org b = S.org q := b2
  rcases (H.wall_res).1 (Reg.mem_W.1 a1) with ⟨a3, a4⟩ | a3 | a3
  · rcases (H.wall_res).1 (Reg.mem_W.1 b1) with ⟨b3, b4⟩ | b3 | b3
    · exact M.exact a b a3 b3 (a2.trans b2.symm)
    · exact (hup (b3 ▸ b2.symm)).elim
    · exact (nb a a4 a3 a2 (b3 ▸ b2)).elim
  · exact (hup (a3 ▸ a2.symm)).elim
  · rcases (H.wall_res).1 (Reg.mem_W.1 b1) with ⟨b3, b4⟩ | b3 | b3
    · exact (nb b b4 b3 b2 (a3 ▸ a2)).elim
    · exact (hup (b3 ▸ b2.symm)).elim
    · rw [a3, b3]

/-- in an inner fragment, different vertices always have different names -/
theorem Side.exact (hi : S.Inn X (S.org x)) : (S.res X).Exact := by
  classical
  intro a b ha hb e
  have e : S.org a = S.org b := e
  have h1 : (S.res X).cop (S.org a) = 1 := by
    by_cases hc : S.org a = S.org x
    · rw [hc, H.cop_p M, copies, ite_eq_left hi]
    · exact H.cop_one M ⟨a, ha.1, rfl⟩ hc
  exact card_le_one.1 h1.le a (mem_filter.2 ⟨Reg.mem_W.2 ha, rfl⟩) b
    (mem_filter.2 ⟨Reg.mem_W.2 hb, e.symm⟩)

end
end Reg
end VertexGuards
