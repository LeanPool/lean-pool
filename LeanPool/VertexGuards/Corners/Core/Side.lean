/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideMin

/-! # Fragments: summary for the later files

The words are defined in `SideDefs` and `SideWords`. This file states Lemma 4.9,
Lemma 6.5, Lemma 6.6, and Lemma 6.7 in the form in which
Sections 7 to 10 need them.

In `MinSide` the link `x` leads to a plain triangle with apex `p`, so if the triangle behind `y` is
a junction, the mirror image of a `MinSide` is not of this form. The word `MinS` removes the
difference: `MinS r S d X p j` says that `X` is a smallest fragment of `S` or of `S.mir`, that `p`
is its center, and that `j` is 1 for a `Z` and otherwise 0. It holds for `S` exactly if it holds for
`S.mir` (`mir_minS`). So in the later files a critical pair may be taken as one of `S`, "by
symmetry". -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' s q q' x y : D} {k : ℕ}
  {ln : V → ℕ} {o : ℕ} {u v z p : V} {X : Finset D} {κ : Gate D} {j : ℕ}

/-! ## The two kinds of flips -/

/-- **Lemma 4.9(b)**: the flip of the link `z a` of a flippable pair. It is allowed by
`FFlag.reach`. -/
theorem FFlag.turned (M : Min r S d k) (f : S.FFlag d c) :
    S.Turned (S.flip r (S.pv c)) c := f.turn M

/-- **Lemma 4.9(a)**: the flip of a link between two junctions that are not the root. -/
theorem Min.flip_junctions (M : Min r S d k) (hs : S.Flp s) (h1 : S.Jn s) (h2 : S.Jn (S.lk s))
    (d1 : d ∉ S.tri s) (d2 : d ∉ S.tri (S.lk s)) :
    Reach r d S (S.flip r s) ∧ (∀ v, (S.flip r s).v0 v = S.v0 v) ∧
      (∀ x ∈ S.tri s ∪ S.tri (S.lk s), (S.flip r s).Jn x) ∧
      Same (S.A \ (S.tri s ∪ S.tri (S.lk s))) S (S.flip r s) := M.flip_jns hs h1 h2 d1 d2

/-! ## Counts, flips in `X`, and critical pairs in `X` -/

/-- **Lemma 11.1.** If at every hub the components with one inner interval are single
triangles, then every loaded wall belongs to one of them, and `v(u)` is at least 1 for every vertex
`u`. *Proof:* there are as many vertices as walls, and every plain triangle has one apex. So the sum
of `v0 u - 1` over the hubs `u` is the number of loaded walls plus the number of vertices `u` with
`v(u) = 0`, and the trivial fragments at the hubs have different loaded walls. -/
theorem Min.first_count_all (M : Min r S d k)
    (hc : ∀ (z : V) (m : ℕ) (ρ : ℕ → D) (i j : ℕ), S.Row z m ρ → 2 ≤ S.v0 z →
      Nxt (S.pst m ρ) i j → i < j → (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3) :
    (∀ q ∈ S.A, 0 < S.dm q → S.CapWish q) ∧ ∀ x ∈ S.A, ¬ S.Idle (S.org x) := M.count_all hc

/-- **Lemma 6.6.** Let `s` be a flippable link between two junctions of the inner
fragment `X`, or the link of a flippable pair in `X` whose target is not `p`. The flip is allowed,
and `X` is again a smallest fragment with the same center, and inner. -/
theorem MinSide.flip (M : Min r S d k) (h : MinSide r S d X x y κ) (hj : κ.jins = 0)
    (hi : S.Inn X (S.org x)) (hs : s ∈ X) (hl : S.lk s ∈ X) (hf : S.Flp s)
    (hk : (S.Jn s ∧ S.Jn (S.lk s)) ∨ (∃ c, s = S.pv c ∧ S.FFlag d c ∧ S.target c ≠ S.org x) ∨
      ∃ c, s = S.nx c ∧ S.mir.FFlag d c ∧ S.mir.target c ≠ S.org x) :
    Reach r d S (S.flip r s) ∧ MinSide r (S.flip r s) d X x y κ ∧
      (S.flip r s).org x = S.org x ∧ (S.flip r s).Inn X (S.org x) := by
  obtain ⟨h1, h2⟩ := h.flip_all M hj hs hl hf hk
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨x1, x2, x3⟩ := h.side.x_mem
  exact ⟨h1, h2, (flip_exit M.glued (hP.six hf.1) h.side.ts hs hl x1 x2 x3).1,
    (flip_inn M hf.1).2 hi⟩

/-- **Lemma 6.7** for a critical pair of `S` in `X`: `X` is inner and not a `Z`, and
case (α) or case (β) holds. -/
theorem MinSide.flag_inside (M : Min r S d k) (h : MinSide r S d X x y κ)
    (f : S.FFlag d c ∨ S.DFlag d c) (hc : c ∈ X) (hJ : S.nb c ∈ X) :
    S.Inn X (S.org x) ∧ κ.jins = 0 ∧ (S.Idle (S.target c) ∨ S.FrontBeside c) :=
  h.inside M f hc hJ

/-- **Lemma 6.7** for a critical pair of the mirror image; it must not be the pair that
defines `X` if `X` is a `Z`. -/
theorem MinSide.flag_inside' (M : Min r S d k) (h : MinSide r S d X x y κ)
    (f : S.mir.FFlag d c ∨ S.mir.DFlag d c) (hc : c ∈ X) (hJ : S.ob c ∈ X) (hn : κ ≠ .jin c) :
    S.Inn X (S.org x) ∧ κ.jins = 0 ∧ (S.mir.Idle (S.mir.target c) ∨ S.mir.FrontBeside c) :=
  h.inside' M f hc hJ hn

/-! ## A smallest fragment of `S` or of its mirror image -/

namespace MinS
section
variable (M : Min r S d k) (h : MinS r S d X p j)
include M h

theorem ts : S.TSet X := by
  rcases h with ⟨x, y, κ, h, -, -⟩ | ⟨x, y, κ, h, -, -⟩
  · exact h.side.ts
  · exact (mir_tset M.glued).1 h.side.ts

omit M in
theorem nd : d ∉ X := by
  rcases h with ⟨x, y, κ, h, -, -⟩ | ⟨x, y, κ, h, -, -⟩ <;> exact h.side.nd

omit M in
theorem big : X.card ≠ 3 := by
  rcases h with ⟨x, y, κ, h, -, -⟩ | ⟨x, y, κ, h, -, -⟩ <;> exact h.big

theorem connX : (S.res X).Conn := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, -, -⟩ | ⟨x, y, κ, h, -, -⟩
  · exact h.side.connX M
  · exact (mir_conn_res M.glued hX).1 (h.side.connX M.mir)

theorem connR : (S.res (S.A \ X)).Conn := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, -, -⟩ | ⟨x, y, κ, h, -, -⟩
  · exact h.side.connR M
  · exact (mir_conn_res M.glued (TSet.compl M.glued hX)).1 (h.side.connR M.mir)

omit M in
theorem card_exits : (S.exits X).card = 2 := by
  rcases h with ⟨x, y, κ, h, -, -⟩ | ⟨x, y, κ, h, -, -⟩
  · exact h.side.card_exits
  · rw [← mir_exits]
    exact h.side.card_exits

/-- each link between `X` and the rest has exactly one end at `p` -/
theorem exit_p {e : D} (he : e ∈ S.exits X) :
    (S.org e = p ∧ S.dst e ≠ p) ∨ (S.dst e = p ∧ S.org e ≠ p) := by
  have hg := M.glued
  have hl : S.Link e := (mem_exits.1 he).2.1
  have hne := M.ends_ne hl.1
  have key : S.org e = p ∨ S.dst e = p := by
    rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
    · rw [h.side.ex, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h.side.at_p
    · rw [← mir_exits, h.side.ex, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inr (mir_org hg hl.1).symm
      · refine Or.inl ?_
        rw [← h.side.at_p, mir_dst hg hl.1]
  rcases key with rfl | rfl
  · exact Or.inl ⟨rfl, hne.symm⟩
  · exact Or.inr ⟨rfl, hne⟩

/-- the center is a vertex of `X` -/
theorem p_mem : ∃ w ∈ X, S.org w = p := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, e, -⟩ | ⟨x, y, κ, h, e, -⟩
  · exact ⟨x, h.side.x_mem.1, e⟩
  · exact (mir_name M.glued hX).1 ⟨x, h.side.x_mem.1, e⟩

/-- no loaded wall ends at the center -/
theorem bare : S.Bare p := by
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.side.bare M
  · exact (mir_bare M.glued _).1 (h.side.bare M.mir)

/-- the center is the apex of a plain triangle, the one behind `x` -/
theorem p_v0 : 1 ≤ S.v0 p := by
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.side.v0_pos M
  · rw [← mir_v0 M]
    exact h.side.v0_pos M.mir

/-- no triangle of `X` is plain with apex `p` -/
theorem quiet (hq : q ∈ X) (hw : S.Post q) : S.apex q ≠ p := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.side.quiet q hq hw
  · have h1 := h.side.quiet q hq (mir_post.2 hw)
    rw [mir_org_pv M.glued (hX.1 hq)] at h1
    exact h1

/-- if `X` is not a `Z`, a plain triangle whose apex is a vertex of `X` other than `p` lies in `X`
-/
theorem posts_in (hj : j = 0) (hu : ∃ w ∈ X, S.org w = u) (hp : u ≠ p) (hq : S.Post q)
    (he : S.apex q = u) : q ∈ X := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, rfl, e⟩ | ⟨x, y, κ, h, rfl, e⟩
  · exact h.side.posts_in M ⟨hu, hp, fun h1 => absurd h1 (by omega)⟩ hq he
  · refine h.side.posts_in M.mir ⟨(mir_name M.glued hX).2 hu, hp, fun h1 => absurd h1 (by omega)⟩
      (mir_post.2 hq) ?_
    rw [mir_org_pv M.glued hq.1.1]
    exact he

/-- in an inner fragment, different vertices always have different names; so
Lemma 2.3(b) can be used for `X` -/
theorem exact (hi : S.Inn X p) : (S.res X).Exact := by
  have hX := h.ts M
  have hc := h.connX M
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.side.exact M hi
  · have h1 := h.side.exact M.mir ((mir_inn M.glued hX).2 hi)
    obtain ⟨ln, o, hP⟩ := M.mir.ok.part h.side.ts (h.side.connX M.mir)
    have h2 := Exact.mir h1 hP
    have e1 : (S.mir.res X).mir = S.res X := by rw [mir_res, mir_mir]
    rw [e1] at h2
    exact h2

/-- the center gives one vertex of an inner fragment and two of an outer one -/
theorem cop_p : (S.res X).cop p = S.copies X p := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.side.cop_p M
  · have h1 := h.side.cop_p M.mir
    rw [← mir_res, mir_cop (M.glued.res hX)] at h1
    rw [h1]
    have h2 : S.mir.Inn X (S.mir.org x) ↔ S.Inn X (S.mir.org x) := mir_inn M.glued hX
    unfold copies
    split_ifs with h3 h4 h4
    · rfl
    · exact (h4 (h2.1 h3)).elim
    · exact (h3 (h2.2 h4)).elim
    · rfl

/-- every other vertex of `S` that is a vertex of `X` gives one vertex of `X` -/
theorem cop_one (hu : ∃ w ∈ X, S.org w = u) (hp : u ≠ p) : (S.res X).cop u = 1 := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.side.cop_one M hu hp
  · have h1 := h.side.cop_one M.mir ((mir_name M.glued hX).2 hu) hp
    rwa [← mir_res, mir_cop (M.glued.res hX)] at h1

/-- a trivial fragment `M_j` with a wall in `X`: its center is not `p`, and the two plain triangles
beside it lie in `X`; otherwise `X` would be this trivial fragment -/
theorem capWish_in (hq : q ∈ X) (hw : S.CapWish q) :
    S.apex q ≠ p ∧ S.lk (S.pv q) ∈ X ∧ S.lk (S.nx q) ∈ X := by
  have hg := M.glued
  have hqA := (h.ts M).1 hq
  rcases h with ⟨x, y, κ, h, rfl, -⟩ | ⟨x, y, κ, h, rfl, -⟩
  · exact h.caps_in M hq hw
  · obtain ⟨h1, h2, h3⟩ := h.caps_in M.mir hq ((mir_capWish M hqA).2 hw)
    rw [mir_org_pv hg hqA] at h1
    rw [mir_pv hg hqA] at h2
    rw [mir_nx hg hqA] at h3
    exact ⟨h1, h3, h2⟩

/-- **Lemma 6.5(b)**: an outer fragment and a `Z` have no exceptional wall. -/
theorem no_free (ho : ¬ S.Inn X p ∨ j = 1) (hq : q ∈ X) : ¬ S.FreeWish q := by
  intro hw
  have hX := h.ts M
  have key : S.Inn X p ∧ j = 0 := by
    rcases h with ⟨x, y, κ, h, rfl, rfl⟩ | ⟨x, y, κ, h, rfl, rfl⟩
    · exact h.of_wish M hq hw
    · obtain ⟨h1, h2⟩ := h.of_wish M.mir hq ((mir_freeWish M (hX.1 hq)).2 hw)
      exact ⟨(mir_inn M.glued hX).1 h1, h2⟩
  rcases ho with ho | ho
  · exact ho key.1
  · have := key.2
    omega

/-- **Lemma 6.5(b)**: a `Z` is not outer. -/
theorem jin_inn (hj : j = 1) : S.Inn X p := by
  have hX := h.ts M
  rcases h with ⟨x, y, κ, h, rfl, rfl⟩ | ⟨x, y, κ, h, rfl, rfl⟩
  · exact h.jin_in M hj
  · exact (mir_inn M.glued hX).1 (h.jin_in M.mir hj)

/-- **Lemma 6.5(b)**: an inner fragment that is not a `Z` has only one exception. Two
exceptional walls are equal; if there is an exceptional wall, there is no exceptional vertex; two
exceptional vertices are equal. -/
theorem free_unique (hj : j = 0) (hi : S.Inn X p) :
    (∀ q ∈ X, ∀ q' ∈ X, S.FreeWish q → S.FreeWish q' → q = q') ∧
      (∀ q ∈ X, S.FreeWish q → ∀ w ∈ X, S.org w ≠ p → ¬ S.Idle (S.org w)) ∧
      ∀ w ∈ X, ∀ w' ∈ X, S.org w ≠ p → S.org w' ≠ p → S.Idle (S.org w) → S.Idle (S.org w') →
        S.org w = S.org w' := by
  have hX := h.ts M
  have key : (∀ q ∈ X, ∀ q' ∈ X, S.FreeWish q → S.FreeWish q' → q = q') ∧
      (∀ q ∈ X, S.FreeWish q → ∀ u, (∃ w ∈ X, S.org w = u) → u ≠ p → ¬ S.Idle u) ∧
      ∀ u v, (∃ w ∈ X, S.org w = u) → (∃ w ∈ X, S.org w = v) → u ≠ p → v ≠ p →
        S.Idle u → S.Idle v → u = v := by
    rcases h with ⟨x, y, κ, h, rfl, rfl⟩ | ⟨x, y, κ, h, rfl, rfl⟩
    · exact h.one_item M hj hi
    · obtain ⟨h1, h2, h3⟩ := h.one_item M.mir hj ((mir_inn M.glued hX).2 hi)
      have fw : ∀ q ∈ X, S.FreeWish q → S.mir.FreeWish q := fun q hq =>
        (mir_freeWish M (hX.1 hq)).2
      have nm : ∀ u, (∃ w ∈ X, S.org w = u) → ∃ w ∈ X, S.mir.org w = u := fun u =>
        (mir_name M.glued hX).2
      exact ⟨fun q hq q' hq' h4 h5 => h1 q hq q' hq' (fw q hq h4) (fw q' hq' h5),
        fun q hq h4 u hu hne h5 => h2 q hq (fw q hq h4) u (nm u hu) hne ((mir_idle M u).2 h5),
        fun u v hu hv h4 h5 h6 h7 => h3 u v (nm u hu) (nm v hv) h4 h5 ((mir_idle M u).2 h6)
          ((mir_idle M v).2 h7)⟩
  exact ⟨key.1, fun q hq h1 w hw => key.2.1 q hq h1 _ ⟨w, hw, rfl⟩,
    fun w hw w' hw' => key.2.2 _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩⟩

/-- **Lemma 6.7** for a critical pair of `S` in `X`. For a pair of the mirror image, use
`M.mir` and `mir_minS`. -/
theorem flag_inside (hj : j = 0) (f : S.FFlag d c ∨ S.DFlag d c) (hc : c ∈ X) (hJ : S.nb c ∈ X) :
    S.Inn X p ∧ (S.Idle (S.target c) ∨ S.FrontBeside c) := by
  have hX := h.ts M
  have hg := M.glued
  rcases h with ⟨x, y, κ, h, rfl, e⟩ | ⟨x, y, κ, h, rfl, e⟩
  · obtain ⟨h1, _, h2⟩ := h.flag_inside M f hc hJ
    exact ⟨h1, h2⟩
  · have f' : S.mir.mir.FFlag d c ∨ S.mir.mir.DFlag d c := by
      rw [mir_mir]
      exact f
    have hJ' : S.mir.ob c ∈ X := by
      rw [mir_ob hg (hX.1 hc)]
      exact hJ
    have hn : κ ≠ .jin c := by
      rintro rfl
      rw [Gate.jins_jin] at e
      omega
    obtain ⟨h1, _, h2⟩ := h.flag_inside' M.mir f' hc hJ' hn
    rw [mir_mir] at h2
    exact ⟨(mir_inn hg hX).1 h1, h2⟩

/-- **Lemma 6.6** for a pair of `S` and for two junctions. -/
theorem flip (hj : j = 0) (hi : S.Inn X p) (hs : s ∈ X) (hl : S.lk s ∈ X) (hf : S.Flp s)
    (hk : (S.Jn s ∧ S.Jn (S.lk s)) ∨ ∃ c, s = S.pv c ∧ S.FFlag d c ∧ S.target c ≠ p) :
    Reach r d S (S.flip r s) ∧ MinS r (S.flip r s) d X p 0 ∧ (S.flip r s).Inn X p := by
  have hX := h.ts M
  have hg := M.glued
  have hi' : (S.flip r s).Inn X p := (flip_inn M hf.1).2 hi
  rcases h with ⟨x, y, κ, h, rfl, rfl⟩ | ⟨x, y, κ, h, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, _⟩ := h.flip M hj hi hs hl hf (hk.imp_right Or.inl)
    exact ⟨h1, Or.inl ⟨x, y, κ, h2, h3, hj⟩, hi'⟩
  · obtain ⟨ln, o, hP⟩ := M.ok
    have e1 : (S.flip r s).mir = S.mir.flip r.mir s := mir_flip hP hf M.no_am
    have hk' : (S.mir.Jn s ∧ S.mir.Jn (S.mir.lk s)) ∨
        (∃ c, s = S.mir.pv c ∧ S.mir.FFlag d c ∧ S.mir.target c ≠ S.mir.org x) ∨
        ∃ c, s = S.mir.nx c ∧ S.mir.mir.FFlag d c ∧ S.mir.mir.target c ≠ S.mir.org x := by
      rcases hk with ⟨h1, h2⟩ | ⟨c, h1, f, h2⟩
      · exact Or.inl ⟨(mir_jn hg hf.1.1).2 h1, (mir_jn hg hf.1.2.1).2 h2⟩
      · refine Or.inr (Or.inr ⟨c, ?_, ?_, ?_⟩)
        · rw [mir_nx hg f.wt.1.1.1]
          exact h1
        · rw [mir_mir]
          exact f
        · rw [mir_mir]
          exact h2
    obtain ⟨h1, h2, h3, _⟩ := h.flip M.mir hj ((mir_inn hg hX).2 hi) hs hl
      ((mir_flp hg hf.1.1).2 hf) hk'
    rw [← e1] at h1 h2 h3
    have h4 := (Reach.of_mir hP M.no_am h1).1
    rw [mir_mir] at h4
    exact ⟨h4, Or.inr ⟨x, y, κ, h2, h3, hj⟩, hi'⟩

end
end MinS

end Reg
end VertexGuards
