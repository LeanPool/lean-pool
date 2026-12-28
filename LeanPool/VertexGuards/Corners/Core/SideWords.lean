/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideCap

/-! # More words for critical pairs and fragments

Names for the triangles near a critical pair (`ob`, `apex`, `HasWT`, `Idle`, `Turned`), `MinS` (a
smallest fragment of `S` or of its mirror image), the mirror image of all these words, and
Lemma 4.7 in the form in which it produces critical pairs.

**The picture of a critical pair.** `c : a → b` is the wall of the plain triangle `t` with apex
`z = apex c`; its links are `nx c : b → z` and `pv c : z → a`. Behind `pv c` lies `J` with the sides
`nb c : a → z`, `nx (nb c) : z → p`, `pv (nb c) : p → a`, where `p = target c`. Behind `nx c` lies
`t'` with the side `ob c : z → b`. The triangle behind `p a` has the side `lk (pv (nb c)) : a → p`
and the side `frt c : u → a`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

/-! ## More words -/
section Words
variable {D V : Type}

/-- the side `z → b` of the triangle `t'` behind `nx c` -/
def ob (S : Reg D V) (c : D) : D := S.lk (S.nx c)
/-- the vertex opposite the side `c` -/
def apex (S : Reg D V) (c : D) : V := S.org (S.pv c)
/-- the side `u → a` of the triangle behind `p a`; in `FrontBeside` it is the loaded wall -/
def frt (S : Reg D V) (c : D) : D := S.pv (S.lk (S.pv (S.nb c)))

variable [DecidableEq D]

/-- the triangle of `x` is plain -/
def HasWT (S : Reg D V) (x : D) : Prop := ∃ c ∈ S.tri x, S.WT c

/-- `v(u) = 0` in the paper: `u` is the apex of no plain triangle, and no loaded wall ends there -/
def Idle (S : Reg D V) (v : V) : Prop := S.v0 v = 0 ∧ S.Bare v

/-- The result `T` of the flip of `z a` in a flippable pair, as in Lemma 4.9(b): the
plain triangle `V` with the wall `c` and the apex `p`, beside it the junction `N`; the number of
plain triangles with apex `p` goes up by 1, that with apex `z` goes down by 1, and outside of `t`
and `J` nothing changes. -/
structure Turned (S T : Reg D V) (c : D) : Prop where
  wt : T.WT c
  apex : T.apex c = S.target c
  /-- the neighbor of `V` behind `p a` is the old neighbor of `J` behind `p a`, with the same third
  side -/
  nb : T.nb c = S.lk (S.pv (S.nb c))
  frt : T.pv (T.nb c) = S.frt c
  /-- the other neighbor of `V` is the junction `N` -/
  jn : T.Jn (T.ob c)
  up : T.v0 (S.target c) = S.v0 (S.target c) + 1
  down : T.v0 (S.apex c) + 1 = S.v0 (S.apex c)
  oth : ∀ v, v ≠ S.target c → v ≠ S.apex c → T.v0 v = S.v0 v
  out : Same (S.A \ (S.tri c ∪ S.tri (S.nb c))) S T

/-- **A smallest fragment of `S` or of its mirror image**, with center `p`; `j` is 1 for a `Z`,
otherwise 0. -/
def MinS (r : Rule V) (S : Reg D V) (d : D) (X : Finset D) (p : V) (j : ℕ) : Prop :=
  (∃ x y κ, MinSide r S d X x y κ ∧ S.org x = p ∧ κ.jins = j) ∨
    ∃ x y κ, MinSide r.mir S.mir d X x y κ ∧ S.mir.org x = p ∧ κ.jins = j

end Words

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' s q q' x y : D} {k : ℕ}
  {ln : V → ℕ} {o : ℕ} {u v z p : V} {X : Finset D} {κ : Gate D} {j : ℕ}

/-! ## Small facts about reflex links, demands, and critical pairs -/

/-- Lemma 5.5 for two plain triangles with the same apex: their walls lie on one
boundary curve, and the apex lies on another one. -/
theorem Min.one_line' (M : Min r S d k) (hP : S.Piece ln o) (hc : S.Post c) (hc' : S.Post c')
    (e : S.apex c' = S.apex c) :
    ln (S.org c) = ln (S.org c') ∧ ln (S.org c) ≠ ln (S.apex c) := by
  have h := M.glued
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hc.1.1)
  obtain ⟨i, hi, ei⟩ := R.index (h.pvA hc.1.1) rfl
  obtain ⟨l, hl, el⟩ := R.index (h.pvA hc'.1.1) e
  have e1 : S.nx (ρ i) = c := by rw [ei, h.nx_pv hc.1.1]
  have e2 : S.nx (ρ l) = c' := by rw [el, h.nx_pv hc'.1.1]
  obtain ⟨h1, h2⟩ := M.one_line hP R i (mem_pst.2 ⟨hi, by rw [e1]; exact hc⟩)
  have h3 := h2 l (mem_pst.2 ⟨hl, by rw [e2]; exact hc'⟩)
  rw [e1] at h1
  rw [e1, e2] at h3
  exact ⟨h3, h1⟩

/-- no loaded wall starts where a loaded wall ends -/
theorem Min.wish_apart (M : Min r S d k) (hq : q ∈ S.A) (h1 : 0 < S.dm q) (hq' : q' ∈ S.A)
    (h2 : 0 < S.dm q') : S.dst q ≠ S.org q' := by
  intro e
  have h := M.glued
  have w1 : S.Wall q := ⟨hq, h.dmW q hq h1⟩
  have w2 : S.Wall q' := ⟨hq', h.dmW q' hq' h2⟩
  obtain ⟨m, ρ, R⟩ := M.exists_row hq'
  obtain ⟨i, hi, ei⟩ := R.index hq' rfl
  obtain ⟨l, hl, el⟩ := R.index (h.nxA q hq) e
  have ep : S.pv (ρ l) = q := by rw [el, h.pv_nx hq]
  have e1 : i = 0 := (R.wall_iff h hi).1 (by rw [ei]; exact w2)
  have e2 : l = m - 1 := (R.wall_pv_iff hl).1 (by rw [ep]; exact w1)
  have h3 := M.one_wish R
  subst e1 e2
  rw [ei, ep] at h3
  omega

/-- a link is flippable, or it is reflex at exactly one end -/
theorem mk_cases (hP : S.Piece ln o) (hl : S.Link x) :
    (S.Flp x ∧ ¬ S.Mk x ∧ ¬ S.Mk (S.lk x)) ∨ (S.Mk x ∧ ¬ S.Mk (S.lk x) ∧ ¬ S.Flp x) ∨
      (¬ S.Mk x ∧ S.Mk (S.lk x) ∧ ¬ S.Flp x) := by
  have h := hP.toGlued
  have hn : ¬ (S.Mk x ∧ S.Mk (S.lk x)) := by
    rintro ⟨h1, h2⟩
    have a1 := h1.2
    have a2 := h2.2
    rw [h.lk2 x hl.1] at a2
    have b1 := hP.sum1 x hl.1
    have b2 := hP.sum1 (S.lk x) hl.2.1
    have c1 := hP.pos _ (h.pvA hl.1)
    have c2 := hP.pos _ (h.pvA hl.2.1)
    linarith
  by_cases h1 : S.Mk x
  · exact Or.inr (Or.inl ⟨h1, fun h2 => hn ⟨h1, h2⟩, fun f => f.2.1 h1⟩)
  · by_cases h2 : S.Mk (S.lk x)
    · exact Or.inr (Or.inr ⟨h1, h2, fun f => f.2.2 h2⟩)
    · exact Or.inl ⟨⟨hl, h1, h2⟩, h1, h2⟩

/-- `t` is plain, `J` is a junction, and neither of them is the root -/
theorem Min.flag_jn (M : Min r S d k) (f : S.FFlag d c ∨ S.DFlag d c) :
    S.WT c ∧ S.Jn (S.nb c) ∧ d ∉ S.tri c ∧ d ∉ S.tri (S.nb c) :=
  f.elim (fun f => ⟨f.wt, (f.jn M).1, f.nd, (f.jn M).2⟩) fun f => ⟨f.wt, f.jn, f.nd, f.nj⟩

/-- **Proposition 5.6(a).** No loaded wall ends at the target of a critical pair. -/
theorem Min.target_bare (M : Min r S d k) (f : S.FFlag d c ∨ S.DFlag d c) :
    S.Bare (S.target c) := f.elim (fun f => f.bare M) fun f => f.bare M

/-- so if the target `p` is the apex of no plain triangle, then `v(p) = 0` -/
theorem Min.target_idle (M : Min r S d k) (f : S.FFlag d c ∨ S.DFlag d c)
    (h : S.v0 (S.target c) = 0) : S.Idle (S.target c) := ⟨h, M.target_bare f⟩

/-- the vertices `z`, `a`, `b`, `p` of a critical pair are pairwise different -/
theorem Min.flag_names (M : Min r S d k) (f : S.FFlag d c ∨ S.DFlag d c) :
    S.target c ≠ S.apex c ∧ S.target c ≠ S.org c ∧ S.target c ≠ S.dst c ∧ S.apex c ≠ S.org c ∧
      S.apex c ≠ S.dst c ∧ S.org c ≠ S.dst c := by
  obtain ⟨hc, hj, _, _⟩ := M.flag_jn f
  obtain ⟨n1, n2, n3⟩ := M.corners hc.1.1.1
  have t := fun x hx => hc.target_not M hj (x := x) hx
  exact ⟨(t _ pv_mem_tri).symm, (t _ mem_tri_self).symm, (t _ nx_mem_tri).symm, n3, n2.symm, n1⟩

/-! ## The mirror image -/

theorem mir_nb (h : S.Glued) (hc : c ∈ S.A) : S.mir.nb c = S.ob c := by
  change S.mir.lk (S.mir.pv c) = _
  rw [mir_pv h hc]
  rfl
theorem mir_ob (h : S.Glued) (hc : c ∈ S.A) : S.mir.ob c = S.nb c := by
  change S.mir.lk (S.mir.nx c) = _
  rw [mir_nx h hc]
  rfl
theorem mir_apex (h : S.Glued) (hc : c ∈ S.A) : S.mir.apex c = S.apex c := mir_org_pv h hc

theorem mir_jn (h : S.Glued) (hx : x ∈ S.A) : S.mir.Jn x ↔ S.Jn x := by
  unfold Jn
  rw [mir_tri h hx]
  exact Iff.rfl

theorem mir_hasWT (h : S.Glued) (hx : x ∈ S.A) : S.mir.HasWT x ↔ S.HasWT x := by
  unfold HasWT
  rw [mir_tri h hx]
  exact exists_congr fun c => and_congr_right fun hc => mir_wt h (h.tri_sub hx hc)

theorem mir_v0 (M : Min r S d k) (v : V) : S.mir.v0 v = S.v0 v := by
  classical
  have h := M.glued
  rw [v0_posts M.mir.glued, v0_posts h]
  congr 1
  ext q
  simp only [mem_filter, mir_A]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [mir_org_pv h h1] at h3
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [← mir_org_pv h h1] at h3
    exact ⟨⟨h1, h2⟩, h3⟩

theorem mir_bare (h : S.Glued) (v : V) : S.mir.Bare v ↔ S.Bare v := by
  constructor
  · intro k x hx hv
    refine k x hx ?_
    rw [mir_org h hx, mir_dst h hx]
    exact hv.symm
  · intro k x hx hv
    have hx' : x ∈ S.A := hx
    rw [mir_org h hx', mir_dst h hx'] at hv
    exact k x hx' hv.symm

theorem mir_idle (M : Min r S d k) (v : V) : S.mir.Idle v ↔ S.Idle v := by
  unfold Idle
  rw [mir_v0 M, mir_bare M.glued]

theorem mir_capWish (M : Min r S d k) (hx : x ∈ S.A) : S.mir.CapWish x ↔ S.CapWish x := by
  have h := M.glued
  unfold CapWish
  refine and_congr_right fun hw => ?_
  have hw' : S.Wall x := ⟨hx, h.dmW x hx hw⟩
  obtain ⟨l1, l2⟩ := M.links_of_wall hw'
  have e1 : S.mir.pv (S.mir.lk (S.mir.pv x)) = S.nx (S.lk (S.nx x)) := by
    rw [mir_pv h hx, mir_lk, mir_pv h l1.2.1]
  have e2 : S.mir.nx (S.mir.lk (S.mir.nx x)) = S.pv (S.lk (S.pv x)) := by
    rw [mir_nx h hx, mir_lk, mir_nx h l2.2.1]
  rw [e1, e2, mir_wt h (h.nxA _ l1.2.1), mir_wt h (h.pvA l2.2.1)]
  exact And.comm

theorem mir_freeWish (M : Min r S d k) (hx : x ∈ S.A) : S.mir.FreeWish x ↔ S.FreeWish x := by
  unfold FreeWish
  rw [mir_capWish M hx]
  exact Iff.rfl

theorem mir_name (h : S.Glued) (hX : S.TSet X) :
    (∃ z ∈ X, S.mir.org z = v) ↔ ∃ z ∈ X, S.org z = v := by
  constructor
  · rintro ⟨z, hz, e⟩
    rw [mir_org h (hX.1 hz)] at e
    exact ⟨S.nx z, hX.2 z hz, e⟩
  · rintro ⟨z, hz, e⟩
    refine ⟨S.pv z, hX.pv_mem hz, ?_⟩
    rw [mir_org h (hX.1 (hX.pv_mem hz)), h.dst_pv (hX.1 hz)]
    exact e

/-- `MinS` says the same for `S` and for its mirror image -/
theorem mir_minS : MinS r.mir S.mir d X p j ↔ MinS r S d X p j := by
  unfold MinS
  rw [mir_mir, Rule.mir_mir]
  exact Or.comm

/-- a smallest fragment of `S` in the sense of `MinS` -/
theorem MinSide.minS (h : MinSide r S d X x y κ) : MinS r S d X (S.org x) κ.jins :=
  Or.inl ⟨x, y, κ, h, rfl, rfl⟩

/-! ## Where critical pairs come from -/

/-- **Lemma 4.7(a)**: a flippable link of a plain triangle that is not the root gives a
flippable pair, of `S` for the link `pv c` or of the mirror image for the link `nx c`. -/
theorem Min.turn_flag (M : Min r S d k) (hc : S.WT c) (hd : d ∉ S.tri c) :
    (S.Flp (S.pv c) → S.FFlag d c) ∧ (S.Flp (S.nx c) → S.mir.FFlag d c) := by
  have h := M.glued
  have hcA := hc.1.1.1
  refine ⟨fun f => ⟨hc, hd, f⟩, fun f => ⟨(mir_wt h hcA).2 hc, ?_, ?_⟩⟩
  · rw [mir_tri h hcA]
    exact hd
  · rw [mir_pv h hcA, mir_flp h (h.nxA c hcA)]
    exact f

/-- **Lemma 4.7(b)**: if `t` is reflex and not the root, it belongs to a reflex pair, of
`S` or of the mirror image, or both its neighbors are junctions and not the root. -/
theorem Min.two_marks (M : Min r S d k) (hc : S.WT c) (hd : d ∉ S.tri c) (h1 : S.Mk (S.pv c))
    (h2 : S.Mk (S.ob c)) :
    S.DFlag d c ∨ S.mir.DFlag d c ∨
      (S.Jn (S.nb c) ∧ d ∉ S.tri (S.nb c)) ∧ S.Jn (S.ob c) ∧ d ∉ S.tri (S.ob c) := by
  have h := M.glued
  have hcA := hc.1.1.1
  by_cases k1 : S.Jn (S.nb c) ∧ d ∉ S.tri (S.nb c)
  · by_cases k2 : S.Jn (S.ob c) ∧ d ∉ S.tri (S.ob c)
    · exact Or.inr (Or.inr ⟨k1, k2⟩)
    · exact Or.inl ⟨hc, hd, h1, h2, k1.1, k1.2, k2⟩
  · refine Or.inr (Or.inl ?_)
    have k2 : S.Jn (S.ob c) ∧ d ∉ S.tri (S.ob c) := (M.T2 hc hd h1 h2).resolve_left k1
    have a1 : S.ob c ∈ S.A := hc.2.1.2.1
    have a2 : S.nb c ∈ S.A := hc.2.2.2.1
    refine ⟨(mir_wt h hcA).2 hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mir_tri h hcA]
      exact hd
    · rw [mir_pv h hcA, mir_mk h (h.nxA c hcA)]
      exact h2
    · rw [mir_nx h hcA, mir_lk, mir_mk_lk h hc.2.2]
      exact h1
    · rw [mir_nb h hcA, mir_jn h a1]
      exact k2.1
    · rw [mir_nb h hcA, mir_tri h a1]
      exact k2.2
    · rw [mir_nx h hcA, mir_lk, mir_jn h (show S.lk (S.pv c) ∈ S.A from a2),
        mir_tri h (show S.lk (S.pv c) ∈ S.A from a2)]
      exact k1

end Reg
end VertexGuards
