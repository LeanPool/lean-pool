/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Flag

/-! # Critical pairs: the flip, the target, and the triangle behind `z p`

Lemma 4.9(b), Proposition 5.6(a), and Lemma 5.8. The letters
are those of `Flag`: `t = (z, a, b)`, `J = (z, a, p)`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K : Finset D} {i j l : ℕ} {G : Finset V}

/-- no loaded wall ends at the vertex `u` -/
def Bare (S : Reg D V) (u : V) : Prop := ∀ x ∈ S.A, S.org x = u ∨ S.dst x = u → S.dm x = 0

theorem Row.bare (M : Min r S d k) (R : S.Row z m ρ) :
    S.Bare z ↔ S.dm (ρ 0) = 0 ∧ S.dm (S.pv (ρ (m - 1))) = 0 := by
  have h := M.glued
  have hm := R.pos
  constructor
  · refine fun hb => ⟨hb _ (R.memA hm) (Or.inl (R.org_eq hm)), hb _ (h.pvA (R.memA (by omega)))
      (Or.inr ?_)⟩
    rw [h.dst_pv (R.memA (by omega)), R.org_eq (by omega)]
  · rintro ⟨h1, h2⟩ x hx hxz
    by_contra hd
    have hw : S.Wall x := ⟨hx, h.dmW x hx (Nat.pos_of_ne_zero hd)⟩
    rcases hxz with e | e
    · obtain ⟨i, hi, rfl⟩ := R.index hx e
      rw [(R.wall_iff h hi).1 hw] at hd
      exact hd h1
    · obtain ⟨i, hi, e1⟩ := R.index (h.nxA x hx) e
      have e2 : S.pv (ρ i) = x := by rw [e1, h.pv_nx hx]
      rw [(R.wall_pv_iff hi).1 (e2 ▸ hw)] at e2
      exact hd (e2 ▸ h2)

/-- no loaded wall ends at the apex of a plain triangle: Proposition 5.3(a) -/
theorem Min.bare (M : Min r S d k) (hz : 1 ≤ S.v0 z) : S.Bare z := by
  have h : ∃ x ∈ S.A, S.org x = z := by
    by_contra hc
    have : S.outs z = ∅ := by
      ext x
      rw [mem_outs]
      exact ⟨fun h => (hc ⟨x, h⟩).elim, fun h => (notMem_empty x h).elim⟩
    unfold v0 at hz
    rw [this, filter_empty, card_empty] at hz
    omega
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨m, ρ, R⟩ := M.exists_row hx
  refine (R.bare M).2 ?_
  by_contra hc
  have := M.wish_end R (by omega)
  omega

theorem v0_pos (hx : x ∈ S.A) (hw : S.Post (S.nx x)) : 1 ≤ S.v0 (S.org x) := by
  classical
  unfold v0
  exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_outs.2 ⟨hx, rfl⟩, hw⟩⟩

/-- `v0 u` is the number of walls without demand opposite `u` -/
theorem v0_posts (h : S.Glued) (u : V) [DecidablePred S.Post] [DecidableEq V] :
    S.v0 u = ((S.A.filter fun q => S.Post q).filter fun q => S.org (S.pv q) = u).card := by
  classical
  have e : ((S.A.filter fun q => S.Post q).filter fun q => S.org (S.pv q) = u) =
      ((S.outs u).filter fun x => S.Post (S.nx x)).image S.nx := by
    ext q
    simp only [mem_filter, mem_image, mem_outs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨S.pv q, ⟨⟨h.pvA h1, h3⟩, by rwa [h.nx_pv h1]⟩, h.nx_pv h1⟩
    · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨h.nxA x h1, h3⟩, by rwa [h.pv_nx h1]⟩
  rw [e, card_image_of_injOn]
  · unfold v0
    congr!
  · intro a ha b hb e
    exact h.nx_inj (mem_outs.1 (mem_filter.1 (mem_coe.1 ha)).1).1
      (mem_outs.1 (mem_filter.1 (mem_coe.1 hb)).1).1 e

/-! ## The flip of a flippable pair -/

section flip
variable (M : Min r S d k) (f : S.FFlag d c)
include M f

theorem FFlag.jn : S.Jn (S.nb c) ∧ d ∉ S.tri (S.nb c) :=
  M.T1 f.wt f.nd pv_mem_tri f.fl

/-- the flip of the link `z a` of a flippable pair is allowed -/
theorem FFlag.reach : Reach r d S (S.flip r (S.pv c)) := by
  have h := M.glued
  have hcA := f.wt.1.1.1
  obtain ⟨h1, h2⟩ := f.jn M
  refine .step .refl f.fl ?_
  rintro y (rfl | rfl)
  · refine ⟨by rw [h.tri_pv hcA]; exact f.nd, ?_, M.no_leaf _⟩
    rintro ⟨w, hw, hw0⟩
    rw [h.tri_pv hcA] at hw
    rw [f.wt.dm h hw] at hw0
    exact Nat.lt_irrefl 0 hw0
  · refine ⟨h2, ?_, M.no_leaf _⟩
    rintro ⟨w, hw, hw0⟩
    exact h.dmW w (h.tri_sub (f.wt.nbA) hw) hw0 (h1 w hw)

theorem FFlag.min : Min r (S.flip r (S.pv c)) d k := M.reach (f.reach M)

omit f in
theorem WT.six (hc : S.WT c) : S.Six (S.pv c) := by
  obtain ⟨ln, o, hP⟩ := M.ok
  exact hP.six hc.2.2

omit M f in
theorem flip_post : (S.flip r x).Post q ↔ S.Post q := by
  unfold Post
  rw [flip_wall_iff, flip_dm]

/-- Lemma 4.9(b): after the flip, `c` is the wall of a plain triangle with apex `p`. -/
theorem FFlag.wt' : (S.flip r (S.pv c)).WT c ∧
    (S.flip r (S.pv c)).pv c = S.pv (S.nb c) ∧
      (S.flip r (S.pv c)).nx c = S.s2 r (S.pv c) ∧
      (S.flip r (S.pv c)).org ((S.flip r (S.pv c)).pv c) = S.target c := by
  have h := M.glued
  have hcA := f.wt.1.1.1
  have H := f.wt.six M
  have e1 : (S.flip r (S.pv c)).nx c = S.s2 r (S.pv c) := by
    have := flip_nx_a (r := r) H
    rwa [h.nx_pv hcA] at this
  have e2 : (S.flip r (S.pv c)).pv c = S.pv (S.nb c) := by
    have := flip_pv_a (r := r) H
    rwa [h.nx_pv hcA] at this
  refine ⟨⟨flip_post.2 f.wt.1, ?_, ?_⟩, e2, e1, ?_⟩
  · rw [e1, flip_link]
    rcases S.s1_s2 r (S.pv c) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact f.wt.nb_link M
    · exact f.wt.2.2
  · rw [e2, flip_link]
    exact (f.jn M).1 _ pv_mem_tri
  · rw [e2]
    exact flip_org_e (r := r) H

/-- Lemma 4.9(b): the other new triangle is a junction. -/
theorem FFlag.jn' : (S.flip r (S.pv c)).Jn (S.nx (S.nb c)) := by
  have h := M.glued
  have H := f.wt.six M
  intro y hy
  rw [show S.nx (S.nb c) = S.nx (S.lk (S.pv c)) from rfl, flip_tri_c (r := r) H] at hy
  simp only [mem_insert, mem_singleton] at hy
  rw [flip_link]
  rcases hy with rfl | rfl | rfl
  · exact (f.jn M).1 _ nx_mem_tri
  · rcases S.s1_s2 r (S.pv c) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact f.wt.2.2
    · exact f.wt.nb_link M
  · rw [h.pv_pv f.wt.1.1.1]
    exact f.wt.2.1

/-- Proposition 5.6(a) for a flippable pair: no loaded wall ends at the target. -/
theorem FFlag.bare : S.Bare (S.target c) := by
  have h := M.glued
  have H := f.wt.six M
  obtain ⟨h1, _, _, h4⟩ := f.wt' M
  have M' := f.min M
  have h5 := M'.bare (z := S.target c) (by
    rw [← h4]
    refine v0_pos (M'.glued.pvA f.wt.1.1.1) ?_
    rw [M'.glued.nx_pv f.wt.1.1.1]
    exact h1.1)
  intro x hx he
  by_contra hd
  have hw : S.Wall x := ⟨hx, h.dmW x hx (Nat.pos_of_ne_zero hd)⟩
  obtain ⟨e1, e2⟩ := Reg.flip_wall (r := r) h f.wt.2.2 (M.ok.choose_spec.choose_spec.lk_not_mem_tri'
    (h.pvA f.wt.1.1.1) mem_tri_self f.wt.2.2) hw
  exact hd (h5 x hx (by rwa [e1, e2]))

end flip

/-! ## The target of a critical pair -/

/-- Proposition 5.6(a) for a reflex pair: no loaded wall ends at the target. -/
theorem DFlag.bare (M : Min r S d k) (f : S.DFlag d c) : S.Bare (S.target c) := by
  obtain ⟨m, ρ, R⟩ := M.exists_row (M.glued.pvA (f.wt.nbA))
  have R : S.Row (S.target c) m ρ := R
  obtain ⟨j, hj, hjJ⟩ := f.wt.place M R
  have W := f.windows M R hj hjJ
  have h3 := R.pos
  refine (R.bare M).2 ⟨?_, ?_⟩
  · rw [W.wish _ (Reg.mem_band.2 ⟨0, h3, Reg.mem_tri_self⟩), ite_eq_right (R.rho_not_wsh M h3)]
  · rw [W.wish _ (Reg.mem_band.2 ⟨m - 1, by omega, Reg.pv_mem_tri⟩),
      ite_eq_right (R.pv_not_wsh M (by omega))]

/-- **Lemma 5.8.** For a reflex pair, and for a flippable pair whose target is the apex
of no plain triangle, the triangle behind the side `z p` of `J` is a junction, too. -/
theorem Min.behind (M : Min r S d k)
    (f : S.DFlag d c ∨ (S.FFlag d c ∧ S.v0 (S.target c) = 0)) : S.Jn (S.lk (S.nx (S.nb c))) := by
  have h := M.glued
  have hc : S.WT c := f.elim (fun f => f.wt) fun f => f.1.wt
  have hJ : S.Jn (S.nb c) := f.elim (fun f => f.jn) fun f => (f.1.jn M).1
  have hb : S.Bare (S.target c) := f.elim (fun f => f.bare M) fun f => f.1.bare M
  have hbA := hc.nbA
  have hl : S.Link (S.nx (S.nb c)) := hJ _ nx_mem_tri
  set w := S.lk (S.nx (S.nb c)) with hw
  have hwA : w ∈ S.A := hl.2.1
  have o1 : S.org w = S.target c := h.org_lk hl
  have o2 : S.dst w = S.org (S.pv c) := by rw [hw, h.dst_lk hl, hc.org_nx_nb M]
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨l1, l2, l3, l4⟩ := hc.lines M hJ hP
  have hz : 1 ≤ S.v0 (S.org (S.pv c)) :=
    v0_pos (h.pvA hc.1.1.1) (by rw [h.nx_pv hc.1.1.1]; exact hc.1)
  intro y hy
  by_contra hn
  rcases Reg.mem_tri.1 hy with rfl | rfl | rfl
  · exact hn (hl.symm h)
  · -- the wall `z → w`: opposite `p`
    have hyA := h.nxA w hwA
    rcases Nat.eq_zero_or_pos (S.dm (S.nx w)) with h0 | h0
    · have hv := v0_pos hwA ⟨⟨hyA, hn⟩, h0⟩
      rw [o1] at hv
      rcases f with f | f
      · obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA (hc.nbA))
        have R : S.Row (S.target c) m ρ := R
        obtain ⟨j, hj, hjJ⟩ := hc.place M R
        have W := f.windows M R hj hjJ
        obtain ⟨_, h2, h3, _⟩ := W.nb j (mem_insert_self _ _)
        refine h3 (mem_insert_of_mem (mem_pst.2 ⟨h2, ?_⟩))
        have e : ρ (j + 1) = w := by
          rw [(R.step j h2).2, Reg.rot, f.pv_place M hjJ]
        rw [e]
        exact ⟨⟨hyA, hn⟩, h0⟩
      · omega
    · exact (Nat.ne_of_gt h0) (M.bare hz _ hyA (Or.inl o2))
  · -- the wall `w → p`: opposite `z`
    have hyA := h.pvA hwA
    rcases Nat.eq_zero_or_pos (S.dm (S.pv w)) with h0 | h0
    · obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hc.1.1.1)
      obtain ⟨i, hi, ei⟩ := R.index (h.pvA hc.1.1.1) rfl
      obtain ⟨i', hi', ei'⟩ := R.index (h.nxA w hwA) o2
      have e1 : S.nx (ρ i) = c := by rw [ei, h.nx_pv hc.1.1.1]
      have e2 : S.nx (ρ i') = S.pv w := by rw [ei']; rfl
      have h1 := (M.one_line hP R i (mem_pst.2 ⟨hi, e1.symm ▸ hc.1⟩)).2 i'
        (mem_pst.2 ⟨hi', e2.symm ▸ ⟨⟨hyA, hn⟩, h0⟩⟩)
      rw [e1, e2, ← hP.wall _ ⟨hyA, hn⟩, h.dst_pv hwA, o1] at h1
      exact l2 h1.symm
    · refine (Nat.ne_of_gt h0) (hb _ hyA (Or.inr ?_))
      rw [h.dst_pv hwA, o1]

end Reg
end VertexGuards
