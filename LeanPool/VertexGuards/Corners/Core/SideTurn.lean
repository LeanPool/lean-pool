/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideFlip
public import LeanPool.VertexGuards.Corners.Core.SideWords

/-! # The two kinds of flips

Lemma 4.9: the flip of the link `z a` of a flippable pair (`FFlag.turn`), and the flip
of a link between two junctions (`Min.flip_jns`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c s : D} {k : ℕ} {x y q e : D}
  {z u v : V} {X : Finset D}

/-! ## The link of a flippable pair -/

/-- the triangle behind the side `p a` of `J` is neither `t` nor `J` -/
theorem WT.over_out (M : Min r S d k) (hc : S.WT c) (hj : S.Jn (S.nb c)) :
    S.lk (S.pv (S.nb c)) ∉ S.tri c ∧ S.lk (S.pv (S.nb c)) ∉ S.tri (S.nb c) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hbA := hc.nbA
  have l1 := hj _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  refine ⟨fun h1 => ?_, hP.lk_not_mem_tri' hbA Reg.pv_mem_tri l1⟩
  have h2 := hc.target_not M hj ((h.tset_tri hc.1.1.1).2 _ h1)
  exact h2 (h.dst_lk l1)

/-- after the flip, the apex of the plain triangle with the wall `c` is the target, and all others
keep their apex -/
theorem FFlag.apexes (M : Min r S d k) (f : S.FFlag d c) (hq : S.Post q) :
    (S.flip r (S.pv c)).org ((S.flip r (S.pv c)).pv q) =
      if q = c then S.target c else S.org (S.pv q) := by
  have h := M.glued
  split_ifs with e
  · rw [e]
    exact (f.wt' M).2.2.2
  · refine flip_apex M f.wt.2.2 hq.1.1 (fun h1 => ?_) fun h1 => hq.1.2 ((f.jn M).1 q h1)
    rw [h.tri_pv f.wt.1.1.1] at h1
    rcases Reg.mem_tri.1 h1 with e1 | e1 | e1
    · exact e e1
    · exact hq.1.2 (e1 ▸ f.wt.2.1)
    · exact hq.1.2 (e1 ▸ f.wt.2.2)

/-- the numbers of plain triangles with a given apex after the flip: one more at the target, one
less at the old apex, all others as before -/
theorem FFlag.v0s (M : Min r S d k) (f : S.FFlag d c) :
    (S.flip r (S.pv c)).v0 (S.target c) = S.v0 (S.target c) + 1 ∧
      (S.flip r (S.pv c)).v0 (S.org (S.pv c)) + 1 = S.v0 (S.org (S.pv c)) ∧
      ∀ v, v ≠ S.target c → v ≠ S.org (S.pv c) → (S.flip r (S.pv c)).v0 v = S.v0 v := by
  classical
  have h := M.glued
  have h' := (f.min M).glued
  have hcA := f.wt.1.1.1
  have hzp : S.org (S.pv c) ≠ S.target c := f.wt.target_not M (f.jn M).1 Reg.pv_mem_tri
  set T := S.flip r (S.pv c) with hT
  have e0 : (T.A.filter fun q => T.Post q) = S.A.filter fun q => S.Post q := by
    ext q
    rw [mem_filter, mem_filter, hT, flip_post]
    exact Iff.rfl
  have hcP : c ∈ S.A.filter fun q => S.Post q := mem_filter.2 ⟨hcA, f.wt.1⟩
  have key : ∀ q ∈ S.A.filter (fun q => S.Post q), T.org (T.pv q) =
      if q = c then S.target c else S.org (S.pv q) := fun q hq =>
    f.apexes M (mem_filter.1 hq).2
  simp only [v0_posts h', v0_posts h, e0]
  clear e0
  generalize (S.A.filter fun q => S.Post q) = P at *
  refine ⟨?_, ?_, ?_⟩
  · rw [ ← card_insert_of_notMem (a := c)]
    · congr 1
      ext q
      rw [mem_filter, mem_insert, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rw [key q h1] at h2
        split_ifs at h2 with e
        · exact Or.inl e
        · exact Or.inr ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hcP, by rw [key _ hcP, ite_eq_left rfl]⟩
        · have hne : q ≠ c := fun e => hzp (e ▸ h2)
          exact ⟨h1, by rw [key q h1, ite_eq_right hne, h2]⟩
    · exact fun h1 => hzp (mem_filter.1 h1).2
  · rw [← card_insert_of_notMem (a := c)]
    · congr 1
      ext q
      rw [mem_insert, mem_filter, mem_filter]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hcP, rfl⟩
        · refine ⟨h1, ?_⟩
          rw [key q h1] at h2
          split_ifs at h2 with e
          · exact (hzp h2.symm).elim
          · exact h2
      · rintro ⟨h1, h2⟩
        by_cases e : q = c
        · exact Or.inl e
        · exact Or.inr ⟨h1, by rw [key q h1, ite_eq_right e, h2]⟩
    · intro h1
      have h2 := (mem_filter.1 h1).2
      rw [key c hcP, ite_eq_left rfl] at h2
      exact hzp h2.symm
  · intro v v1 v2
    congr 1
    ext q
    rw [mem_filter, mem_filter]
    refine and_congr_right fun h1 => ?_
    rw [key q h1]
    split_ifs with e
    · rw [e]
      exact ⟨fun h2 => (v1 h2.symm).elim, fun h2 => (v2 h2.symm).elim⟩
    · exact Iff.rfl

/-- outside the two flipped triangles nothing changes -/
theorem flip_same :
    Same (S.A \ (S.tri s ∪ S.tri (S.lk s))) S (S.flip r s) := by
  have key : ∀ x ∈ S.A \ (S.tri s ∪ S.tri (S.lk s)), x ∉ S.tri s ∧ x ∉ S.tri (S.lk s) :=
    fun x hx => not_or.1 fun h1 => (mem_sdiff.1 hx).2 (mem_union.2 h1)
  exact ⟨fun x hx => (flip_out (key x hx).1 (key x hx).2).1, fun _ _ => rfl,
    fun x hx => (flip_out (key x hx).1 (key x hx).2).2.1,
    fun x hx => (flip_out (key x hx).1 (key x hx).2).2.2, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Lemma 4.9(b)**: the flip of a flippable pair gives what `Turned` describes. -/
theorem FFlag.turn (M : Min r S d k) (f : S.FFlag d c) : S.Turned (S.flip r (S.pv c)) c := by
  have h := M.glued
  have H := f.wt.six M
  have hcA := f.wt.1.1.1
  obtain ⟨h1, h2, h3, h4⟩ := f.wt' M
  obtain ⟨j1, j2⟩ := f.jn M
  have M' := f.min M
  obtain ⟨n1, n2⟩ := f.wt.over_out M j1
  obtain ⟨v1, v2, v3⟩ := f.v0s M
  have l1 := j1 _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  have e1 : (S.flip r (S.pv c)).nb c = S.lk (S.pv (S.nb c)) := by
    change S.lk ((S.flip r (S.pv c)).pv c) = _
    rw [h2]
  refine ⟨h1, h4, e1, ?_, ?_, v1, v2, v3, ?_⟩
  · rw [e1]
    refine flip_pv_out h H l1.2.1 ?_ n2
    rwa [h.tri_pv hcA]
  · have k1 : S.s1 r (S.pv c) ∈ (S.flip r (S.pv c)).tri (S.nx (S.nb c)) := by
      change _ ∈ (S.flip r (S.pv c)).tri (S.nx (S.lk (S.pv c)))
      rw [flip_tri_c H]
      simp
    have k2 : (S.flip r (S.pv c)).ob c = S.s1 r (S.pv c) := by
      change S.lk ((S.flip r (S.pv c)).nx c) = _
      rw [h3]
      rcases S.s1_s2 r (S.pv c) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2]
      exact h.lk2 _ (h.pvA hcA)
    have k3 := M'.glued.tri_eq (show S.nx (S.nb c) ∈ S.A from h.nxA _ (f.wt.nbA)) k1
    unfold Jn
    rw [k2, k3]
    exact f.jn' M
  · have := flip_same (S := S) (r := r) (s := S.pv c)
    rwa [h.tri_pv hcA] at this

/-! ## The link between two junctions -/

/-- **Lemma 4.9(a).** A flippable link between two junctions that are not the root: the
flip is allowed, the two new triangles are junctions, and every vertex is the apex of as many plain
triangles as before. Outside the two triangles nothing changes. -/
theorem Min.flip_jns (M : Min r S d k) (hs : S.Flp s) (h1 : S.Jn s) (h2 : S.Jn (S.lk s))
    (d1 : d ∉ S.tri s) (d2 : d ∉ S.tri (S.lk s)) :
    Reach r d S (S.flip r s) ∧ (∀ v, (S.flip r s).v0 v = S.v0 v) ∧
      (∀ x ∈ S.tri s ∪ S.tri (S.lk s), (S.flip r s).Jn x) ∧
      Same (S.A \ (S.tri s ∪ S.tri (S.lk s))) S (S.flip r s) := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have E := hP.six hs.1
  have hr := M.reach_jn (r := r) hs h1 h2 d1 d2
  have h' := (M.reach hr).glued
  refine ⟨hr, fun v => ?_, fun x hx y hy => ?_, flip_same⟩
  · rw [v0_posts h', v0_posts h]
    congr 1
    ext q
    rw [mem_filter, mem_filter, mem_filter, mem_filter, flip_post]
    refine and_congr_right fun ⟨h3, h4⟩ => ?_
    rw [flip_apex M hs.1 h3 (fun h5 => h4.1.2 (h1 q h5)) fun h5 => h4.1.2 (h2 q h5)]
  · have hK : S.TSet (S.tri s ∪ S.tri (S.lk s)) :=
      (h.tset_tri hs.1.1).union (h.tset_tri hs.1.2.1)
    have hK' := flip_tset (r := r) hK (mem_union_left _ Reg.mem_tri_self)
      (mem_union_right _ Reg.mem_tri_self)
    rw [flip_link]
    rcases mem_union.1 (hK'.tri_sub hx hy) with h3 | h3
    · exact h1 y h3
    · exact h2 y h3

end Reg
end VertexGuards
