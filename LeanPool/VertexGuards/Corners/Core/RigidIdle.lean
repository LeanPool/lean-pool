/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidFB

/-! # Rigid fragments: the exception is a vertex

The rest of the proof of Lemma 9.7. The counts are in `RigidFA` and `RigidFB`, the flip
between two junctions in `RigidLink`. This file shows that a flippable pair in `X` is the only
critical pair
in `X` (`MinS.one_flag`). By `Min.idle_out` and `Min.idle_out'`, another critical pair with the
same target
does not touch the two triangles of the flip. So it is still a critical pair after the flip. But
then its
target is the apex of a plain triangle, and `MinS.keep_wish` gives an exceptional wall, a
contradiction. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' s s' u x y : D} {k : ℕ}
  {X : Finset D} {p v c₁ c₂ : V} {A : Finset V}

/-! ## 1. Two critical pairs with the same target -/

/-- the target of a critical pair of the mirror image, in terms of `S` -/
theorem idle_mir_target (h : S.Glued) (hc : c ∈ S.A) (ho : S.ob c ∈ S.A) :
    S.mir.target c = S.org (S.pv (S.ob c)) := by
  change S.mir.org (S.mir.pv (S.mir.nb c)) = _
  rw [mir_nb h hc, mir_org_pv h ho]

/-- a plain triangle has only one wall -/
theorem WT.idle_only (hw : S.WT c) (hx : x ∈ S.tri c) (hn : ¬ S.Link x) : x = c := by
  rcases mem_tri.1 hx with e | e | e
  · exact e
  · exact (hn (by rw [e]; exact hw.2.1)).elim
  · exact (hn (by rw [e]; exact hw.2.2)).elim

/-- **Proposition 5.3(b)**: two walls that are not loaded and lie opposite the same vertex do not
belong to neighboring triangles -/
theorem Min.idle_posts_apart (M : Min r S d k) (hw : S.WT c) (hw' : S.Post c')
    (e : S.pv c' = S.ob c) : False := by
  have h := M.glued
  have hcA := hw.1.1.1
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hcA)
  obtain ⟨i, hi, ei⟩ := R.index (h.pvA hcA) rfl
  have h1 : i + 1 < m := by
    by_contra h2
    have h3 : i = m - 1 := by omega
    have h4 := (R.wall_pv_iff hi).2 h3
    rw [ei, h.pv_pv hcA] at h4
    exact h4.2 hw.2.1
  have e2 : S.pv (ρ i) = S.nx c := by rw [ei, h.pv_pv hcA]
  have e1 : ρ (i + 1) = S.pv c' :=
    (R.succ h1).trans ((congrArg S.lk e2).trans e.symm)
  have hv : 1 ≤ S.v0 (S.org (S.pv c)) :=
    v0_pos (h.pvA hcA) (by rw [h.nx_pv hcA]; exact hw.1)
  have p1 : i ∈ S.pst m ρ := mem_pst.2 ⟨hi, by rw [ei, h.nx_pv hcA]; exact hw.1⟩
  have p2 : i + 1 ∈ S.pst m ρ := mem_pst.2 ⟨h1, by rw [e1, h.nx_pv hw'.1.1]; exact hw'⟩
  exact ((M.chain R hv).nb i p1).2.2.1 p2

/-- two plain triangles that are neighbors of the same junction and have the same target are equal
-/
theorem Min.idle_same (M : Min r S d k) (hw : S.WT c) (hw' : S.WT c')
    (e : S.target c' = S.target c) (h1 : S.nb c' ∈ S.tri (S.nb c)) : c' = c := by
  have h := M.glued
  have hbA := hw.nbA
  have hbA' := hw'.nbA
  have hcA := hw.1.1.1
  have hcA' := hw'.1.1.1
  have e1 : S.tri (S.nb c') = S.tri (S.nb c) := h.tri_eq hbA h1
  have h2 : S.pv (S.nb c') ∈ S.tri (S.pv (S.nb c)) := by
    rw [h.tri_pv hbA, ← e1]
    exact pv_mem_tri
  have e2 : S.pv (S.nb c') = S.pv (S.nb c) :=
    h.one_at (fun x hx => M.ends_ne hx) (h.pvA hbA) h2 e
  have e3 : S.nb c' = S.nb c :=
    (h.nx_pv hbA').symm.trans ((congrArg S.nx e2).trans (h.nx_pv hbA))
  have e4 : S.pv c' = S.pv c := h.lk_inj (h.pvA hcA') (h.pvA hcA) e3
  exact (h.nx_pv hcA').symm.trans ((congrArg S.nx e4).trans (h.nx_pv hcA))

/-- **Another critical pair `c'` with the same target** does not touch the two triangles of the
flip of the
flippable pair `c`; first step in the proof of Lemma 9.7 -/
theorem Min.idle_out (M : Min r S d k) (f : S.FFlag d c) (f' : S.FFlag d c' ∨ S.DFlag d c')
    (e : S.target c' = S.target c) (hne : c' ≠ c) :
    c' ∉ S.tri c ∪ S.tri (S.nb c) ∧ S.nb c' ∉ S.tri c ∪ S.tri (S.nb c) ∧
      (S.DFlag d c' → S.ob c' ∉ S.tri c ∪ S.tri (S.nb c)) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hw := f.wt
  obtain ⟨hw', hj', -, -⟩ := M.flag_jn f'
  obtain ⟨hj, hd⟩ := f.jn M
  have hcA := hw.1.1.1
  have hcA' := hw'.1.1.1
  have hbA := hw.nbA
  have hbA' := hw'.nbA
  have n1 : c' ∉ S.tri c ∪ S.tri (S.nb c) := by
    intro h1
    rcases Finset.mem_union.1 h1 with h2 | h2
    · exact hne (hw.idle_only h2 hw'.1.1.2)
    · exact hw'.1.1.2 (hj _ h2)
  have n2 : S.nb c' ∉ S.tri c ∪ S.tri (S.nb c) := by
    intro h1
    rcases Finset.mem_union.1 h1 with h2 | h2
    · exact hw.1.1.2 (hj' _ (h.mem_tri_symm hcA h2))
    · exact hne (M.idle_same hw hw' e h2)
  refine ⟨n1, n2, fun g h1 => ?_⟩
  have lo : S.Link (S.ob c') := hw'.2.1.symm h
  rcases Finset.mem_union.1 h1 with h2 | h2
  · rcases mem_tri.1 h2 with e1 | e1 | e1
    · exact hw.1.1.2 (e1 ▸ lo)
    · -- the triangles of `c` and `c'` have the common link `b z`: after the flip two links join
      -- `b` and the target
      have M' := f.min M
      obtain ⟨t1, t2, t3, t4⟩ := f.wt' M
      have H := hw.six M
      have hK : S.TSet (S.tri c ∪ S.tri (S.nb c)) := (h.tset_tri hcA).union (h.tset_tri hbA)
      have k1 : S.pv c ∈ S.tri c ∪ S.tri (S.nb c) := Finset.mem_union_left _ pv_mem_tri
      have k2 : S.lk (S.pv c) ∈ S.tri c ∪ S.tri (S.nb c) := Finset.mem_union_right _ mem_tri_self
      have m1 : S.nx (S.nb c') ∉ S.tri c ∪ S.tri (S.nb c) := fun h3 => n2 (by
        have h4 := hK.pv_mem h3
        rwa [h.pv_nx hbA'] at h4)
      have m2 : S.pv (S.nb c') ∉ S.tri c ∪ S.tri (S.nb c) := fun h3 => n2 (by
        have h4 := hK.2 _ h3
        rwa [h.nx_pv hbA'] at h4)
      obtain ⟨a1, _, _, a4, _⟩ := flip_dart (r := r) h H hK k1 k2 (h.nxA _ hbA') m1
      obtain ⟨_, _, _, b4, _⟩ := flip_dart (r := r) h H hK k1 k2 (h.pvA hbA') m2
      obtain ⟨_, w2⟩ := Reg.flip_wall (r := r) h hw.2.2 (hP.lk_not_mem_tri hw.2.2) hw.1.1
      have l1 : (S.flip r (S.pv c)).Link (S.nx (S.nb c')) :=
        (flip_link S r (S.pv c) _).2 (hj' _ nx_mem_tri)
      have l2 : (S.flip r (S.pv c)).Link ((S.flip r (S.pv c)).nx c) := t1.2.1
      have e2 : S.org (S.ob c') = S.org (S.pv c') := h.org_lk hw'.2.1
      have o1 : (S.flip r (S.pv c)).org (S.nx (S.nb c')) =
          (S.flip r (S.pv c)).org ((S.flip r (S.pv c)).nx c) := by
        rw [a4, hw'.org_nx_nb M, ← e2, e1]
        exact w2.symm
      have o2 : (S.flip r (S.pv c)).dst (S.nx (S.nb c')) =
          (S.flip r (S.pv c)).dst ((S.flip r (S.pv c)).nx c) := by
        have o3 : (S.flip r (S.pv c)).dst (S.nx (S.nb c')) = S.target c' := by
          change (S.flip r (S.pv c)).org ((S.flip r (S.pv c)).nx (S.nx (S.nb c'))) = _
          rw [a1]
          exact b4
        exact o3.trans (e.trans t4.symm)
      have e5 := M'.no_double l1 l2 o1 o2
      have e6 : S.s2 r (S.pv c) ∈ S.tri c ∪ S.tri (S.nb c) := by
        rcases S.s1_s2 r (S.pv c) with ⟨_, e7⟩ | ⟨_, e7⟩ <;> rw [e7]
        · exact k2
        · exact k1
      exact m1 (by rw [e5, t3]; exact e6)
    · have e2 : S.nx c' = S.nb c := (h.lk2 _ hw'.2.1.1).symm.trans (congrArg S.lk e1)
      have e3 : c' ∈ S.tri (S.nb c) := by
        rw [← e2, h.tri_nx hcA']
        exact mem_tri_self
      exact n1 (Finset.mem_union_right _ e3)
  · have e1 : S.tri (S.lk (S.nx c')) = S.tri (S.nb c) := h.tri_eq hbA h2
    refine g.free ⟨?_, ?_⟩
    · unfold Jn
      rw [e1]
      exact hj
    · rw [e1]
      exact hd

/-- the same for a critical pair `c'` of the mirror image; here `c' = c` is also impossible -/
theorem Min.idle_out' (M : Min r S d k) (f : S.FFlag d c)
    (f' : S.mir.FFlag d c' ∨ S.mir.DFlag d c') (e : S.mir.target c' = S.target c) :
    c' ∉ S.tri c ∪ S.tri (S.nb c) ∧ S.ob c' ∉ S.tri c ∪ S.tri (S.nb c) ∧
      (S.mir.DFlag d c' → S.nb c' ∉ S.tri c ∪ S.tri (S.nb c)) := by
  have h := M.glued
  have hw := f.wt
  obtain ⟨hj, hd⟩ := f.jn M
  have hcA := hw.1.1.1
  have hbA := hw.nbA
  obtain ⟨hw1, hj1, -, -⟩ := M.mir.flag_jn f'
  have hcA' : c' ∈ S.A := hw1.1.1.1
  have hw' : S.WT c' := (mir_wt h hcA').1 hw1
  have hoA : S.ob c' ∈ S.A := hw'.2.1.2.1
  have hbA' : S.nb c' ∈ S.A := hw'.nbA
  have hj' : S.Jn (S.ob c') := by
    rw [mir_nb h hcA'] at hj1
    exact (mir_jn h hoA).1 hj1
  have e' : S.org (S.pv (S.ob c')) = S.target c := (idle_mir_target h hcA' hoA).symm.trans e
  have hne : c' ≠ c := by
    intro e1
    rw [e1] at e' hoA
    obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hbA)
    have R : S.Row (S.target c) m ρ := R
    obtain ⟨i, hi, ei⟩ := R.index (h.pvA hoA) e'
    exact hw.apart M hj R hi ((congrArg S.nx ei).trans (h.nx_pv hoA)).symm
  have n1 : c' ∉ S.tri c ∪ S.tri (S.nb c) := by
    intro h1
    rcases Finset.mem_union.1 h1 with h2 | h2
    · exact hne (hw.idle_only h2 hw'.1.1.2)
    · exact hw'.1.1.2 (hj _ h2)
  refine ⟨n1, ?_, ?_⟩
  · intro h1
    rcases Finset.mem_union.1 h1 with h2 | h2
    · exact hw.1.1.2 (hj' _ (h.mem_tri_symm hcA h2))
    · have e1 : S.tri (S.ob c') = S.tri (S.nb c) := h.tri_eq hbA h2
      have h3 : S.pv (S.ob c') ∈ S.tri (S.pv (S.nb c)) := by
        rw [h.tri_pv hbA, ← e1]
        exact pv_mem_tri
      have e2 : S.pv (S.ob c') = S.pv (S.nb c) :=
        h.one_at (fun x hx => M.ends_ne hx) (h.pvA hbA) h3 e'
      have e3 : S.ob c' = S.nb c :=
        (h.nx_pv hoA).symm.trans ((congrArg S.nx e2).trans (h.nx_pv hbA))
      have e4 : S.nx c' = S.pv c := h.lk_inj (h.nxA _ hcA') (h.pvA hcA) e3
      have e5 : c' = S.nx c :=
        (h.pv_nx hcA').symm.trans ((congrArg S.pv e4).trans (h.pv_pv hcA))
      exact hw'.1.1.2 (by rw [e5]; exact hw.2.1)
  · intro g h1
    have e0 : S.lk (S.nb c') = S.pv c' := hw'.lk_nb h
    rcases Finset.mem_union.1 h1 with h2 | h2
    · rcases mem_tri.1 h2 with e1 | e1 | e1
      · exact hw.1.1.2 (by rw [← e1]; exact hw'.nb_link M)
      · exact M.idle_posts_apart hw hw'.1 (e0.symm.trans (congrArg S.lk e1))
      · have e2 : S.pv c' = S.nb c := e0.symm.trans (congrArg S.lk e1)
        have e3 : c' ∈ S.tri (S.nb c) := by
          rw [← e2, h.tri_pv hcA']
          exact mem_tri_self
        exact n1 (Finset.mem_union_right _ e3)
    · have e1 : S.tri (S.nb c') = S.tri (S.nb c) := h.tri_eq hbA h2
      have fr : ¬ (S.mir.Jn (S.mir.ob c') ∧ d ∉ S.mir.tri (S.mir.ob c')) := g.free
      rw [mir_ob h hcA', mir_jn h hbA', mir_tri h hbA'] at fr
      refine fr ⟨?_, ?_⟩
      · unfold Jn
        rw [e1]
        exact hj
      · rw [e1]
        exact hd

/-! ## 2. The exception is the target `y₀ = target c` -/

section IdleC
variable (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
  (ht : S.Idle (S.target c))
include M h hi hc ht

/-- `y₀` is a vertex of `X` other than `p`, there is no exceptional wall in `X`, and every
critical pair in
`X`, in both orientations, has the target `y₀` -/
theorem MinS.idle_target (f : S.FFlag d c ∨ S.DFlag d c) :
    S.target c ∈ S.nms X ∧ S.target c ≠ p ∧ (∀ q ∈ X, ¬ S.FreeWish q) ∧
      (∀ c' ∈ X, S.FFlag d c' ∨ S.DFlag d c' → S.target c' = S.target c) ∧
      ∀ c' ∈ X, S.mir.FFlag d c' ∨ S.mir.DFlag d c' → S.mir.target c' = S.target c :=
  have hv : S.target c ∈ S.nms X :=
    mem_nms.2 ⟨_, (h.ts M).pv_mem (h.inner_nb M hi hc (M.flag_jn f).1).1, rfl⟩
  ⟨hv, h.idle_ne M ht, h.idle_no_free M hi hv ht, fun _ => h.idle_same M hi hv ht,
    fun _ => h.idle_same' M hi hv ht⟩

/-- **A flippable pair is the only critical pair in `X`**; first step in the proof of
Lemma 9.7 -/
theorem MinS.one_flag (f : S.FFlag d c) : S.OnlyFlag d X c := by
  have hg := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hX := h.ts M
  obtain ⟨-, ne, nf, q1, q2⟩ := h.idle_target M hi hc ht (Or.inl f)
  have hw := f.wt
  have hJ := (h.inner_nb M hi hc hw).1
  have hcA := hw.1.1.1
  have hbA := hw.nbA
  obtain ⟨hj, -⟩ := f.jn M
  obtain ⟨-, h', -⟩ := h.flip M rfl hi (hX.pv_mem hc) hJ f.fl (Or.inr ⟨c, rfl, f, ne⟩)
  have M' := f.min M
  have hv : 1 ≤ (S.flip r (S.pv c)).v0 (S.target c) := by
    have h1 := (f.turn M).up
    omega
  have hK : S.TSet (S.tri c ∪ S.tri (S.nb c)) := (hg.tset_tri hcA).union (hg.tset_tri hbA)
  have k1 : S.pv c ∈ S.tri c ∪ S.tri (S.nb c) := Finset.mem_union_left _ pv_mem_tri
  have k2 : S.lk (S.pv c) ∈ S.tri c ∪ S.tri (S.nb c) := Finset.mem_union_right _ mem_tri_self
  have kd : ∀ q ∈ S.tri c ∪ S.tri (S.nb c), S.dm q = 0 := by
    intro q hq
    rcases Finset.mem_union.1 hq with h1 | h1
    · exact hw.dm hg h1
    · by_contra h0
      exact hg.dmW q (hg.tri_sub hbA h1) (Nat.pos_of_ne_zero h0) (hj q h1)
  have only : ∀ c' ∈ X, S.FFlag d c' ∨ S.DFlag d c' → c' = c := by
    intro c' hc' f'
    by_contra hne
    have e := q1 c' hc' f'
    obtain ⟨n1, n2, n3⟩ := M.idle_out f f' e hne
    have hv' : 1 ≤ (S.flip r (S.pv c)).v0 (S.target c') := by
      rw [e]
      exact hv
    obtain ⟨q, h1, h2⟩ := h.keep_wish M hi hw.2.2 M' h' hv' hK k1 k2 kd f' hc' n1 n2 n3
    exact nf q h1 h2
  have nomir : ∀ c' ∈ X, S.mir.FFlag d c' ∨ S.mir.DFlag d c' → False := by
    intro c' hc' f'
    have e := q2 c' hc' f'
    obtain ⟨n1, n2, n3⟩ := M.idle_out' f f' e
    have hcA' := hX.1 hc'
    have em : (S.flip r (S.pv c)).mir = S.mir.flip r.mir (S.pv c) := mir_flip hP f.fl M.no_am
    have M1 : Min r.mir (S.mir.flip r.mir (S.pv c)) d k := by
      rw [← em]
      exact M'.mir
    have h1' : MinS r.mir (S.mir.flip r.mir (S.pv c)) d X p 0 := by
      rw [← em]
      exact mir_minS.2 h'
    have hv1 : 1 ≤ (S.mir.flip r.mir (S.pv c)).v0 (S.mir.target c') := by
      rw [← em, mir_v0 M', e]
      exact hv
    have n2' : S.mir.nb c' ∉ S.tri c ∪ S.tri (S.nb c) := by
      rw [mir_nb hg hcA']
      exact n2
    have n3' : S.mir.DFlag d c' → S.mir.ob c' ∉ S.tri c ∪ S.tri (S.nb c) := by
      intro g
      rw [mir_ob hg hcA']
      exact n3 g
    obtain ⟨q, a1, a2⟩ := MinS.keep_wish M.mir (mir_minS.2 h) ((mir_inn hg hX).2 hi)
      (mir_link.2 hw.2.2) M1 h1' hv1 ((mir_tset hg).2 hK) k1 k2 kd f' hc' n1 n2' n3'
    exact nf q a1 ((mir_freeWish M (hX.1 a1)).1 a2)
  exact ⟨only, fun c' hc' => ⟨fun f' => nomir c' hc' (Or.inl f'),
    fun f' => nomir c' hc' (Or.inr f')⟩⟩

/-- **Lemma 9.4** for a reflex pair whose target `y₀` is exceptional: the link `y₀ z₁` is
reflex at `y₀`, lies inside `X`, and the triangle behind it is a junction -/
theorem MinS.target_link (f : S.DFlag d c) :
    S.Mk (S.lk (S.nx (S.nb c))) ∧ S.lk (S.nx (S.nb c)) ∈ X ∧ S.nx (S.nb c) ∈ X ∧
      S.Jn (S.lk (S.nx (S.nb c))) :=
  have k := h.idle_link M hi hc ht f
  ⟨k.1.2.2.1, k.1.1, (h.behind_mem M hi hc f (h.idle_ne M ht)).1, k.2.1⟩

/-- **Lemma 9.7 for a flippable pair** -/
theorem MinS.idle_flip (f : S.FFlag d c) : S.IsRigid X p :=
  h.idle_flip_of M hi hc ht f (h.one_flag M hi hc ht f)

/-- **Lemma 9.7 for reflex pairs only** -/
theorem MinS.idle_doubled (f : S.DFlag d c) (hn : S.NoFF d X) : S.IsRigid X p :=
  h.idle_doubled_of M hi hc ht f hn

end IdleC

end Reg
end VertexGuards
