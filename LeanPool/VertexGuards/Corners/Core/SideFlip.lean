/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideCount

/-! # Flips inside a smallest fragment

Lemma 6.6. In `MinSide.flip_side` the flipped link and both its triangles lie in `X`, `X`
is not a `Z`, and the flip gives no plain triangle with apex `p` in `X`. Then `X` is again a
smallest fragment, with the same links `x`, `y` and of the same kind. What lies outside `X` does not
change. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c s : D} {k : ℕ} {x y q w : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K X : Finset D} {i j l : ℕ} {G : Finset V}
  {κ : Gate D}

/-! ## What a flip in `X` does not change -/

section out
variable (h : S.Glued) (E : S.Six s) (hX : S.TSet X) (h1 : s ∈ X) (h2 : S.lk s ∈ X)
include h E hX h1 h2

omit E h in
theorem flip_tset : (S.flip r s).TSet X := by
  refine ⟨hX.1, fun w hw => ?_⟩
  have a1 := hX.2 _ h1
  have a2 := hX.pv_mem h1
  have a3 := hX.2 _ h2
  have a4 := hX.pv_mem h2
  have a5 : S.s1 r s ∈ X ∧ S.s2 r s ∈ X := by
    rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  rw [flip_nx_eq]
  split_ifs
  · exact a5.1
  · exact a2
  · exact a3
  · exact a5.2
  · exact a4
  · exact a1
  · exact hX.2 _ hw

/-- a triangle outside `X` stays as it is -/
theorem flip_dart (hA : w ∈ S.A) (hw : w ∉ X) : (S.flip r s).nx w = S.nx w ∧
    (S.flip r s).pv w = S.pv w ∧ (S.flip r s).tri w = S.tri w ∧ (S.flip r s).org w = S.org w ∧
      (S.flip r s).ang w = S.ang w := by
  have n1 : w ∉ S.tri s := fun hc => hw (hX.tri_sub h1 hc)
  have n2 : w ∉ S.tri (S.lk s) := fun hc => hw (hX.tri_sub h2 hc)
  obtain ⟨a1, a2, a3⟩ := flip_out (r := r) n1 n2
  exact ⟨a1, flip_pv_out h E hA n1 n2, flip_tri_out h E hA n1 n2, a2, a3⟩

theorem flip_wt (hA : w ∈ S.A) (hw : w ∉ X) : (S.flip r s).WT w ↔ S.WT w := by
  obtain ⟨a1, a2, _, _, _⟩ := flip_dart (r := r) h E hX h1 h2 hA hw
  unfold WT
  rw [flip_post, a1, a2, flip_link, flip_link]

theorem flip_jn (hA : w ∈ S.A) (hw : w ∉ X) : (S.flip r s).Jn w ↔ S.Jn w := by
  obtain ⟨_, _, a3, _, _⟩ := flip_dart (r := r) h E hX h1 h2 hA hw
  unfold Jn
  rw [a3]
  exact Iff.rfl

theorem flip_mk (hl : S.Link w) (hw : w ∉ X) (hw' : S.lk w ∉ X) :
    (S.flip r s).Mk w ↔ S.Mk w := by
  obtain ⟨_, _, _, _, a5⟩ := flip_dart (r := r) h E hX h1 h2 hl.1 hw
  obtain ⟨b1, _, _, _, _⟩ := flip_dart (r := r) h E hX h1 h2 hl.2.1 hw'
  have hn : S.nx (S.lk w) ∉ X := fun hc => hw' (by
    have := hX.pv_mem hc
    rwa [h.pv_nx hl.2.1] at this)
  obtain ⟨_, _, _, _, c5⟩ := flip_dart (r := r) h E hX h1 h2 (h.nxA _ hl.2.1) hn
  unfold Mk
  rw [flip_link, flip_lk, a5, b1, c5]

/-- a link that leaves `X` keeps its two ends -/
theorem flip_exit (hw : w ∈ X) (_hl : S.Link w) (hw' : S.lk w ∉ X) :
    (S.flip r s).org w = S.org w ∧ (S.flip r s).dst w = S.dst w := by
  have n1 : w ≠ s := fun e => hw' (e ▸ h2)
  have n2 : w ≠ S.lk s := fun e => hw' (by
    rw [e, h.lk2 _ (hX.1 h1)]
    exact h1)
  exact ⟨flip_org_out n1 n2, flip_dst_out h E (hX.1 hw) n1 n2⟩

end out

/-! ## If `X` is an `A`, the triangles `J`, `t`, and `t'` of its pair lie outside -/

theorem Side.jout_far (M : Min r S d k) (H : S.Side d X x y (.jout c)) :
    S.nb c ∉ X ∧ S.pv c ∉ X ∧ S.nx c ∉ X ∧ S.lk (S.nx c) ∉ X := by
  have h := M.glued
  obtain ⟨f, hc, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := H.gy
  have hbA := f.wt.nbA
  have hcA := f.wt.1.1.1
  have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  have ly : S.lk y = S.pv (S.nb c) := by rw [hy, h.lk2 _ l1.1]
  have n1 : S.pv (S.nb c) ∉ X := ly ▸ H.y_mem.2.2
  have n2 : S.nx c ∉ X := fun hc' => hc (by
    have := H.ts.pv_mem hc'
    rwa [h.pv_nx hcA] at this)
  refine ⟨fun h1 => n1 (H.ts.pv_mem h1), fun h1 => hc (by
    have := H.ts.2 _ h1
    rwa [h.nx_pv hcA] at this), n2, fun h1 => ?_⟩
  have hb := h.lk2 _ f.wt.2.1.1
  rcases H.exit_cases h1 (f.wt.2.1.symm h) (by rwa [hb]) with e | e
  · -- then `z` would be the target
    refine f.wt.target_not M f.jn (Reg.pv_mem_tri (S := S) (x := c)) ?_
    have e1 : S.org x = S.org (S.pv c) := by
      rw [← e, h.org_lk f.wt.2.1]
      rfl
    have e2 : S.dst y = S.target c := by
      rw [hy, h.dst_lk l1]
      rfl
    rw [← e1, ← e2, H.at_p]
  · refine f.t_not_J M (Reg.nx_mem_tri (S := S) (x := c)) ?_
    rw [← hb, e, ly]
    exact Reg.pv_mem_tri

/-! ## The fragment after the flip -/

/-- **A fragment stays a fragment** when a link between two of its triangles is flipped. -/
theorem Side.flip (M : Min r S d k) (H : S.Side d X x y κ) (hj : κ.jins = 0) (hs : s ∈ X)
    (hs' : S.lk s ∈ X) (hl : S.Link s)
    (hq : ∀ q ∈ X, S.Post q → (S.flip r s).org ((S.flip r s).pv q) ≠ S.org x) :
    (S.flip r s).Side d X x y κ := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have E := hP.six hl
  have hne : S.lk s ∉ S.tri s := hP.lk_not_mem_tri' hl.1 Reg.mem_tri_self hl
  obtain ⟨x1, x2, x3⟩ := H.x_mem
  obtain ⟨y1, y2, y3⟩ := H.y_mem
  obtain ⟨ox, dx⟩ := flip_exit (r := r) h E H.ts hs hs' x1 x2 x3
  obtain ⟨oy, dy⟩ := flip_exit (r := r) h E H.ts hs hs' y1 y2 y3
  have inn : (S.flip r s).Inn X (S.org x) ↔ S.Inn X (S.org x) := by
    unfold Inn
    refine forall₂_congr fun q _ => ?_
    rw [flip_wall_iff]
    refine imp_congr_right fun hw => ?_
    rw [(flip_wall (r := r) h hl hne hw).1, (flip_wall (r := r) h hl hne hw).2]
  have val : ((S.flip r s).res X).val6 = (S.res X).val6 := by
    rw [← flip_res, val6_flip]
  refine ⟨flip_tset H.ts hs hs', H.nd, H.ex, H.ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dy, ox, H.at_p]
  · rw [ox]
    exact fun q hqX hp => hq q hqX (flip_post.1 hp)
  · have n1 : S.pv (S.lk x) ∉ X := fun hc => x3 (by
      have := H.ts.2 _ hc
      rwa [h.nx_pv x2.2.1] at this)
    rw [flip_lk, (flip_dart (r := r) h E H.ts hs hs' x2.2.1 x3).2.1]
    exact (flip_wt h E H.ts hs hs' (h.pvA x2.2.1) n1).2 H.gx
  · have hg := H.gy
    cases κ with
    | wall =>
      have hg : S.WT (S.nx (S.lk y)) := hg
      have n1 : S.nx (S.lk y) ∉ X := fun hc => y3 (by
        have := H.ts.pv_mem hc
        rwa [h.pv_nx y2.2.1] at this)
      change (S.flip r s).WT ((S.flip r s).nx ((S.flip r s).lk y))
      rw [flip_lk, (flip_dart (r := r) h E H.ts hs hs' y2.2.1 y3).1]
      exact (flip_wt h E H.ts hs hs' (h.nxA _ y2.2.1) n1).2 hg
    | jout c =>
      obtain ⟨f, hc, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := hg
      obtain ⟨n1, n2, n3, n4⟩ := H.jout_far M
      have hcA := f.wt.1.1.1
      have hbA := f.wt.nbA
      obtain ⟨c1, c2, c3, _, _⟩ := flip_dart (r := r) h E H.ts hs hs' hcA hc
      obtain ⟨b1, b2, b3, _, _⟩ := flip_dart (r := r) h E H.ts hs hs' hbA n1
      obtain ⟨_, _, e3, _, _⟩ := flip_dart (r := r) h E H.ts hs hs' f.wt.2.1.2.1 n4
      have hnb : (S.flip r s).nb c = S.nb c := by
        unfold nb
        rw [flip_lk, c2]
      refine ⟨⟨(flip_wt h E H.ts hs hs' hcA hc).2 f.wt, by rw [c3]; exact f.nd, ?_, ?_, ?_, ?_, ?_⟩,
        hc, ?_⟩
      · rw [c2]
        exact (flip_mk h E H.ts hs hs' f.wt.2.2 n2 n1).2 f.m1
      · rw [flip_lk, c1]
        refine (flip_mk h E H.ts hs hs' (f.wt.2.1.symm h) n4 ?_).2 f.m2
        rwa [h.lk2 _ f.wt.2.1.1]
      · rw [hnb]
        exact (flip_jn h E H.ts hs hs' hbA n1).2 f.jn
      · rw [hnb, b3]
        exact f.nj
      · rw [flip_lk, c1, e3, flip_jn h E H.ts hs hs' f.wt.2.1.2.1 n4]
        exact f.free
      · rw [hnb, flip_lk, b2]
        exact hy
    | jin c => simp at hj
  · rw [ox, inn, val]
    exact H.vi
  · rw [ox, inn, val]
    exact H.vo

/-- **Lemma 6.6**: after the flip, `X` is again a smallest fragment. -/
theorem MinSide.flip_side (M : Min r S d k) (H : MinSide r S d X x y κ) (hj : κ.jins = 0) (hs : s
  ∈ X)
    (hs' : S.lk s ∈ X) (hr : Reach r d S (S.flip r s)) (hl : S.Link s)
    (hq : ∀ q ∈ X, S.Post q → (S.flip r s).org ((S.flip r s).pv q) ≠ S.org x) :
    MinSide r (S.flip r s) d X x y κ := by
  obtain ⟨ln, o, hP⟩ := M.ok
  refine ⟨H.side.flip M hj hs hs' hl hq, H.big, fun T X' x' y' κ' hT => H.least T X' x' y' κ' ?_⟩
  rcases hT with hT | hT
  · exact Or.inl (hr.trans hT)
  · exact Or.inr ((hr.mir hP M.no_am).trans hT)

/-- a flippable link between two junctions that are not the root: the flip is allowed -/
theorem Min.reach_jn (M : Min r S d k) (hf : S.Flp s) (h1 : S.Jn s) (h2 : S.Jn (S.lk s))
    (d1 : d ∉ S.tri s) (d2 : d ∉ S.tri (S.lk s)) : Reach r d S (S.flip r s) := by
  have h := M.glued
  refine .step .refl hf ?_
  have key : ∀ w ∈ S.A, S.Jn w → ¬ S.Front w := by
    rintro w hw hj ⟨q, hq, hq0⟩
    exact h.dmW q (h.tri_sub hw hq) hq0 (hj q hq)
  rintro w (rfl | rfl)
  · exact ⟨d1, key _ hf.1.1 h1, M.no_leaf _⟩
  · exact ⟨d2, key _ hf.1.2.1 h2, M.no_leaf _⟩

/-- a plain triangle that is not one of the two flipped triangles keeps its apex -/
theorem flip_apex (M : Min r S d k) (hl : S.Link s) (hq : q ∈ S.A) (h1 : q ∉ S.tri s)
    (h2 : q ∉ S.tri (S.lk s)) : (S.flip r s).org ((S.flip r s).pv q) = S.org (S.pv q) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have E := hP.six hl
  have hb := h.pvA hq
  have hn := h.nx_pv hq
  rw [flip_pv_out h E hq h1 h2]
  refine flip_org_out (fun e => h1 ?_) fun e => h2 ?_
  · rw [← hn, e]
    exact Reg.nx_mem_tri
  · rw [← hn, e]
    exact Reg.nx_mem_tri

/-- Lemma 6.6 for a link between two junctions of `X` -/
theorem MinSide.flip_jn (M : Min r S d k) (H : MinSide r S d X x y κ) (hj : κ.jins = 0)
    (hs : s ∈ X) (hs' : S.lk s ∈ X) (hf : S.Flp s) (h1 : S.Jn s) (h2 : S.Jn (S.lk s)) :
    Reach r d S (S.flip r s) ∧ MinSide r (S.flip r s) d X x y κ := by
  have hr := M.reach_jn hf h1 h2 (fun h => H.side.nd (H.side.ts.tri_sub hs h))
    fun h => H.side.nd (H.side.ts.tri_sub hs' h)
  refine ⟨hr, H.flip_side M hj hs hs' hr hf.1 fun q hq hp => ?_⟩
  rw [flip_apex M hf.1 (H.side.ts.1 hq) (fun h => hp.1.2 (h1 q h)) fun h => hp.1.2 (h2 q h)]
  exact H.side.quiet q hq hp

/-- Lemma 6.6 for a flippable pair in `X` whose target is not `p` -/
theorem MinSide.flip_flag (M : Min r S d k) (H : MinSide r S d X x y κ) (hj : κ.jins = 0)
    (f : S.FFlag d c) (hc : c ∈ X) (hc' : S.nb c ∈ X) (ht : S.target c ≠ S.org x) :
    Reach r d S (S.flip r (S.pv c)) ∧ MinSide r (S.flip r (S.pv c)) d X x y κ := by
  have h := M.glued
  have hr := f.reach M
  refine ⟨hr, H.flip_side M hj (H.side.ts.pv_mem hc) hc' hr f.wt.2.2 fun q hq hp => ?_⟩
  by_cases e : q = c
  · rw [e, (f.wt' M).2.2.2]
    exact ht
  · rw [flip_apex M f.wt.2.2 (H.side.ts.1 hq) (fun h1 => ?_) fun h1 => hp.1.2 ((f.jn M).1 q h1)]
    · exact H.side.quiet q hq hp
    · rw [h.tri_pv f.wt.1.1.1] at h1
      rcases Reg.mem_tri.1 h1 with e1 | e1 | e1
      · exact e e1
      · exact hp.1.2 (e1 ▸ f.wt.2.1)
      · exact hp.1.2 (e1 ▸ f.wt.2.2)

end Reg
end VertexGuards
