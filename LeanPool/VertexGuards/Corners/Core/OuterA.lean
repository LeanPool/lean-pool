/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Net

/-! # The smallest fragment is not a Z

Lemma 8.1. `X` is the smallest fragment that is not trivial. If `X` is a Z, both its center `p` and
the other special vertex `a` have charge 2. So the other vertices have together a charge of at
most r(X) ≤ 1.
But there is a third convex vertex, and by Lemma 7.4 it has a share in a charge of 2, or r(X) = 0
and its charge is 1. The results are stated in `OuterJin`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' q x y w : D} {k : ℕ}
  {X : Finset D} {u v p : V} {κ : Gate D} {A : Finset V} {j : ℕ}

/-! ## Small facts -/

/-- a loaded triangle is not plain -/
theorem Glued.no_hasWT_wish (h : S.Glued) (hw : w ∈ S.A) (hq : q ∈ S.tri w) (hd : 0 < S.dm q) :
    ¬ S.HasWT w := by
  rintro ⟨c, hc, hc2⟩
  have h1 : q ∈ S.tri c := by rwa [h.tri_eq hw hc]
  have := hc2.dm h h1
  omega

/-- a junction is not plain -/
theorem Jn.no_hasWT (hj : S.Jn w) : ¬ S.HasWT w := by
  rintro ⟨c, hc, hc2⟩
  exact hc2.1.1.2 (hj c hc)

/-- a triangle with a wall is not a junction -/
theorem Jn.no_wall (hj : S.Jn w) (hq : q ∈ S.tri w) (hw : S.Wall q) : False := hw.2 (hj q hq)

/-- whether a triangle is plain does not depend on the side by which it is given -/
theorem Glued.hasWT_eq (h : S.Glued) (hw : w ∈ S.A) (hq : q ∈ S.tri w) :
    S.HasWT q ↔ S.HasWT w := by
  unfold HasWT
  rw [h.tri_eq hw hq]

/-- what a reflex pair of the mirror image is in `S`: the junction lies behind the side `nx c` -/
theorem Min.mir_dflag (M : Min r S d k) (f : S.mir.DFlag d c) :
    S.WT c ∧ d ∉ S.tri c ∧ S.Mk (S.ob c) ∧ S.Mk (S.pv c) ∧ S.Jn (S.ob c) ∧ d ∉ S.tri (S.ob c) := by
  have h := M.glued
  have hcA : c ∈ S.A := f.wt.1.1.1
  have hw := (mir_wt h hcA).1 f.wt
  have hb : S.ob c ∈ S.A := hw.2.1.2.1
  have m1 := f.m1
  have m2 := f.m2
  have j1 := f.jn
  have j2 := f.nj
  have n1 := f.nd
  rw [mir_pv h hcA, mir_mk h (h.nxA c hcA)] at m1
  rw [mir_nx h hcA, mir_lk, mir_mk_lk h hw.2.2] at m2
  rw [mir_nb h hcA] at j1 j2
  rw [mir_jn h hb] at j1
  rw [mir_tri h hb] at j2
  rw [mir_tri h hcA] at n1
  exact ⟨hw, n1, m1, m2, j1, j2⟩

/-- what a flippable pair of the mirror image is in `S`: the junction lies behind the side `nx c` -/
theorem Min.mir_fflag (M : Min r S d k) (f : S.mir.FFlag d c) :
    S.WT c ∧ S.Flp (S.nx c) ∧ S.Jn (S.ob c) := by
  have h := M.glued
  have hcA : c ∈ S.A := f.wt.1.1.1
  have hw := (mir_wt h hcA).1 f.wt
  have hb : S.ob c ∈ S.A := hw.2.1.2.1
  have f1 := f.fl
  have j1 := (f.jn M.mir).1
  rw [mir_pv h hcA, mir_flp h (h.nxA c hcA)] at f1
  rw [mir_nb h hcA, mir_jn h hb] at j1
  exact ⟨hw, f1, j1⟩

/-! ## The special vertex `a` of a Z -/

/-- The special vertex `a = org y` of a Z has charge 2, and no other convex vertex uses it in
Lemma 7.4 -/
theorem MinSide.net_a (M : Min r S d k) (h : MinSide r S d X x y (.jin c)) :
    S.net X (S.org y) = 2 ∧ ∀ v A, v ≠ S.org y → S.Pay X v A → S.org y ∉ A := by
  classical
  have hg := M.glued
  have H := h.side
  have hya := H.y_mem
  have hne : S.org y ≠ S.org x := H.at_p ▸ M.ends_ne hya.2.1.1
  have f : S.mir.DFlag d c := H.gy.1
  obtain ⟨hw, _, m1, m2, _, _⟩ := M.mir_dflag f
  constructor
  · have e1 : (S.res X).cop (S.org y) = 1 := H.cop_one M ⟨y, hya.1, rfl⟩ hne
    have e2 : S.U X (S.org y) = 0 := by
      rw [M.U_eq H.ts]
      refine sum_eq_zero fun s hs => ?_
      obtain ⟨hs1, hs2, hs3, hs4⟩ := mem_filter.1 hs
      exfalso
      rcases H.at_a M hs1 hs4 with e | e
      · exact hya.2.2 (e ▸ hs2)
      · obtain ⟨ln, o, hP⟩ := M.ok
        have l1 : S.Link (S.nx c) := hw.2.1
        rcases mk_cases hP l1 with h1 | h1 | h1
        · exact h1.2.1 (e ▸ hs3)
        · exact h1.2.1 m1
        · exact h1.1 (e ▸ hs3)
    have e3 : S.E X (S.org y) = 0 := by
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
      rintro ⟨h1, h2 | h2⟩
      · exact (H.wish_a M hq h1).1 h2
      · exact (H.wish_a M hq h1).2 h2
    have e4 : S.Db X (S.org y) = 0 := by
      have h1 : ∀ P : D → Prop, (X.filter fun c => S.Dou X c ∧ S.apex c = S.org y ∧ P c).card = 0
        := by
        intro P
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
        rintro ⟨h1, h2, _⟩
        exact H.opp_a M hq h1.1.1.1 h2
      unfold Db
      rw [h1 fun c => S.HasWT (S.nb c), h1 fun c => S.HasWT (S.ob c)]
    unfold net
    rw [e1, e2, e3, e4]
    norm_num
  · intro v A hv hA ha
    rcases hA.who with ⟨h1, _⟩ | ⟨q, hq, h1, _, h2⟩ | ⟨q, hq, h1, h2, _⟩
    · exact hv (h1 _ ha).symm
    · rcases h2 _ ha with e | e
      · exact (H.wish_a M hq h1.1).1 e.symm
      · exact (H.wish_a M hq h1.1).2 e.symm
    · rcases h2 _ ha with e | e
      · exact hv e.symm
      · have hqA := H.ts.1 hq
        exact H.opp_a M hq ⟨hqA, hg.dmW q hqA h1.1⟩ e.symm

/-! ## The critical pairs in a Z -/

/-- no critical pair with `J` behind `pv c'` lies in a Z; the orientation is the one in which the
reflex pair
that defines the Z has its junction behind `nx c` -/
theorem MinSide.jin_flag (M : Min r S d k) (h : MinSide r S d X x y (.jin c))
    (f : S.FFlag d c' ∨ S.DFlag d c') (h1 : c' ∈ X) (h2 : S.nb c' ∈ X) : False := by
  have h3 := (h.flag_inside M f h1 h2).2.1
  rw [Gate.jins_jin] at h3
  omega

/-- the only critical pair with `J` behind `nx c'` in a Z is the one that defines it -/
theorem MinSide.jin_flag' (M : Min r S d k) (h : MinSide r S d X x y (.jin c))
    (f : S.mir.FFlag d c' ∨ S.mir.DFlag d c') (h1 : c' ∈ X) (h2 : S.ob c' ∈ X) : c' = c := by
  by_contra hne
  have h3 := (h.flag_inside' M f h1 h2 fun e => hne (Gate.jin.inj e).symm).2.1
  rw [Gate.jins_jin] at h3
  omega

/-- so in a Z, φ(X) = 0 and r(X) ≤ 1. If r(X) = 1, the other neighbor of `t` is plain; if the pair
is one that
is not counted, as in case (iii) of Lemma 7.4, then r(X) = 0 -/
theorem MinSide.jin_none (M : Min r S d k) (h : MinSide r S d X x y (.jin c)) :
    S.phi X = 0 ∧ S.DD X ≤ 1 ∧ (S.DD X = 1 → S.HasWT (S.nb c)) ∧ (∀ v, ¬ S.Unc d X v) ∧
      ∀ v, S.mir.Unc d X v → S.DD X = 0 := by
  classical
  have hg := M.glued
  have H := h.side
  have f : S.mir.DFlag d c := H.gy.1
  obtain ⟨hw, _, m1, m2, _, _⟩ := M.mir_dflag f
  have hi : S.Inn X (S.org x) := h.jin_in M rfl
  have hm := h.minS
  have a1 : (S.cntF d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2⟩
    exact h.jin_flag M (Or.inl h1) hq h2
  have a2 : (S.mir.cntF d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2⟩
    rw [mir_nb hg (H.ts.1 hq)] at h2
    have e := h.jin_flag' M (Or.inl h1) hq h2
    rw [e] at h1
    exact (M.mir_fflag h1).2.1.2.2 m1
  have b1 : (S.cntD d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2, _⟩
    exact h.jin_flag M (Or.inr h1) hq h2
  have b2 : ∀ q ∈ S.mir.cntD d X, q = c ∧ S.HasWT (S.nb c) := by
    intro q hq
    obtain ⟨h1, h2, h3, _, h5⟩ := mem_filter.1 hq
    have hqA := H.ts.1 h1
    rw [mir_nb hg hqA] at h3
    have e := h.jin_flag' M (Or.inr h2) h1 h3
    subst e
    have hn : S.nb q ∈ S.A := hw.2.2.2.1
    refine ⟨rfl, ?_⟩
    rwa [mir_ob hg hqA, mir_hasWT hg hn] at h5
  have hD : S.DD X = (S.mir.cntD d X).card := by
    rw [M.DD_eq H.ts H.nd, b1, zero_add]
  have b3 : ¬ S.HasWT (S.nb c) → S.DD X = 0 := by
    intro h1
    rw [hD]
    exact card_eq_zero.2 (eq_empty_of_forall_notMem fun q hq => h1 (b2 q hq).2)
  refine ⟨by rw [M.phi_eq H.ts H.nd, a1, a2], ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact card_le_one.2 fun q hq q' hq' => (b2 q hq).1.trans (b2 q' hq').1.symm
  · intro h1
    by_contra h2
    have := b3 h2
    omega
  · rintro v ⟨q, hq, h1, _⟩
    exact h.jin_flag M (Or.inr h1) hq (hm.inner_nb M hi hq h1.wt).1
  · rintro v ⟨q, hq, h1, _, _, h2, _⟩
    have hqA := H.ts.1 hq
    have hwq := (M.mir_dflag h1).1
    have e := h.jin_flag' M (Or.inr h1) hq (hm.inner_nb M hi hq hwq).2
    subst e
    have hn : S.nb q ∈ S.A := hw.2.2.2.1
    rw [mir_ob hg hqA, mir_nx hg hn] at h2
    exact b3 (hg.no_hasWT_wish hn Reg.pv_mem_tri h2)

/-! ## The contradiction -/

/-- an inner fragment has at least three convex vertices; Lemma 2.3(b) -/
theorem MinS.convex3 (M : Min r S d k) (h : MinS r S d X p j) (hi : S.Inn X p) :
    ∃ a ∈ S.nms X, ∃ b ∈ S.nms X, ∃ c ∈ S.nms X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.res X).tot a < 1 ∧
      (S.res X).tot b < 1 ∧ (S.res X).tot c < 1 := by
  obtain ⟨ln, o, hP⟩ := M.ok.part (h.ts M) (h.connX M)
  have hE := h.exact M hi
  obtain ⟨a, ha, b, hb, c, hc, h1⟩ := hP.convex3 fun x y hx hy e _ => hE x y hx hy e
  have hn : ∀ v, v ∈ (S.res X).names ln o → v ∈ S.nms X := by
    intro v hv
    obtain ⟨z, hz, _, e⟩ := mem_names.1 hv
    exact mem_nms.2 ⟨z, hz, e⟩
  exact ⟨a, hn a ha, b, hn b hb, c, hn c hc, h1⟩

/-- **Lemma 8.1**: the smallest fragment is not a Z -/
theorem MinSide.no_jin (M : Min r S d k) (h : MinSide r S d X x y κ) : κ.jins = 0 := by
  classical
  cases κ with
  | wall => rfl
  | jout c => rfl
  | jin c =>
  exfalso
  have H := h.side
  have hm : MinS r S d X (S.org x) 1 := h.minS
  have hi := hm.jin_inn M rfl
  have hne : S.org y ≠ S.org x := H.at_p ▸ M.ends_ne H.y_mem.2.1.1
  obtain ⟨n1, n2⟩ := h.net_a M
  obtain ⟨f1, f2, _, f4, f5⟩ := h.jin_none M
  obtain ⟨l1, l2⟩ := hm.inner_net M hi
  have hs := M.net_sum H.ts
  rw [H.card_exits, f1, l1] at hs
  have hpn : S.org x ∈ S.nms X := mem_nms.2 ⟨x, H.x_mem.1, rfl⟩
  have han : S.org y ∈ S.nms X := mem_nms.2 ⟨y, H.y_mem.1, rfl⟩
  -- other vertices have together a charge of at most `DD`
  have key : ∀ B : Finset V, B ⊆ S.nms X → S.org x ∉ B → S.org y ∉ B →
      ∑ u ∈ B, S.net X u ≤ S.DD X := by
    intro B hB h1 h2
    have h3 : S.org x ∉ insert (S.org y) B := by
      rw [mem_insert, not_or]
      exact ⟨hne.symm, h1⟩
    have h4 : insert (S.org x) (insert (S.org y) B) ⊆ S.nms X :=
      insert_subset hpn (insert_subset han hB)
    have h5 := sum_le_sum_of_subset_of_nonneg h4 fun v _ _ => M.net_nonneg H.ts v
    rw [sum_insert h3, sum_insert h2, l2, n1, hs] at h5
    push_cast at h5
    linarith
  -- there is no convex vertex besides `p` and `a`
  have last : ∀ v ∈ S.nms X, v ≠ S.org x → v ≠ S.org y → (S.res X).tot v < 1 → False := by
    intro v hv hp ha hl
    rcases hm.pay M hv hp hl with ⟨A, hA⟩ | ⟨q, hq, h1, _⟩ | h1 | h1
    · have h2 := key A hA.sub (Pay.not_p M hm hp hA) (n2 v A ha hA)
      have h3 := hA.two
      omega
    · exact hm.no_free M (Or.inr rfl) hq h1
    · exact f4 v h1
    · have h2 := key {v} (singleton_subset_iff.2 hv) (by
        rw [mem_singleton]; exact hp.symm) (by rw [mem_singleton]; exact ha.symm)
      rw [sum_singleton, f5 v h1] at h2
      have h3 := (M.net_convex H.ts hv hl).2.2
      push_cast at h2
      omega
  obtain ⟨a, ha, b, hb, e, he, h1, h2, h3, ta, tb, te⟩ := hm.convex3 M hi
  by_cases ap : a = S.org x
  · by_cases ba : b = S.org y
    · exact last e he (fun h4 => h2 (ap.trans h4.symm)) (fun h4 => h3 (ba.trans h4.symm)) te
    · exact last b hb (fun h4 => h1 (ap.trans h4.symm)) ba tb
  · by_cases aa : a = S.org y
    · by_cases bp : b = S.org x
      · exact last e he (fun h4 => h3 (bp.trans h4.symm)) (fun h4 => h2 (aa.trans h4.symm)) te
      · exact last b hb bp (fun h4 => h1 (aa.trans h4.symm)) tb
    · exact last a ha ap aa ta

end Reg
end VertexGuards
