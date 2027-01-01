/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideTwo
public import LeanPool.VertexGuards.Corners.Core.SideTurn

/-! # Critical pairs in a smallest fragment

Lemma 6.7. `DFlag.inside` (in `SideTwo`) and `FFlag.inside` treat the two kinds of pairs
whose target is the apex of a plain triangle; they hold for sets with two links to the rest and do
not use on which side of `p` these links lie. `MinSide.inside` is the lemma for a pair of `S`,
`MinSide.inside'` for a pair of the mirror image. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c s : D} {k : ℕ} {x y q e : D}
  {z u v : V} {X : Finset D} {κ : Gate D}

/-- **Lemma 6.7 for a flippable pair in `X`** whose target is the apex of a plain
triangle: case (β) holds, and the triangle behind `p a` lies in `X`. -/
theorem FFlag.inside (M : Min r S d k) (f : S.FFlag d c) (hX : S.TSet X) (nd : d ∉ X)
    (ex : S.exits X = {x, y}) (hl : Least r S d X) (hc : c ∈ X) (hJ : S.nb c ∈ X)
    (hv : 1 ≤ S.v0 (S.target c)) (hs : S.Seen X x (S.target c)) :
    S.FrontBeside c ∧ S.lk (S.pv (S.nb c)) ∈ X := by
  have h := M.glued
  have H := f.wt.six M
  have hcA := f.wt.1.1.1
  have hbA := f.wt.nbA
  have M' := f.min M
  have h' := M'.glued
  have U := f.turn M
  have ap := fun q hq => f.apexes M (q := q) hq
  have hr := f.reach M
  have hpX : S.pv c ∈ X := hX.pv_mem hc
  have t1 : S.tri (S.pv c) ⊆ X := hX.tri_sub hpX
  have t2 : S.tri (S.lk (S.pv c)) ⊆ X := hX.tri_sub hJ
  have hX' : (S.flip r (S.pv c)).TSet X := flip_tset hX hpX hJ
  obtain ⟨j1, _⟩ := f.jn M
  obtain ⟨o1, o2⟩ := f.wt.over_out M j1
  have o3 : S.lk (S.pv (S.nb c)) ∉ S.tri (S.pv c) := by rwa [h.tri_pv hcA]
  have l1 := j1 _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  have hp' : (S.flip r (S.pv c)).pv c = S.pv (S.nb c) := (f.wt' M).2.1
  -- a plain triangle of `T`
  have hout : ∀ q, S.Post q → q ≠ c → q ∉ S.tri (S.pv c) ∧ q ∉ S.tri (S.lk (S.pv c)) := by
    intro q hq hqc
    refine ⟨fun h1 => ?_, fun h1 => hq.1.2 (j1 q h1)⟩
    rw [h.tri_pv hcA] at h1
    rcases Reg.mem_tri.1 h1 with e1 | e1 | e1
    · exact hqc e1
    · exact hq.1.2 (e1 ▸ f.wt.2.1)
    · exact hq.1.2 (e1 ▸ f.wt.2.2)
  have outX : ∀ w ∈ S.A, w ∉ X → (S.flip r (S.pv c)).tri w = S.tri w := fun w hwA hw =>
    (flip_dart (r := r) h H hX hpX hJ hwA hw).2.2.1
  set T := S.flip r (S.pv c) with hT
  have post : ∀ q, T.Post q ↔ S.Post q := fun q => flip_post
  -- the fan of the target after the flip
  obtain ⟨m, ρ, R⟩ := M'.exists_row (h'.pvA (show c ∈ T.A from hcA))
  have R : T.Row (S.target c) m ρ := by
    have e0 : T.org (T.pv c) = S.target c := U.apex
    rwa [e0] at R
  have C := R.cut M'
  have hv2 : 2 ≤ T.v0 (S.target c) := by rw [U.up]; omega
  have W := M'.chain R (by omega)
  obtain ⟨j, hj, hjc⟩ := R.index (h'.pvA (show c ∈ T.A from hcA)) U.apex
  have hnj : T.nx (ρ j) = c := by rw [hjc, h'.nx_pv (show c ∈ T.A from hcA)]
  have hjI : j ∈ T.pst m ρ := mem_pst.2 ⟨hj, hnj ▸ U.wt.1⟩
  obtain ⟨a, ha, haj⟩ : ∃ a ∈ T.pst m ρ, a ≠ j :=
    exists_mem_ne (by rw [← R.v0_eq]; omega) j
  obtain ⟨i, hij⟩ := exists_prv hjI
  obtain ⟨l, hjl⟩ := exists_nxt hjI
  have n1 : i ≠ j := by
    rintro rfl
    rcases hij.2.2 with h1 | h1
    · omega
    · have := h1.1 a ha
      have := h1.2 a ha
      omega
  have wj := W.nb j hjI
  have wi := W.nb i hij.1
  -- the two neighbors of the new plain triangle
  have epj : T.pv (ρ (j - 1)) = T.lk (T.pv c) := by
    have := (R.run M').lk_succ h' (show j - 1 + 1 < m by omega)
    rw [show j - 1 + 1 = j by omega, hjc] at this
    exact this.symm
  have eA : T.lk (T.pv c) ∈ T.lobe ρ (T.pst m ρ) ∅ (ρ (i + 1)) := by
    rw [← epj]
    exact (Reg.mem_exits.1 (W.gates M' C hij).2.1).1
  have eob : ρ (j + 1) = T.ob c := by
    rw [(R.step j wj.2.1).2, Reg.rot, hjc, h'.pv_pv (show c ∈ T.A from hcA)]
    rfl
  have eZ : T.lk (T.nx c) ∈ T.lobe ρ (T.pst m ρ) ∅ (ρ (j + 1)) := by
    have := Reg.Cut.lobe_self (C.rho_wind M' wj.2.1 wj.2.2.1)
    rw [eob] at this ⊢
    exact this
  have ex' : T.exits X = {x, y} := ex
  have hcase : (∀ q ∈ T.A, q ∉ X → q ∈ T.wind ρ (T.pst m ρ) ∅) ∨
      T.lk x ∉ T.wind ρ (T.pst m ρ) ∅ := by
    rcases hs with hs | ⟨q, h1, h2, h3⟩
    · refine Or.inl fun q hq hqX =>
        Reg.mem_wind.2 ⟨hq, fun i hi h1 => hqX ?_, notMem_empty q⟩
      obtain ⟨h2, h3⟩ := mem_pst.1 hi
      have h4 := ap _ ((post _).1 h3)
      rw [h'.pv_nx (R.memA h2), R.org_eq h2] at h4
      have h5 : T.nx (ρ i) ∈ X := by
        by_cases hqc : T.nx (ρ i) = c
        · exact hqc ▸ hc
        · rw [ite_eq_right hqc] at h4
          exact hs _ ((post _).1 h3) h4.symm
      have h6 := hX'.pv_mem h5
      rw [h'.pv_nx (R.memA h2)] at h6
      exact hX'.tri_sub h6 h1
    · have h4 : x ∈ X ∧ S.Link x ∧ S.lk x ∉ X := Reg.mem_exits.1 (ex ▸ mem_insert_self _ _)
      have h5 : q ∉ X := fun h5 => h4.2.2 (hX.tri_sub h5 (by
        rw [h.tri_eq h4.2.1.2.1 h1]
        exact Reg.mem_tri_self))
      refine Or.inr (W.behind_not M' C (Subset.refl _) (q := q) ?_ ((post q).2 h2) ?_)
      · have := outX _ h4.2.1.2.1 h4.2.2
        rw [show T.lk x = S.lk x from rfl, this]
        exact h1
      · have hqc : q ≠ c := fun e => h5 (e ▸ hc)
        rw [ap q h2, ite_eq_right hqc, h3]
  have two := W.two M' C hX' nd ex' hij.1 hjI n1 ⟨_, hX'.pv_mem hc, U.wt.2.2, eA⟩
    ⟨_, hX'.2 _ hc, U.wt.2.1, eZ⟩ hcase
  have hcj : ∀ {w}, c ∉ T.lobe ρ (T.pst m ρ) ∅ w :=
    Windows.post_not hjI (hnj ▸ Reg.nx_mem_tri)
  -- the component with the junction `N` can't lie in `X`
  have nZ : ¬ T.lobe ρ (T.pst m ρ) ∅ (ρ (j + 1)) ⊆ X := by
    intro hZ
    have H1 := Side.of_chain M' R hv2 hjl fun h1 => nd (hZ h1)
    have h4 := hl _ _ _ _ _ (Or.inl hr) H1 (card_lt_card ⟨hZ, fun h1 => hcj (h1 hc)⟩)
    have h5 := (H1.cap M' h4).2.2.1
    exact h5.2 (U.jn _ (eob ▸ Reg.nx_mem_tri))
  have hA := two.resolve_right nZ
  have H2 := Side.of_chain M' R hv2 hij fun h1 => nd (hA h1)
  have h4 := hl _ _ _ _ _ (Or.inl hr) H2 (card_lt_card ⟨hA, fun h1 => hcj (h1 hc)⟩)
  obtain ⟨_, g2, _, g4, _⟩ := H2.cap M' h4
  have hxA : ρ (i + 1) ∈ T.A := H2.x_mem.2.1.1
  have hyX : S.lk (S.pv (S.nb c)) ∈ X := by
    have h5 := hA H2.y_mem.1
    rw [epj, hp'] at h5
    exact h5
  -- back to `S`
  have e1 : T.pv (ρ (i + 1)) = S.lk (S.pv (S.nb c)) := by
    rw [← g2, epj, hp']
    rfl
  have e2 : S.pv (S.lk (S.pv (S.nb c))) = T.nx (ρ (i + 1)) := by
    rw [← h'.pv_pv hxA, e1]
    exact (flip_pv_out h H l1.2.1 o3 o2).symm
  have e3 : S.nx (S.lk (S.pv (S.nb c))) = ρ (i + 1) := by
    rw [← h'.nx_pv hxA, e1]
    exact (flip_nx_out o3 o2).symm
  have g5 : T.WT (T.pv (T.lk (ρ (i + 1)))) := H2.gx
  have hwA : T.lk (ρ (i + 1)) ∈ T.A := H2.x_mem.2.1.2.1
  have g6 : S.Post (T.pv (T.lk (ρ (i + 1)))) := (post _).1 g5.1
  have g7 : T.pv (T.lk (ρ (i + 1))) ≠ c := by
    rw [(R.run M').lk_succ h' wi.2.1, h'.pv_pv (R.memA (C.sub i hij.1)), ← hnj]
    intro e4
    exact n1 (R.index_inj (C.sub i hij.1) hj
      (h'.nx_inj (R.memA (C.sub i hij.1)) (R.memA hj) e4))
  obtain ⟨g8, g9⟩ := hout _ g6 g7
  have e5 : S.pv (S.lk (ρ (i + 1))) = T.pv (T.lk (ρ (i + 1))) := by
    have e6 : S.nx (T.pv (T.lk (ρ (i + 1)))) = S.lk (ρ (i + 1)) := by
      rw [← flip_nx_out (r := r) g8 g9]
      exact h'.nx_pv hwA
    rw [← e6, h.pv_nx g6.1.1]
  refine ⟨⟨?_, ?_⟩, hyX⟩
  · rw [e2]
    have : 0 < T.dm (T.nx (ρ (i + 1))) := by omega
    exact this
  · rw [e3, e5]
    exact M.wt g6

/-- the triangle behind the side `p a` of `J` is not plain with apex `p` -/
theorem DFlag.over (M : Min r S d k) (f : S.DFlag d c) :
    ¬ S.Post (S.pv (S.lk (S.pv (S.nb c)))) := by
  intro hp
  have h := M.glued
  have hbA := f.wt.nbA
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hbA)
  have R : S.Row (S.target c) m ρ := R
  obtain ⟨j, hj, hjJ⟩ := f.wt.place M R
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  obtain ⟨i, hij⟩ := exists_prv (mem_insert_self j (S.pst m ρ))
  have eA : S.lk (S.pv (S.nb c)) ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1)) := by
    rw [f.lk_pa M R hj hjJ]
    exact (Reg.mem_exits.1 (W.gates M C hij).2.1).1
  refine Windows.quiet M C (subset_insert _ _) ((C.tset_lobe M).pv_mem eA) hp ?_
  rw [h.pv_pv l1.2.1]
  exact h.dst_lk l1

/-- **Lemma 6.7 for both kinds of pairs**, for a set `X` with two links to the rest:
`v(p) = 0` for the target `p`, or case (β) holds and `X` contains an exceptional wall. -/
theorem Min.inside (M : Min r S d k) (f : S.FFlag d c ∨ S.DFlag d c) (hX : S.TSet X) (nd : d ∉ X)
    (ex : S.exits X = {x, y}) (hl : Least r S d X) (hc : c ∈ X) (hJ : S.nb c ∈ X)
    (hs : S.Seen X x (S.target c)) (hne : ∀ x' y', ¬ S.mir.Side d X x' y' (.jin c)) :
    S.Idle (S.target c) ∨ (S.FrontBeside c ∧ ∃ q ∈ X, S.FreeWish q) := by
  have h := M.glued
  rcases Nat.eq_zero_or_pos (S.v0 (S.target c)) with h0 | h0
  · exact Or.inl (M.target_idle f h0)
  · refine Or.inr ?_
    have h1 : S.FrontBeside c ∧ S.lk (S.pv (S.nb c)) ∈ X := by
      rcases f with f | f
      · exact f.inside M hX nd ex hl hc hJ h0 hs
      · exact f.inside M hX nd ex hl hc hJ h0 hs hne
    refine ⟨h1.1, _, hX.pv_mem h1.2, h1.1.1, fun h2 => ?_⟩
    obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
    have hbA := hw.nbA
    have h3 := h2.2.1
    rw [h.nx_pv (hX.1 h1.2), h.lk2 _ (h.pvA hbA), h.nx_pv hbA] at h3
    exact h3.1.1.2 (hj _ Reg.mem_tri_self)

section
variable (M : Min r S d k) (H : MinSide r S d X x y κ)
include M H

/-- if `X` has an exceptional wall, it is inner and not a `Z`: Lemma 6.5(b) -/
theorem MinSide.of_wish (hq : q ∈ X) (hw : S.FreeWish q) : S.Inn X (S.org x) ∧ κ.jins = 0 := by
  classical
  have h1 := H.first_count M
  have h2 : 0 < S.fw X := card_pos.2 ⟨q, mem_filter.2 ⟨hq, hw⟩⟩
  unfold copies at h1
  split_ifs at h1 with h3
  · exact ⟨h3, by omega⟩
  · omega

/-- if `X` has an exceptional vertex, it is inner and not a `Z`: Lemma 6.5(b) -/
theorem MinSide.of_corner (hu : S.FreeCorner X x y κ u) : S.Inn X (S.org x) ∧ κ.jins = 0 := by
  classical
  have h1 := H.first_count M
  have h2 : 0 < S.fc X x y κ := by
    obtain ⟨q, hq, e⟩ := hu.1.1
    exact card_pos.2 ⟨u, mem_filter.2 ⟨mem_image.2 ⟨q, hq, e⟩, hu⟩⟩
  unfold copies at h1
  split_ifs at h1 with h3
  · exact ⟨h3, by omega⟩
  · omega

omit H in
/-- The first step in the proof of Lemma 6.7: if a junction of `X` has a neighbor behind
its side `b` that is no junction, its vertex opposite `b` is not the special vertex `a` of a `Z`. -/
theorem Side.jin_not (H : S.Side d X x y (.jin c)) {b : D} (hb : b ∈ X) (hj : S.Jn b)
    (hn : ¬ S.Jn (S.lk b)) : S.org (S.pv b) ≠ S.org y := by
  have h := M.glued
  intro e
  obtain ⟨f1, f2, f3, f4, f5, f6, _⟩ := H.jin_facts M
  have hbA := H.ts.1 hb
  have g : S.mir.DFlag d c := H.gy.1
  rcases H.at_a M (H.ts.pv_mem hb) e with e1 | e1
  · have h1 := M.mir.behind (Or.inl g)
    have hcA := f1.1.1.1
    have e2 : S.mir.nx (S.mir.nb c) = b := by
      rw [mir_nb h hcA, mir_nx h (show S.ob c ∈ S.A from f3.1)]
      change S.pv (S.lk (S.nx c)) = b
      rw [← f5, h.pv_pv H.y_mem.2.1.1, ← e1, h.nx_pv hbA]
    rw [e2, mir_lk, mir_jn h (hj b Reg.mem_tri_self).2.1] at h1
    exact hn h1
  · refine f1.1.1.2 (hj c ?_)
    rw [← h.tri_pv hbA, e1, h.tri_nx f1.1.1.1]
    exact Reg.mem_tri_self

/-- **Lemma 6.7** for a critical pair of `S` in `X`: `X` is inner and not a `Z`, and the
target `p` has `v(p) = 0`, case (α), or case (β) holds. -/
theorem MinSide.inside (f : S.FFlag d c ∨ S.DFlag d c) (hc : c ∈ X) (hJ : S.nb c ∈ X) :
    S.Inn X (S.org x) ∧ κ.jins = 0 ∧ (S.Idle (S.target c) ∨ S.FrontBeside c) := by
  have h := M.glued
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  have hbA := hw.nbA
  have hcA := hw.1.1.1
  have hu : S.target c ≠ S.org x → S.Regular X x y κ (S.target c) := by
    refine fun h1 => ⟨⟨_, H.side.ts.pv_mem hJ, rfl⟩, h1, fun h2 => ?_⟩
    cases κ with
    | wall => simp at h2
    | jout _ => simp at h2
    | jin c' =>
      refine H.side.jin_not M hJ hj fun h3 => ?_
      rw [hw.lk_nb h] at h3
      refine hw.1.1.2 (h3 c ?_)
      rw [h.tri_pv hcA]
      exact Reg.mem_tri_self
  have hs : S.Seen X x (S.target c) := by
    by_cases h1 : S.target c = S.org x
    · exact Or.inr ⟨_, Reg.pv_mem_tri, H.side.gx.1, by rw [H.side.apex M, h1]⟩
    · exact Or.inl fun q hq he => H.side.posts_in M (hu h1) hq he
  have hne : ∀ x' y', ¬ S.mir.Side d X x' y' (.jin c) := by
    intro x' y' H1
    obtain ⟨g, _, ey⟩ : S.mir.mir.DFlag d c ∧ c ∈ X ∧
      y' = S.mir.nx (S.mir.lk (S.mir.nx c)) := H1.gy
    rw [mir_mir] at g
    have ey : y' = S.pv (S.nb c) := by
      rw [ey, mir_nx h hcA, mir_lk]
      exact mir_nx h hbA
    have ex : ({x, y} : Finset D) = {x', y'} := by rw [← H.side.ex, ← H1.ex, mir_exits]
    have hy' : y' = x ∨ y' = y := by
      have : y' ∈ ({x, y} : Finset D) := ex ▸ mem_insert_of_mem (mem_singleton_self _)
      rwa [mem_insert, mem_singleton] at this
    have hx' : x' = x ∨ x' = y := by
      have : x' ∈ ({x, y} : Finset D) := ex ▸ mem_insert_self _ _
      rwa [mem_insert, mem_singleton] at this
    rcases hy' with e | e
    · have h1 := H.side.gx.1
      rw [← e, ey] at h1
      exact g.over M h1
    · have e2 : x' = x := hx'.resolve_right fun e2 => H1.ne (e2.trans e.symm)
      have h1 := H1.at_p
      rw [e, e2, mir_dst h H.side.y_mem.2.1.1, mir_org h H.side.x_mem.2.1.1] at h1
      exact H.side.ends M h1.symm
  rcases M.inside f H.side.ts H.side.nd H.side.ex H.least hc hJ hs hne with h1 | ⟨h1, q, h2, h3⟩
  · have h4 : S.target c ≠ S.org x := fun e => by
      have h5 := H.side.v0_pos M
      rw [← e, h1.1] at h5
      omega
    obtain ⟨h5, h6⟩ := H.of_corner M ⟨hu h4, h1⟩
    exact ⟨h5, h6, Or.inl h1⟩
  · obtain ⟨h5, h6⟩ := H.of_wish M h2 h3
    exact ⟨h5, h6, Or.inr h1⟩

/-- **Lemma 6.7** for a critical pair of the mirror image; it must not be the pair that
defines `X` if `X` is a `Z`. -/
theorem MinSide.inside' (f : S.mir.FFlag d c ∨ S.mir.DFlag d c) (hc : c ∈ X) (hJ : S.ob c ∈ X)
    (hn : κ ≠ .jin c) :
    S.Inn X (S.org x) ∧ κ.jins = 0 ∧ (S.mir.Idle (S.mir.target c) ∨ S.mir.FrontBeside c) := by
  have h := M.glued
  obtain ⟨hw', hj', _, _⟩ := M.mir.flag_jn f
  have hcA : c ∈ S.A := hw'.1.1.1
  have hw : S.WT c := (mir_wt h hcA).1 hw'
  have hbA : S.ob c ∈ S.A := H.side.ts.1 hJ
  have hnb := mir_nb h hcA
  have hj : S.Jn (S.ob c) := (mir_jn h hbA).1 (hnb ▸ hj')
  have hxA := H.side.x_mem.2.1.1
  have ht : S.mir.target c = S.org (S.pv (S.ob c)) := by
    change S.mir.org (S.mir.pv (S.mir.nb c)) = _
    rw [hnb, mir_org_pv h hbA]
  have hu : S.mir.target c ≠ S.org x → S.Regular X x y κ (S.mir.target c) := by
    refine fun h1 => ⟨⟨_, H.side.ts.pv_mem hJ, ht.symm⟩, h1, fun h2 => ?_⟩
    rw [ht]
    cases κ with
    | wall => simp at h2
    | jout _ => simp at h2
    | jin c' =>
      refine H.side.jin_not M hJ hj fun h3 => ?_
      rw [show S.lk (S.ob c) = S.nx c from h.lk2 _ hw.2.1.1] at h3
      refine hw.1.1.2 (h3 c ?_)
      rw [h.tri_nx hcA]
      exact Reg.mem_tri_self
  have hs : S.mir.Seen X x (S.mir.target c) := by
    by_cases h1 : S.mir.target c = S.org x
    · refine Or.inr ⟨S.pv (S.lk x), ?_, mir_post.2 H.side.gx.1, ?_⟩
      · rw [mir_lk, mir_tri h H.side.x_mem.2.1.2.1]
        exact Reg.pv_mem_tri
      · rw [mir_org_pv h H.side.gx.1.1.1, H.side.apex M, h1]
    · refine Or.inl fun q hq he => H.side.posts_in M (hu h1) (mir_post.1 hq) ?_
      rwa [mir_org_pv h hq.1.1] at he
  have hne : ∀ x' y', ¬ S.mir.mir.Side d X x' y' (.jin c) := by
    intro x' y' H1
    rw [mir_mir] at H1
    have ey : y' = S.nx (S.lk (S.nx c)) := H1.gy.2.2
    have ex : ({x, y} : Finset D) = {x', y'} := by rw [← H.side.ex, ← H1.ex]
    have hy' : y' = x ∨ y' = y := by
      have : y' ∈ ({x, y} : Finset D) := ex ▸ mem_insert_of_mem (mem_singleton_self _)
      rwa [mem_insert, mem_singleton] at this
    have hx' : x' = x ∨ x' = y := by
      have : x' ∈ ({x, y} : Finset D) := ex ▸ mem_insert_self _ _
      rwa [mem_insert, mem_singleton] at this
    rcases hy' with e | e
    · have e2 : x' = y := hx'.resolve_left fun e2 => H1.ne (e2.trans e.symm)
      have h1 := H1.at_p
      rw [e, e2] at h1
      exact H.side.ends M h1
    · have e2 : x' = x := hx'.resolve_right fun e2 => H1.ne (e2.trans e.symm)
      have hv := H.side.vi
      have hv' := H.side.vo
      have h1 := H1.vi
      have h2 := H1.vo
      rw [e2] at h1 h2
      have hz : κ.jins = 0 → False := by
        intro hz
        rw [hz] at hv hv'
        rw [Gate.jins_jin] at h1 h2
        by_cases hi : S.Inn X (S.org x)
        · have := hv hi
          have := h1 hi
          omega
        · have := hv' hi
          have := h2 hi
          omega
      cases κ with
      | wall => exact hz rfl
      | jout _ => exact hz rfl
      | jin c' =>
        obtain ⟨f1, _, f3, f4, _⟩ := H.side.jin_facts M
        rw [e, f4] at ey
        have e3 := h.nx_inj f3.1 hbA ey
        have e4 : S.nx c' = S.nx c := by
          rw [← h.lk2 _ f1.2.1.1, e3]
          exact h.lk2 _ hw.2.1.1
        exact hn (by rw [h.nx_inj f1.1.1.1 hcA e4])
  have hl : Least r.mir S.mir d X := by
    intro T X' x' y' κ' hT
    refine H.least T X' x' y' κ' ?_
    rw [mir_mir, Rule.mir_mir] at hT
    exact hT.symm
  have hX' : S.mir.TSet X := (mir_tset h).2 H.side.ts
  have ex' : S.mir.exits X = {x, y} := by rw [mir_exits, H.side.ex]
  rcases M.mir.inside f hX' H.side.nd ex' hl hc (hnb ▸ hJ) hs hne with h1 | ⟨h1, q, h2, h3⟩
  · have h1' : S.Idle (S.mir.target c) := (mir_idle M _).1 h1
    have h4 : S.mir.target c ≠ S.org x := fun e => by
      have h5 := H.side.v0_pos M
      rw [← e, h1'.1] at h5
      omega
    obtain ⟨h5, h6⟩ := H.of_corner M ⟨hu h4, h1'⟩
    exact ⟨h5, h6, Or.inl h1⟩
  · obtain ⟨h5, h6⟩ := H.of_wish M h2 ((mir_freeWish M (H.side.ts.1 h2)).1 h3)
    exact ⟨h5, h6, Or.inr h1⟩

end
end Reg
end VertexGuards
