/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.OuterA

/-! # An outer fragment: the charges

The first steps in the proof of Lemma 8.3. Here the smallest fragment `X` is outer. There is no
critical pair in it, so the sum of its charges is 4 + λ(X) (`MinSide.sum_outer`). Case (iii) of
Lemma 7.4 does not occur (`MinSide.unc_outer`), and the two copies of the center `p` have together a
charge of at least 2 + λ(X) (`MinSide.net_outer`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' q x y w : D} {k : ℕ}
  {X : Finset D} {u v p : V} {κ : Gate D} {A : Finset V} {j : ℕ}

/-! ## There is no critical pair in an outer fragment -/

theorem MinSide.outer_flag (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) (f : S.FFlag d c ∨ S.DFlag d c) (h1 : c ∈ X) : S.nb c ∉ X :=
  fun h2 => ho (h.flag_inside M f h1 h2).1

theorem MinSide.outer_flag' (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) (f : S.mir.FFlag d c ∨ S.mir.DFlag d c) (h1 : c ∈ X) :
    S.ob c ∉ X := by
  intro h2
  refine ho (h.flag_inside' M f h1 h2 fun e => ?_).1
  exact ho (h.jin_in M (by rw [e, Gate.jins_jin]))

/-- the sum of the charges of an outer fragment is 4 + λ(X) -/
theorem MinSide.sum_outer (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) : ∑ v ∈ S.nms X, S.net X v = 4 + S.lam X := by
  classical
  have hg := M.glued
  have H := h.side
  have a1 : (S.cntF d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2⟩
    exact h.outer_flag M ho (Or.inl h1) hq h2
  have a2 : (S.mir.cntF d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2⟩
    rw [mir_nb hg (H.ts.1 hq)] at h2
    exact h.outer_flag' M ho (Or.inl h1) hq h2
  have b1 : (S.cntD d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2, _⟩
    exact h.outer_flag M ho (Or.inr h1) hq h2
  have b2 : (S.mir.cntD d X).card = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2, _⟩
    rw [mir_nb hg (H.ts.1 hq)] at h2
    exact h.outer_flag' M ho (Or.inr h1) hq h2
  rw [M.net_sum H.ts, H.card_exits, M.phi_eq H.ts H.nd, M.DD_eq H.ts H.nd, a1, a2, b1, b2]
  push_cast
  ring

/-! ## Case (iii) of Lemma 7.4 does not occur -/

/-- the link `x` of `X` at `p` is not the side `pv c` of a plain triangle of `X`, because `p`
would be its
apex -/
theorem Side.post_x (H : S.Side d X x y κ) (hc : c ∈ X) (hw : S.Post c) :
    S.pv c ≠ x := by
  intro e
  exact H.quiet c hc hw (by rw [e])

theorem Side.post_y (H : S.Side d X x y κ) (hc : c ∈ X) (hw : S.Post c) :
    S.nx c ≠ y := by
  intro e
  refine H.quiet c hc hw ?_
  rw [← H.at_p, ← e]
  rfl

/-- the triangle behind `x` is not a junction -/
theorem Side.behind_x (H : S.Side d X x y κ) : ¬ S.Jn (S.lk x) :=
  fun h1 => h1.no_wall Reg.pv_mem_tri H.gx.1.1

/-- Let `X` be an A, and let `t` and `J` be the triangles of the reflex pair that defines it. A
plain triangle
whose side `pv c'` is the link `y` of `X` does not form a reflex pair with `J`. For the third
neighbor of `J`
would then be a junction by Lemma 5.8, but it is `t` -/
theorem Side.jout_not (M : Min r S d k) (H : S.Side d X x y (.jout c))
    (e : S.pv c' = y) : ¬ S.DFlag d c' := by
  intro f
  have hg := M.glued
  obtain ⟨f0, _, h2⟩ := H.gy
  have hn : S.nb c ∈ S.A := f0.wt.2.2.2.1
  have h3 := M.behind (Or.inl f)
  have e1 : S.nx (S.nb c') = S.nb c := by
    change S.nx (S.lk (S.pv c')) = _
    rw [e, h2, hg.lk2 _ (hg.pvA hn), hg.nx_pv hn]
  rw [e1, show S.lk (S.nb c) = S.pv c from hg.lk2 _ f0.wt.2.2.1] at h3
  refine h3.no_wall (q := c) ?_ f0.wt.1.1
  rw [hg.tri_pv f0.wt.1.1.1]
  exact Reg.mem_tri_self

/-- **case (iii) of Lemma 7.4 does not occur in an outer fragment**, in neither orientation -/
theorem MinSide.unc_outer (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0)
    (ho : ¬ S.Inn X (S.org x)) (v : V) : ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v := by
  have hg := M.glued
  have H := h.side
  constructor
  · rintro ⟨q, hq, f, _⟩
    have h1 := h.outer_flag M ho (Or.inr f) hq
    rcases H.exit_cases (H.ts.pv_mem hq) f.wt.2.2 h1 with e | e
    · exact H.post_x hq f.wt.1 e
    · cases κ with
      | wall =>
        refine f.jn.no_wall (q := S.nx (S.lk y)) ?_ H.gy.1.1
        rw [show S.nb q = S.lk y by rw [← e]; rfl]
        exact Reg.nx_mem_tri
      | jout c => exact H.jout_not M e f
      | jin c => simp at hκ
  · rintro ⟨q, hq, f, _⟩
    obtain ⟨hw, _, _, _, hj, _⟩ := M.mir_dflag f
    have h1 := h.outer_flag' M ho (Or.inr f) hq
    rcases H.exit_cases (H.ts.2 _ hq) hw.2.1 h1 with e | e
    · refine H.behind_x ?_
      rw [← e]
      exact hj
    · exact H.post_y hq hw.1 e

/-! ## The copies of `p` -/

/-- a plain triangle of `X` with the vertex `p` has its wall at `p`, because `p` is not its apex -/
theorem Side.at_p_cases (M : Min r S d k) (H : S.Side d X x y κ) (hq : q ∈ X) (hl : S.Link q)
    (hw : S.HasWT q) (he : S.org q = S.org x ∨ S.dst q = S.org x) :
    (S.Post (S.nx q) ∧ S.org (S.nx q) = S.org x) ∨
      (S.Post (S.pv q) ∧ S.dst (S.pv q) = S.org x) := by
  have hg := M.glued
  have hqA := H.ts.1 hq
  obtain ⟨c, hc, hc2⟩ := hw
  rcases Reg.mem_tri.1 hc with rfl | rfl | rfl
  · exact (hc2.1.1.2 hl).elim
  · rcases he with e | e
    · refine (H.quiet _ (H.ts.2 q hq) hc2.1 ?_).elim
      rw [hg.pv_nx hqA, e]
    · exact Or.inl ⟨hc2.1, e⟩
  · rcases he with e | e
    · refine Or.inr ⟨hc2.1, ?_⟩
      rw [hg.dst_pv hqA, e]
    · refine (H.quiet _ (H.ts.pv_mem hq) hc2.1 ?_).elim
      rw [hg.pv_pv hqA]
      exact e

/-- **Equation (8.1)**: the two copies of `p` have together a charge of at least 2 + λ(X); and
λ(X) ≤ 2 -/
theorem MinSide.net_outer (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) :
    2 + (S.lam X : ℤ) ≤ S.net X (S.org x) ∧ S.lam X ≤ 2 := by
  classical
  have hg := M.glued
  have H := h.side
  have hxA := H.x_mem.2.1.1
  -- links of plain triangles at `p`, sorted by the end of the wall that is `p`; at most one of
  -- each kind
  let P : Finset D := X.filter fun q => S.Post (S.nx q) ∧ S.org (S.nx q) = S.org x
  let Q : Finset D := X.filter fun q => S.Post (S.pv q) ∧ S.dst (S.pv q) = S.org x
  have cP : P.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 hb
    exact hg.nx_inj (H.ts.1 a1) (H.ts.1 b1) (M.exact _ _ a2.1 b2.1 (a3.trans b3.symm))
  have cQ : Q.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 hb
    have e := M.exact_dst a2.1 b2.1 (a3.trans b3.symm)
    rw [← hg.nx_pv (H.ts.1 a1), e, hg.nx_pv (H.ts.1 b1)]
  -- `U` and `lam` are numbers of such darts
  let F1 : Finset D := X.filter fun q => S.HasWT q ∧ S.lk q ∈ X ∧
    ((S.Mk q ∧ S.org q = S.org x) ∨ (S.Mk (S.lk q) ∧ S.dst q = S.org x))
  let F2 : Finset D := X.filter fun q => S.HasWT q ∧ S.Link q ∧ S.lk q ∉ X
  have e1 : S.U X (S.org x) = F1.card := by
    unfold U
    exact congrArg card (filter_congr fun _ _ => Iff.rfl)
  have e2 : S.lam X = F2.card := by
    unfold lam
    exact congrArg card (filter_congr fun _ _ => Iff.rfl)
  have hdis : Disjoint F1 F2 := disjoint_left.2 fun q h1 h2 =>
    (mem_filter.1 h2).2.2.2 (mem_filter.1 h1).2.2.1
  have hsub : F1 ∪ F2 ⊆ P ∪ Q := by
    intro q hq
    have h0 : q ∈ X ∧ S.Link q ∧ S.HasWT q ∧ (S.org q = S.org x ∨ S.dst q = S.org x) := by
      rcases mem_union.1 hq with h1 | h1
      · obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 h1
        refine ⟨h2, ?_, h3, h5.imp And.right And.right⟩
        rcases h5 with h5 | h5
        · exact h5.1.1
        · exact (hg.link_lk (H.ts.1 h2)).1 h5.1.1
      · obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 h1
        refine ⟨h2, h4, h3, ?_⟩
        rcases H.exit_cases h2 h4 h5 with e | e
        · exact Or.inl (by rw [e])
        · exact Or.inr (by rw [e, H.at_p])
    obtain ⟨h1, h2, h3, h4⟩ := h0
    rcases H.at_p_cases M h1 h2 h3 h4 with h5 | h5
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h5⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h5⟩)
  have hc : F1.card + F2.card ≤ 2 := by
    rw [← card_union_of_disjoint hdis]
    have := card_le_card hsub
    have := card_union_le P Q
    omega
  have hl : F2.card ≤ 2 := by omega
  have e3 : (S.res X).cop (S.org x) = 2 := by
    rw [H.cop_p M, copies, ite_eq_right ho]
  have e4 : S.E X (S.org x) = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2⟩
    have := H.bare M q (H.ts.1 hq) h2
    omega
  refine ⟨?_, by omega⟩
  unfold net
  rw [e1, e2, e3, e4]
  push_cast
  omega

end Reg
end VertexGuards
