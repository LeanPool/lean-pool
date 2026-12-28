/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideFlag
public import LeanPool.VertexGuards.Corners.Core.SideAll

/-! # The smallest fragment: flips, exceptions, and its choice

Lemma 6.6 for all kinds of flips, Lemma 6.5(b), and the choice of `X` in the
text after Proposition 6.2. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d c s : D} {k : ℕ} {x y q : D}
  {u : V} {X : Finset D} {κ : Gate D}

/-- as many walls start at a vertex as end there, so `cop` is the same in the mirror image -/
theorem mir_cop (h : S.Glued) (u : V) : S.mir.cop u = S.cop u := by
  classical
  have s := wall_sum h fun v => if v = u then (1 : ℤ) else 0
  rw [sum_sub_distrib, sub_eq_zero, sum_boole, sum_boole, Nat.cast_inj] at s
  unfold cop
  refine Eq.trans ?_ (s.trans ?_)
  · refine congrArg card ?_
    ext q
    rw [mem_filter, mem_filter, mir_W]
    refine and_congr_right fun hq => ?_
    rw [mir_org h (Reg.mem_W.1 hq).1]
  · refine congrArg card ?_
    ext q
    rw [mem_filter]

/-- flips do not change whether `X` is inner -/
theorem flip_inn (M : Min r S d k) (hl : S.Link s) :
    (S.flip r s).Inn X u ↔ S.Inn X u := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hne : S.lk s ∉ S.tri s := hP.lk_not_mem_tri' hl.1 Reg.mem_tri_self hl
  unfold Inn
  refine forall₂_congr fun q _ => ?_
  rw [flip_wall_iff]
  refine imp_congr_right fun hw => ?_
  rw [(flip_wall (r := r) h hl hne hw).1, (flip_wall (r := r) h hl hne hw).2]

section
variable (M : Min r S d k) (H : MinSide r S d X x y κ)
include M H

/-- **Lemma 6.6**, for a link between two junctions of `X`, and for a flippable pair of
`S` or of its mirror image whose target is not `p`. -/
theorem MinSide.flip_all (hj : κ.jins = 0) (hs : s ∈ X) (hl : S.lk s ∈ X) (hf : S.Flp s)
    (hk : (S.Jn s ∧ S.Jn (S.lk s)) ∨ (∃ c, s = S.pv c ∧ S.FFlag d c ∧ S.target c ≠ S.org x) ∨
      ∃ c, s = S.nx c ∧ S.mir.FFlag d c ∧ S.mir.target c ≠ S.org x) :
    Reach r d S (S.flip r s) ∧ MinSide r (S.flip r s) d X x y κ := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  rcases hk with ⟨h1, h2⟩ | ⟨c, rfl, f, ht⟩ | ⟨c, rfl, f, ht⟩
  · exact H.flip_jn M hj hs hl hf h1 h2
  · have hc : c ∈ X := by
      have := H.side.ts.2 _ hs
      rwa [h.nx_pv f.wt.1.1.1] at this
    exact H.flip_flag M hj f hc hl ht
  · have hcA : c ∈ S.A := f.wt.1.1.1
    have e1 : S.mir.pv c = S.nx c := mir_pv h hcA
    have e2 : (S.flip r (S.nx c)).mir = S.mir.flip r.mir (S.nx c) := mir_flip hP hf M.no_am
    have hT : (S.flip r (S.nx c)).Glued := (hP.flip (r := r) hf).toGlued
    have hr : Reach r d S (S.flip r (S.nx c)) := by
      have h1 := f.reach M.mir
      rw [e1, ← e2] at h1
      have h2 := (Reach.of_mir hP M.no_am h1).1
      rwa [mir_mir] at h2
    refine ⟨hr, H.flip_side M hj hs hl hr hf.1 fun q hq hp => ?_⟩
    have hqA := H.side.ts.1 hq
    have h1 := f.apexes M.mir (q := q) (mir_post.2 hp)
    rw [e1, ← e2, mir_org_pv hT hqA] at h1
    rw [h1]
    split_ifs with e
    · exact ht
    · rw [mir_org_pv h hqA]
      exact H.side.quiet q hq hp

/-- a trivial fragment `M_j` with a wall in `X`: its center is not `p`, and the two plain triangles
beside it lie in `X` -/
theorem MinSide.caps_in (hq : q ∈ X) (hw : S.CapWish q) :
    S.org (S.pv q) ≠ S.org x ∧ S.lk (S.pv q) ∈ X ∧ S.lk (S.nx q) ∈ X := by
  have h := M.glued
  have hu := MinSide.capWish_regular M H hq hw
  have hqA := H.side.ts.1 hq
  obtain ⟨l1, l2⟩ := M.links_of_wall ⟨hqA, h.dmW q hqA hw.1⟩
  refine ⟨hu.2.1, ?_, ?_⟩
  · have h1 := H.side.posts_in M hu hw.2.2.1 (by
      rw [h.pv_pv l2.2.1]
      exact h.dst_lk l2)
    have h2 := H.side.ts.2 _ h1
    rwa [h.nx_pv l2.2.1] at h2
  · have h1 := H.side.posts_in M hu hw.2.1.1 (by
      rw [h.pv_nx l1.2.1, h.org_lk l1]
      rfl)
    have h2 := H.side.ts.pv_mem h1
    rwa [h.pv_nx l1.2.1] at h2

/-- a `Z` is inner -/
theorem MinSide.jin_in (hj : κ.jins = 1) : S.Inn X (S.org x) := by
  classical
  have h1 := H.first_count M
  unfold copies at h1
  split_ifs at h1 with h3
  · exact h3
  · omega

/-- Lemma 6.5(b): there is at most one exception. Two exceptional walls are equal, two
exceptional vertices are equal, and there are not both. -/
theorem MinSide.one_item (hj : κ.jins = 0) (hi : S.Inn X (S.org x)) :
    (∀ q ∈ X, ∀ q' ∈ X, S.FreeWish q → S.FreeWish q' → q = q') ∧
      (∀ q ∈ X, S.FreeWish q → ∀ u, (∃ w ∈ X, S.org w = u) → u ≠ S.org x → ¬ S.Idle u) ∧
      ∀ u v, (∃ w ∈ X, S.org w = u) → (∃ w ∈ X, S.org w = v) → u ≠ S.org x → v ≠ S.org x →
        S.Idle u → S.Idle v → u = v := by
  classical
  have h1 := H.first_count M
  have h2 : S.copies X (S.org x) = 1 := by
    unfold copies
    rw [ite_eq_left hi]
  have mw : ∀ q ∈ X, S.FreeWish q → q ∈ X.filter fun q => S.FreeWish q := fun q hq hw =>
    mem_filter.2 ⟨hq, hw⟩
  have mc : ∀ u, (∃ w ∈ X, S.org w = u) → u ≠ S.org x → S.Idle u →
      u ∈ (X.image S.org).filter fun u => S.FreeCorner X x y κ u := fun u hu hne hd =>
    mem_filter.2 ⟨mem_image.2 hu, ⟨hu, hne, fun h => by omega⟩, hd⟩
  unfold fw fc at h1
  refine ⟨fun q hq q' hq' h3 h4 => ?_, fun q hq h3 u hu hne h4 => ?_,
    fun u v hu hv h3 h4 h5 h6 => ?_⟩
  · exact card_le_one.1 (by omega) _ (mw q hq h3) _ (mw q' hq' h4)
  · have h5 := card_pos.2 ⟨_, mw q hq h3⟩
    have h6 := card_pos.2 ⟨_, mc u hu hne h4⟩
    omega
  · exact card_le_one.1 (by omega) _ (mc u hu h3 h5) _ (mc v hv h4 h6)

end

/-! ## The choice of a smallest fragment -/

/-- `T` with the rule `r'` is reached from `S`, or from the mirror image of `S` by the mirrored rule
-/
def Near (r : Rule V) (S : Reg D V) (d : D) (r' : Rule V) (T : Reg D V) : Prop :=
  (r' = r ∧ Reach r d S T) ∨ (r' = r.mir ∧ Reach r.mir d S.mir T)

/-- **The choice of `X`.** If some fragment is not trivial, in some complex that is reached from `S`
or from its mirror image, there is a smallest one, and the complex that contains it is a smallest
counterexample, too. -/
theorem Min.exists_minSide (M : Min r S d k)
    (hx : ∃ T X x y κ, (Reach r d S T ∨ Reach r.mir d S.mir T) ∧ T.Side d X x y κ ∧ X.card ≠ 3) :
    ∃ r' T X x y κ, Near r S d r' T ∧ Min r' T d k ∧ MinSide r' T d X x y κ := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  have hex : ∃ n, ∃ r' T X x y κ, Near r S d r' T ∧ T.Side d X x y κ ∧ X.card ≠ 3 ∧ X.card = n := by
    obtain ⟨T, X, x, y, κ, h1, h2, h3⟩ := hx
    rcases h1 with h1 | h1
    · exact ⟨_, r, T, X, x, y, κ, Or.inl ⟨rfl, h1⟩, h2, h3, rfl⟩
    · exact ⟨_, r.mir, T, X, x, y, κ, Or.inr ⟨rfl, h1⟩, h2, h3, rfl⟩
  obtain ⟨r', T, X, x, y, κ, h1, h2, h3, h4⟩ := Nat.find_spec hex
  have hM : Min r' T d k := by
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact M.reach h1
    · exact M.mir.reach h1
  refine ⟨r', T, X, x, y, κ, h1, hM, h2, h3, fun U X' x' y' κ' hU hs hc => ?_⟩
  by_contra hne
  have hU' : ∃ r'', Near r S d r'' U := by
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · rcases hU with hU | hU
      · exact ⟨_, Or.inl ⟨rfl, h1.trans hU⟩⟩
      · exact ⟨_, Or.inr ⟨rfl, (h1.mir hP M.no_am).trans hU⟩⟩
    · rcases hU with hU | hU
      · exact ⟨_, Or.inr ⟨rfl, h1.trans hU⟩⟩
      · have h5 := (Reach.of_mir hP M.no_am h1).1
        rw [Rule.mir_mir] at hU
        exact ⟨_, Or.inl ⟨rfl, h5.trans hU⟩⟩
  obtain ⟨r'', h5⟩ := hU'
  exact Nat.find_min hex (h4 ▸ hc) ⟨r'', U, X', x', y', κ', h5, hs, hne, rfl⟩

/-- **If there is no smallest fragment that is not trivial, all fragments are trivial**, in all
complexes that are reached from `S` or from its mirror image. -/
theorem Min.all_caps (M : Min r S d k)
    (hF : ∀ (r' : Rule V) (T : Reg D V) (X : Finset D) (x y : D) (κ : Gate D), Min r' T d k →
      MinSide r' T d X x y κ → False) {T : Reg D V}
    (hT : Reach r d S T ∨ Reach r.mir d S.mir T) (H : T.Side d X x y κ) : X.card = 3 := by
  by_contra hne
  obtain ⟨r', T, X, x, y, κ, _, h1, h2⟩ := M.exists_minSide ⟨T, X, x, y, κ, hT, H, hne⟩
  exact hF r' T X x y κ h1 h2

end Reg
end VertexGuards
