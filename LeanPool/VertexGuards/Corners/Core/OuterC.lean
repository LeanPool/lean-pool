/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.OuterB
public import LeanPool.VertexGuards.Corners.Core.OuterTwo

/-! # An outer fragment: its convex vertices are the ends of one loaded wall

The third step in the proof of Lemma 8.3. The vertices of an outer fragment `X` other than `p` have
together a charge of at most 2. So two convex ones are the two ends of one loaded wall, and all
others have
charge 0. Then `p` is convex in `X`, too, λ(X) = 2, and the triangles of `X` at both of its links
are plain,
with a wall at `p`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' q q' x y w : D} {k : ℕ}
  {X : Finset D} {u v p : V} {κ : Gate D} {A : Finset V} {j : ℕ}

/-- every vertex is an end of at most one loaded wall -/
theorem Min.wish_eq (M : Min r S d k) (hq : q ∈ S.A) (hq' : q' ∈ S.A) (h1 : 0 < S.dm q)
    (h2 : 0 < S.dm q') (e : S.org q = u ∨ S.dst q = u) (e' : S.org q' = u ∨ S.dst q' = u) :
    q = q' := by
  have h := M.glued
  have w1 : S.Wall q := ⟨hq, h.dmW q hq h1⟩
  have w2 : S.Wall q' := ⟨hq', h.dmW q' hq' h2⟩
  rcases e with e | e <;> rcases e' with e' | e'
  · exact M.exact _ _ w1 w2 (e.trans e'.symm)
  · exact (M.one_wish' hq hq' h1 h2 (e.trans e'.symm)).elim
  · exact (M.one_wish' hq' hq h2 h1 (e'.trans e.symm)).elim
  · exact M.exact_dst w1 w2 (e.trans e'.symm)

/-- two convex vertices of `X` other than `p` are the ends of one loaded wall; otherwise the sum
of the
charges would be too large -/
theorem MinSide.outer_pair (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0)
    (ho : ¬ S.Inn X (S.org x)) (hu : u ∈ S.nms X) (hv : v ∈ S.nms X) (huv : u ≠ v)
    (hup : u ≠ S.org x) (hvp : v ≠ S.org x) (lu : (S.res X).tot u < 1)
    (lv : (S.res X).tot v < 1) :
    ∃ q ∈ X, 0 < S.dm q ∧ ((S.org q = u ∧ S.dst q = v) ∨ (S.org q = v ∧ S.dst q = u)) := by
  classical
  have H := h.side
  have hm := h.minS
  by_contra hno
  push Not at hno
  have pay : ∀ w ∈ S.nms X, w ≠ S.org x → (S.res X).tot w < 1 → ∃ A, S.Pay X w A := by
    intro w hw hp hl
    rcases hm.pay M hw hp hl with h1 | ⟨q, hq, h1, _⟩ | h1 | h1
    · exact h1
    · exact (hm.no_free M (Or.inl ho) hq h1).elim
    · exact ((h.unc_outer M hκ ho w).1 h1).elim
    · exact ((h.unc_outer M hκ ho w).2 h1).elim
  obtain ⟨A, hA⟩ := pay u hu hup lu
  obtain ⟨B, hB⟩ := pay v hv hvp lv
  have hd : Disjoint A B := Pay.disjoint M hm hA hB huv lu lv fun q hq h1 =>
    ⟨fun h2 => (hno q hq h1).1 h2.1 h2.2, fun h2 => (hno q hq h1).2 h2.1 h2.2⟩
  have hp : S.org x ∉ A ∪ B := by
    rw [mem_union, not_or]
    exact ⟨Pay.not_p M hm hup hA, Pay.not_p M hm hvp hB⟩
  have hpn : S.org x ∈ S.nms X := mem_nms.2 ⟨x, H.x_mem.1, rfl⟩
  have h1 := sum_le_sum_of_subset_of_nonneg
    (insert_subset hpn (union_subset hA.sub hB.sub)) fun v _ _ => M.net_nonneg H.ts v
  rw [sum_insert hp, sum_union hd, h.sum_outer M ho] at h1
  have h2 := (h.net_outer M ho).1
  have h3 := hA.two
  have h4 := hB.two
  omega

/-- the ends of this wall are the only convex vertices besides `p`, and the angles at the copies
of `p` have a
sum of less than 180 degrees -/
theorem MinSide.outer_wish (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0)
    (ho : ¬ S.Inn X (S.org x)) :
    ∃ q ∈ X, 0 < S.dm q ∧ S.org q ≠ S.org x ∧ S.dst q ≠ S.org x ∧ (S.res X).tot (S.org q) < 1 ∧
      (S.res X).tot (S.dst q) < 1 ∧ (S.res X).tot (S.org x) < 1 := by
  have H := h.side
  obtain ⟨a, ha, b, hb, hab, hap, hbp, la, lb, hall⟩ := h.two_convex M ho
  obtain ⟨q, hq, h1, h2⟩ := h.outer_pair M hκ ho ha hb hab hap hbp la lb
  have key : (S.res X).tot (S.org x) < 1 := by
    refine hall fun v hv hvp lv => ?_
    by_contra hc
    rw [not_or] at hc
    obtain ⟨q', hq', h3, h4⟩ := h.outer_pair M hκ ho ha hv (Ne.symm hc.1) hap hvp la lv
    have e : q = q' := M.wish_eq (u := a) (H.ts.1 hq) (H.ts.1 hq') h1 h3
      (h2.imp And.left And.right) (h4.imp And.left And.right)
    subst e
    rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases h4 with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · exact hc.2 (h8.symm.trans h6)
    · exact hab (h8.symm.trans h6)
    · exact hab (h7.symm.trans h5)
    · exact hc.2 (h7.symm.trans h5)
  rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact ⟨q, hq, h1, by rwa [h5], by rwa [h6], by rwa [h5], by rwa [h6], key⟩
  · exact ⟨q, hq, h1, by rwa [h5], by rwa [h6], by rwa [h5], by rwa [h6], key⟩

/-- **Equation (8.2)**: there is a loaded wall `q` in `X` such that every vertex other than `p`
and the ends of `q` has charge 0. The triangles of `X` at the links `x` and `y` are plain, and
their walls end
at `p` -/
theorem MinSide.ends_outer (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0)
    (ho : ¬ S.Inn X (S.org x)) :
    ∃ q ∈ X, 0 < S.dm q ∧ S.WT (S.pv x) ∧ S.WT (S.nx y) ∧ (S.res X).tot (S.org x) < 1 ∧
      ∀ v ∈ S.nms X, v ≠ S.org x → v ≠ S.org q → v ≠ S.dst q → S.net X v = 0 := by
  classical
  have hg := M.glued
  have H := h.side
  obtain ⟨q, hq, h1, h2, h3, l1, l2, l3⟩ := h.outer_wish M hκ ho
  have hpn : S.org x ∈ S.nms X := mem_nms.2 ⟨x, H.x_mem.1, rfl⟩
  have n1 : S.org q ∈ S.nms X := mem_nms.2 ⟨q, hq, rfl⟩
  have n2 : S.dst q ∈ S.nms X := mem_nms.2 ⟨S.nx q, H.ts.2 q hq, rfl⟩
  have hne : S.org q ≠ S.dst q := M.ends_ne (H.ts.1 hq)
  -- the charges at `p`, `org q`, `dst q`
  have e1 : S.net X (S.org x) = 4 := by
    have e2 : S.E X (S.org x) = 0 := by
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
      rintro ⟨h4, h5⟩
      have := H.bare M q (H.ts.1 hq) h5
      omega
    rw [(M.net_convex H.ts hpn l3).1, H.cop_p M, copies, ite_eq_right ho, e2]
    norm_num
  have e2 := (M.net_convex H.ts n1 l1).2.2
  have e3 := (M.net_convex H.ts n2 l2).2.2
  have hl := (h.net_outer M ho).2
  have i1 : S.org q ∉ ({S.dst q} : Finset V) := by rwa [mem_singleton]
  have i2 : S.org x ∉ ({S.org q, S.dst q} : Finset V) := by
    rw [mem_insert, mem_singleton, not_or]
    exact ⟨h2.symm, h3.symm⟩
  have sub : ({S.org x, S.org q, S.dst q} : Finset V) ⊆ S.nms X :=
    insert_subset hpn (insert_subset n1 (singleton_subset_iff.2 n2))
  have hs := h.sum_outer M ho
  -- so `lam = 2`
  have hl2 : S.lam X = 2 := by
    have h4 := sum_le_sum_of_subset_of_nonneg sub fun v _ _ => M.net_nonneg H.ts v
    rw [sum_insert i2, sum_insert i1, sum_singleton, hs, e1] at h4
    omega
  have hw : S.HasWT x ∧ S.HasWT y := by
    let F : Finset D := X.filter fun q => S.HasWT q ∧ S.Link q ∧ S.lk q ∉ X
    have e4 : F.card = 2 := by
      rw [← hl2]
      unfold lam
      exact congrArg card (filter_congr fun _ _ => Iff.rfl)
    have e5 : F = {x, y} := by
      refine eq_of_subset_of_card_le (fun q hq => ?_) (by rw [e4, card_pair H.ne])
      obtain ⟨h4, _, h5, h6⟩ := mem_filter.1 hq
      rw [mem_insert, mem_singleton]
      exact H.exit_cases h4 h5 h6
    have h4 : x ∈ F := by rw [e5]; exact mem_insert_self _ _
    have h5 : y ∈ F := by rw [e5]; exact mem_insert_of_mem (mem_singleton_self _)
    exact ⟨(mem_filter.1 h4).2.1, (mem_filter.1 h5).2.1⟩
  refine ⟨q, hq, h1, ?_, ?_, l3, fun v hv v1 v2 v3 => ?_⟩
  · obtain ⟨⟨c, hc, hc2⟩, _⟩ := hw
    rcases Reg.mem_tri.1 hc with rfl | rfl | rfl
    · exact (hc2.1.1.2 H.x_mem.2.1).elim
    · refine (H.quiet _ (H.ts.2 x H.x_mem.1) hc2.1 ?_).elim
      rw [hg.pv_nx H.x_mem.2.1.1]
    · exact hc2
  · obtain ⟨_, c, hc, hc2⟩ := hw
    rcases Reg.mem_tri.1 hc with rfl | rfl | rfl
    · exact (hc2.1.1.2 H.y_mem.2.1).elim
    · exact hc2
    · refine (H.quiet _ (H.ts.pv_mem H.y_mem.1) hc2.1 ?_).elim
      rw [hg.pv_pv H.y_mem.2.1.1]
      exact H.at_p
  · have i3 : v ∉ ({S.org x, S.org q, S.dst q} : Finset V) := by
      rw [mem_insert, mem_insert, mem_singleton, not_or, not_or]
      exact ⟨v1, v2, v3⟩
    have h4 := sum_le_sum_of_subset_of_nonneg (insert_subset hv sub)
      fun v _ _ => M.net_nonneg H.ts v
    rw [sum_insert i3, sum_insert i2, sum_insert i1, sum_singleton, hs, e1, hl2] at h4
    have h5 := M.net_nonneg H.ts v
    push_cast at h4
    omega

end Reg
end VertexGuards
