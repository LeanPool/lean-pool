/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideCount
public import LeanPool.VertexGuards.Corners.Core.SideWords

/-! # The first count for the whole complex

Lemma 11.1: the count of Lemma 6.5, with `S` in place of the fragment `X`.
-/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {i j : ℕ}

open Classical in
/-- if the inner components at `u` are single triangles, their walls are loaded and not exceptional,
and there is one less of them than there are plain triangles with apex `u` -/
theorem Min.caps_at (M : Min r S d k) (R : S.Row u m ρ)
    (hc : ∀ i j, Nxt (S.pst m ρ) i j → i < j →
      (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3) :
    S.v0 u - 1 ≤ ((S.A.filter fun q => S.CapWish q).filter fun q => S.org (S.pv q) = u).card := by
  have h := M.glued
  rcases Nat.lt_or_ge (S.v0 u) 2 with hv | hv
  · omega
  · have hne : (S.pst m ρ).Nonempty := card_pos.1 (by rw [← R.v0_eq]; omega)
    obtain ⟨a, ha, hlast⟩ := exists_last_post hne
    have C := R.cut M
    have W := M.chain R (by omega)
    have e : (((S.pst m ρ).erase a).image fun i => S.nx (ρ (i + 1))) ⊆
        (S.A.filter fun q => S.CapWish q).filter fun q => S.org (S.pv q) = u := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
      obtain ⟨h1, h2⟩ := mem_erase.1 hi
      obtain ⟨j, hn⟩ := exists_nxt h2
      have hij : i < j := by
        rcases hn.2.2 with h3 | h3
        · exact h3.1
        · have := h3.1 a ha
          have := hlast i h2
          omega
      have h3 := Side.of_chain (d' := ρ i) M R hv hn (Windows.post_not h2 Reg.mem_tri_self)
      have h8 := (W.nb i h2).2.1
      have h7 := R.memA h8
      refine mem_filter.2 ⟨mem_filter.2 ⟨h.nxA _ h7, h3.capWish M (hc i j hn hij)⟩, ?_⟩
      rw [h.pv_nx h7, R.org_eq h8]
    refine le_trans (le_of_eq ?_) (card_le_card e)
    rw [card_image_of_injOn, card_erase_of_mem ha, ← R.v0_eq]
    intro i hi j hj e
    have hi := (W.nb i (mem_erase.1 (mem_coe.1 hi)).2).2.1
    have hj := (W.nb j (mem_erase.1 (mem_coe.1 hj)).2).2.1
    have := R.index_inj hi hj (h.nx_inj (R.memA hi) (R.memA hj) e)
    omega

/-- **Lemma 11.1.** If at every hub the components with one inner interval are single
triangles, then every loaded wall belongs to one of them, and `v(u)` is at least 1 for every vertex
`u`. -/
theorem Min.count_all (M : Min r S d k)
    (hc : ∀ (z : V) (m : ℕ) (ρ : ℕ → D) (i j : ℕ), S.Row z m ρ → 2 ≤ S.v0 z →
      Nxt (S.pst m ρ) i j → i < j → (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3) :
    (∀ q ∈ S.A, 0 < S.dm q → S.CapWish q) ∧ ∀ x ∈ S.A, ¬ S.Idle (S.org x) := by
  classical
  have h := M.glued
  set N := S.A.image S.org with hN
  set P := S.A.filter fun q => S.Post q with hP
  set Q := S.A.filter fun q => 0 < S.dm q with hQ
  have horg : ∀ q ∈ S.A, S.org q ∈ N := fun q hq => mem_image.2 ⟨q, hq, rfl⟩
  have wl : ∀ q ∈ Q, S.Wall q := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    exact ⟨h1, h.dmW q h1 h2⟩
  have w1 : S.W.card = P.card + Q.card := by
    have e1 : S.W = P ∪ Q := by
      ext q
      simp only [Reg.mem_W, hP, hQ, mem_union, mem_filter]
      constructor
      · intro h1
        rcases Nat.eq_zero_or_pos (S.dm q) with h3 | h3
        · exact Or.inl ⟨h1.1, h1, h3⟩
        · exact Or.inr ⟨h1.1, h3⟩
      · rintro (⟨_, h2, _⟩ | ⟨h1, h2⟩)
        · exact h2
        · exact ⟨h1, h.dmW q h1 h2⟩
    have e2 : Disjoint P Q := disjoint_left.2 fun q h1 h2 => by
      have h3 := (mem_filter.1 h1).2.2
      have h4 := (mem_filter.1 h2).2
      omega
    rw [e1, card_union_of_disjoint e2]
  -- one wall starts at each vertex
  have w2 : N.card = S.W.card := by
    have e1 : N = S.W.image S.org := by
      ext u
      constructor
      · intro hu
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hu
        obtain ⟨m, ρ, R⟩ := M.exists_row hq
        exact mem_image.2 ⟨ρ 0, Reg.mem_W.2 R.first, R.org_eq R.pos⟩
      · intro hu
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hu
        exact horg q (Reg.mem_W.1 hq).1
    rw [e1, card_image_of_injOn]
    exact fun a ha b hb e => M.exact a b (Reg.mem_W.1 (mem_coe.1 ha)) (Reg.mem_W.1 (mem_coe.1 hb)) e
  have p1 : P.card = ∑ u ∈ N, S.v0 u := by
    rw [card_eq_sum_card_fiberwise (f := fun q => S.org (S.pv q)) (t := N)
      fun q hq => horg _ (h.pvA (mem_filter.1 hq).1)]
    exact sum_congr rfl fun u _ => (v0_posts h u).symm
  have p2 : ∑ u ∈ N, (S.v0 u - 1) ≤ (S.A.filter fun q => S.CapWish q).card := by
    rw [card_eq_sum_card_fiberwise (f := fun q => S.org (S.pv q)) (t := N)
      fun q hq => horg _ (h.pvA (mem_filter.1 hq).1)]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hu
    obtain ⟨m, ρ, R⟩ := M.exists_row hq
    rcases Nat.lt_or_ge (S.v0 (S.org q)) 2 with hv | hv
    · have : S.v0 (S.org q) - 1 = 0 := by omega
      rw [this]
      exact Nat.zero_le _
    · exact M.caps_at R fun i j hn hij => hc _ m ρ i j R hv hn hij
  have b1 : 2 * Q.card ≤ (N.filter fun u => ¬ S.Bare u).card := by
    have e2 : Disjoint (Q.image S.org) (Q.image S.dst) := disjoint_left.2 fun u h1 h2 => by
      obtain ⟨a, ha, h3⟩ := mem_image.1 h1
      obtain ⟨b, hb, h4⟩ := mem_image.1 h2
      exact M.one_wish' (wl a ha).1 (wl b hb).1 (mem_filter.1 ha).2 (mem_filter.1 hb).2
        (h3.trans h4.symm)
    have e3 : Q.image S.org ∪ Q.image S.dst ⊆ N.filter fun u => ¬ S.Bare u := by
      intro u hu
      rcases mem_union.1 hu with hu | hu
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hu
        refine mem_filter.2 ⟨horg q (wl q hq).1, fun hb => ?_⟩
        exact (Nat.ne_of_gt (mem_filter.1 hq).2) (hb q (wl q hq).1 (Or.inl rfl))
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hu
        refine mem_filter.2 ⟨horg _ (h.nxA q (wl q hq).1), fun hb => ?_⟩
        exact (Nat.ne_of_gt (mem_filter.1 hq).2) (hb q (wl q hq).1 (Or.inr rfl))
    refine le_trans (le_of_eq ?_) (card_le_card e3)
    rw [card_union_of_disjoint e2, card_image_of_injOn, card_image_of_injOn]
    · omega
    · exact fun a ha b hb e => M.exact_dst (wl a (mem_coe.1 ha)) (wl b (mem_coe.1 hb)) e
    · exact fun a ha b hb e => M.exact a b (wl a (mem_coe.1 ha)) (wl b (mem_coe.1 hb)) e
  have s1 : N.card + ∑ u ∈ N, (S.v0 u - 1) = ∑ u ∈ N, S.v0 u +
      (N.filter fun u => ¬ S.Bare u).card +
        (N.filter fun u => S.v0 u = 0 ∧ S.Bare u).card := by
    rw [card_eq_sum_ones, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases hb : S.Bare u
    · rcases Nat.eq_zero_or_pos (S.v0 u) with h0 | h0
      · simp [hb, h0]
      · have h1 : S.v0 u ≠ 0 := by omega
        simp only [hb, h1, not_true, ite_false, false_and]
        omega
    · have h0 : S.v0 u = 0 := by
        by_contra hc
        exact hb (M.bare (by omega))
      simp [hb, h0]
  have c1 : (S.A.filter fun q => S.CapWish q) ⊆ Q := fun q hq =>
    mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.1⟩
  have c2 := card_le_card c1
  constructor
  · intro q hq h0
    have e := eq_of_subset_of_card_le c1 (by omega)
    exact (mem_filter.1 (e.symm ▸ mem_filter.2 ⟨hq, h0⟩ : q ∈ S.A.filter fun q => S.CapWish q)).2
  · intro x hx hi
    have h1 : (N.filter fun u => S.v0 u = 0 ∧ S.Bare u).card = 0 := by omega
    have h2 : S.org x ∈ N.filter fun u => S.v0 u = 0 ∧ S.Bare u :=
      mem_filter.2 ⟨horg x hx, hi⟩
    rw [card_eq_zero] at h1
    rw [h1] at h2
    exact notMem_empty _ h2

end Reg
end VertexGuards
