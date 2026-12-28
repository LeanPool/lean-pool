/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Posts
public import LeanPool.VertexGuards.Corners.Core.Run
public import LeanPool.VertexGuards.Corners.Core.Groups
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Taking out a fan: the number of groups

The first inequality of Lemma 5.1, in a form that also serves for
Proposition 5.6. A set `K` of triangles is taken out of a smallest counterexample: the
fan of a vertex `z`, and perhaps one more triangle. If all groups of the rest had good sets with few
vertices, these sets together with `z` would be a good set of `S`. So there must be many groups
(`Min.step`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j : ℕ}

/-- flips change neither the sides in use nor their partners nor the demands -/
theorem _root_.VertexGuards.Reach.frame {S T : Reg D V} (h : Reach r d S T) :
    T.A = S.A ∧ T.lk = S.lk ∧ T.dm = S.dm ∧ T.am = S.am := ⟨h.A, h.lk, h.dm, h.am⟩

omit [DecidableEq D] in
theorem Glued.org_lk (h : S.Glued) (hx : S.Link x) : S.org (S.lk x) = S.dst x := h.ends x hx

/-- `val6` as a sum over the sides -/
theorem val6_res_sum (S : Reg D V) (C : Finset D) : (S.res C).val6 =
    ∑ x ∈ C, (1 + 3 * (if (S.res C).Link x then 0 else 1) + 6 * S.dm x + 12 * S.am x) := by
  have e : (S.res C).W.card = ∑ x ∈ C, (if (S.res C).Link x then 0 else 1) := by
    rw [W, card_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  have e2 : (S.res C).val6 = C.card + 3 * (S.res C).W.card + 6 * (∑ x ∈ C, S.dm x) +
      12 * (∑ x ∈ C, S.am x) := rfl
  rw [e2, e, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    card_eq_sum_ones]

/-- `val6` is additive over sets of triangles between which there is no link -/
theorem val6_fiber {ι : Type*} [DecidableEq ι] {B : Finset D} (hB : B ⊆ S.A) (f : D → ι)
    (s : Finset ι) (hs : ∀ x ∈ B, f x ∈ s)
    (hl : ∀ x ∈ B, S.Link x → S.lk x ∈ B → f (S.lk x) = f x) :
    ∑ g ∈ s, (S.res (B.filter fun x => f x = g)).val6 = (S.res B).val6 := by
  rw [val6_res_sum S B, ← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun g _ => ?_
  rw [val6_res_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  have e : (S.res (B.filter fun x => f x = g)).Link x ↔ (S.res B).Link x := by
    rw [link_res hB, link_res ((filter_subset _ _).trans hB)]
    constructor
    · rintro ⟨_, a2, a3⟩
      exact ⟨h1, a2, (mem_filter.1 a3).1⟩
    · rintro ⟨_, a2, a3⟩
      exact ⟨hx, a2, mem_filter.2 ⟨a3, (hl x h1 a2 a3).trans h2⟩⟩
  simp only [e]

omit [DecidableEq D] in
theorem mem_clss {E : Finset D} {g : Quot (S.Nb E)} :
    g ∈ S.clss E ↔ ∃ x ∈ E, S.cls E (S.org x) = g := by
  classical
  simp only [clss, mem_image]

omit [DecidableEq D] in
/-- both ends of a side in `E` are in one group -/
theorem cls_side {E : Finset D} (hx : x ∈ E) : S.cls E (S.dst x) = S.cls E (S.org x) :=
  (Quot.sound ⟨x, hx, rfl, rfl⟩).symm

/-- the sum of `val6` over all groups -/
theorem sum_clv (h : S.Glued) {Y : Finset D} (hY : Y ⊆ S.A) (Q : Finset D) :
    ∑ g ∈ S.clss (Y ∪ Q), S.clv Y Q g = (S.res Y).val6 + 12 * Q.card := by
  classical
  have e1 := val6_fiber hY (fun x => S.cls (Y ∪ Q) (S.org x)) (S.clss (Y ∪ Q))
    (fun x hx => mem_clss.2 ⟨x, mem_union_left _ hx, rfl⟩) fun x hx hl _ => by
      show S.cls _ (S.org (S.lk x)) = _
      rw [h.org_lk hl]
      exact cls_side (mem_union_left _ hx)
  have e2 := card_eq_sum_card_fiberwise (s := Q) (t := S.clss (Y ∪ Q))
    (f := fun x => S.cls (Y ∪ Q) (S.org x))
    fun x hx => mem_clss.2 ⟨x, mem_union_right _ hx, rfl⟩
  rw [← e1, e2, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  unfold clv
  congr!

/-- **The number of groups.** The set `K` is taken out; `Q` are walls of `K` that become pieces of
their own. Suppose that a set of vertices is good as soon as it contains `z`, satisfies the demands
on `Q`, and is good on the rest (`close`). Let the weights of the parts and of the walls in `Q` be
so small that `val` holds with the number `n`. Then there are at least `n` groups; if there are only
`n`, then `val` is an equality and the weight of every group is divisible by 3. -/
theorem Min.step (M : Min r S d k) {K Q : Finset D} {n : ℕ} (z : V)
    (hK : S.TSet K) (hne : K.Nonempty) (hQ : ∀ q ∈ Q, q ∈ K ∧ S.Wall q)
    (close : ∀ (T : Reg D V) (G : Finset V), Reach r d S T → Same K S T →
      (∀ x ∈ S.A \ K, (S.res (S.A \ K)).Leaf x → Same (S.tri x) S T) → z ∈ G →
      (∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G) → (∀ x ∈ S.A \ K, (T.res (S.A \ K)).Fed G x) →
      (d ∈ S.A \ K → T.Hit G d) → T.Good G d)
    (val : (S.res (S.A \ K)).val6 + 12 * Q.card + 6 * (n + 1) ≤ 18 * k + 6) :
    n ≤ (S.clss (S.A \ K ∪ Q)).card ∧ ((S.clss (S.A \ K ∪ Q)).card ≤ n →
      (S.res (S.A \ K)).val6 + 12 * Q.card + 6 * (n + 1) = 18 * k + 6 ∧
      ∀ g ∈ S.clss (S.A \ K ∪ Q), S.clv (S.A \ K) Q g % 18 = 12) := by
  classical
  obtain ⟨T, h1, h2, h3, G, h4, h6, h7, h8⟩ := M.serve_all' hK hne hQ
  have h9 : k < G.card + 1 := by
    by_contra hc
    refine M.bad ⟨T, h1, insert z G, (card_insert_le _ _).trans (by omega), ?_⟩
    refine close T _ h1 h2 h3 (mem_insert_self _ _)
      (fun q hq => ?_) (fun x hx => (h7 x hx).mono (subset_insert _ _)) fun hd => ?_
    · exact (h6 q hq).imp (fun h => mem_insert_of_mem h) fun h => mem_insert_of_mem h
    · obtain ⟨y, hy, hyG⟩ := h8 hd
      exact ⟨y, hy, mem_insert_of_mem hyG⟩
  have e1 := Reg.sum_clv M.glued (sdiff_subset : S.A \ K ⊆ S.A) Q
  set gs := S.clss (S.A \ K ∪ Q) with hgs
  have e2 : ∑ g ∈ gs, (S.clv (S.A \ K) Q g + 6) =
      (∑ g ∈ gs, S.clv (S.A \ K) Q g) + gs.card * 6 := by
    rw [sum_add_distrib, sum_const_nat fun _ _ => rfl]
  have e3 : ∀ g ∈ gs, (S.clv (S.A \ K) Q g + 6) / 18 * 18 ≤ S.clv (S.A \ K) Q g + 6 :=
    fun g _ => Nat.div_mul_le_self _ _
  have e4 := sum_le_sum e3
  rw [← sum_mul] at e4
  refine ⟨by omega, fun hle => ⟨by omega, fun g hg => ?_⟩⟩
  have e5 : ∑ g ∈ gs, (S.clv (S.A \ K) Q g + 6) / 18 * 18 =
      ∑ g ∈ gs, (S.clv (S.A \ K) Q g + 6) := by
    rw [← sum_mul]
    omega
  have e6 := (sum_eq_sum_iff_of_le e3).1 e5 g hg
  omega

end Reg
end VertexGuards
