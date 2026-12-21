/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CloneEdges

/-! # Clone -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- The directed penalty and shadow correction terms compared in the cloning argument. -/
def clonePotential (G : V → V → Prop) (A B : Finset V) (r : ℤ) : ℤ :=
  2 * qsum G (A ∪ B) r + 4 * (r - 1) * err G A B +
    2 * ((A.card : ℤ) - 2) * arcs G B + phi2 (adj G) B

open scoped Classical in
theorem clone_split_bound (G : V → V → Prop) (f : V → V)
    (A B U W : Finset V) (a b : V) (hU : U ⊆ B) (hW : W ⊆ B) (hAB : Disjoint A B) :
    cloneSplit G f ((A ∪ B) \ (U ∪ W)) a b ≤ (A.card : ℤ) +
      (∑ x ∈ B \ (U ∪ W), bit (adj G a (f x) ∨ adj G b (f x))) := by
  have he : (A ∪ B) \ (U ∪ W) = A ∪ (B \ (U ∪ W)) := by
    ext x
    by_cases hx : x ∈ A
    · have hxu : x ∉ U := fun h => (disjoint_left.mp hAB) hx (hU h)
      have hxw : x ∉ W := fun h => (disjoint_left.mp hAB) hx (hW h)
      simp [hx, hxu, hxw]
    · simp [hx]
  have hdis : Disjoint A (B \ (U ∪ W)) :=
    disjoint_left.mpr fun _ hx hy => (disjoint_left.mp hAB) hx ((mem_sdiff.mp hy).1)
  unfold cloneSplit
  rw [he, sum_union hdis]
  apply add_le_add
  · calc
      _ ≤ ∑ _x ∈ A, (1 : ℤ) := sum_le_sum fun x _ => bit_le_one _
      _ = _ := by simp
  · apply sum_le_sum
    intro x _
    by_cases hx : (G (f x) a ∧ ¬ G (f x) b) ∨ (G (f x) b ∧ ¬ G (f x) a)
    · have hp : adj G a (f x) ∨ adj G b (f x) := by
        rcases hx with h | h
        · exact Or.inl (Or.inr h.1)
        · exact Or.inr (Or.inr h.1)
      simp [bit, hx, hp]
    · have h := bit_nonneg (adj G a (f x) ∨ adj G b (f x))
      simpa [bit, hx] using h

open scoped Classical in
theorem clone_adj_lift (G : V → V → Prop) (f : V → V) :
    adj (cloneLift G f) = cloneLift (adj G) f := rfl

open scoped Classical in
theorem clone_potential_mean (G : V → V → Prop) (f : V → V) (A B U W : Finset V)
    (r : ℤ) (a b : V) (hU : U ⊆ B) (hW : W ⊆ B) (hd : Disjoint U W)
    (hAB : Disjoint A B) (ho : oriented G) (hab : G a b) (hr : 2 ≤ r)
    (hnU : U.Nonempty) (hnW : W.Nonempty) :
    let u : ℤ := U.card
    let v : ℤ := W.card
    u * clonePotential (cloneLift G (clonePatch f U W a a)) A B r +
      v * clonePotential (cloneLift G (clonePatch f U W b b)) A B r ≤
      (u + v) * clonePotential (cloneLift G (clonePatch f U W a b)) A B r := by
  let u : ℤ := U.card
  let v : ℤ := W.card
  let OS := (A ∪ B) \ (U ∪ W)
  let OB := B \ (U ∪ W)
  let R := ∑ x ∈ OB, bit (adj G a (f x) ∨ adj G b (f x))
  have hU' : U ⊆ A ∪ B := hU.trans subset_union_right
  have hW' : W ⊆ A ∪ B := hW.trans subset_union_right
  have uq : 0 ≤ u := by positivity
  have vq : 0 ≤ v := by positivity
  have ut : 1 ≤ u := by
    change (1 : ℤ) ≤ (U.card : ℤ)
    exact_mod_cast (show 1 ≤ U.card from Finset.card_pos.mpr hnU)
  have vt : 1 ≤ v := by
    change (1 : ℤ) ≤ (W.card : ℤ)
    exact_mod_cast (show 1 ≤ W.card from Finset.card_pos.mpr hnW)
  have hq := clone_q_mean G f OS r u v a b hr uq vq ho hab
  rw [← clone_qsum_eq G f (A ∪ B) U W r a b hU' hW' hd] at hq
  have hqa : cloneQ G f OS r a a (u + v) 0 = qsum (cloneLift G (clonePatch f U W a a))
    (A ∪ B) r := by
    rw [clone_qsum_eq G f (A ∪ B) U W r a a hU' hW' hd]
    change cloneQ G f OS r a a (u + v) 0 = cloneQ G f OS r a a u v
    simp only [cloneQ, cloneD, add_mul, zero_mul, add_zero]
    simp only [add_assoc]
  have hqb : cloneQ G f OS r b b 0 (u + v) = qsum (cloneLift G (clonePatch f U W b b))
    (A ∪ B) r := by
    rw [clone_qsum_eq G f (A ∪ B) U W r b b hU' hW' hd]
    change cloneQ G f OS r b b 0 (u + v) = cloneQ G f OS r b b u v
    simp only [cloneQ, cloneD, add_mul, zero_mul, add_zero]
    simp only [add_assoc]
  rw [hqa, hqb] at hq
  have hs := clone_split_bound G f A B U W a b hU hW hAB
  change cloneSplit G f OS a b ≤ (A.card : ℤ) + R at hs
  have hs' := mul_le_mul_of_nonneg_left hs
     (show 0 ≤ (u + v) * u * v from mul_nonneg (mul_nonneg (add_nonneg uq vq) uq) vq)
  have hpot := clone_phi_mean (adj G) f B U W a b hU hW hd (adj_symm0 ho)
      (show adj G a b from Or.inl hab)
  dsimp only at hpot
  simp only [← clone_adj_lift] at hpot
  change u * _ + v * _ - (u + v) * _ = -2 * (u + v) * u * v * (R + u + v) at hpot
  have he := clone_err_mean G f A B U W a b hU hW hd hAB ho hab
  have hb' := clone_arc_mean G f B U W a b hU hW hd ho hab
  dsimp only at he hb' ⊢
  change u * _ + v * _ = (u + v) * _ - (u + v) * u * v at he hb'
  change u * _ + v * _ ≤ (u + v) * _ at ⊢
  unfold clonePotential
  have ht := mul_nonneg (show 0 ≤ (u + v) * u * v from
      mul_nonneg (mul_nonneg (add_nonneg uq vq) uq) vq)
    (show 0 ≤ u + v - 2 by omega)
  have he' := congrArg (fun z : ℤ => 4 * (r - 1) * z) he
  have hb2 := congrArg (fun z : ℤ => 2 * ((A.card : ℤ) - 2) * z) hb'
  ring_nf at hq hs' hpot he' hb2 ht ⊢
  linarith only [hq, hs', hpot, he', hb2, ht]

open scoped Classical in
theorem clone_phi_cap (G : V → V → Prop) (B : Finset V) (ho : oriented G) :
    phi2 (adj G) B ≤ 2 * (B.card : ℤ) * arcs G B := by
  let R := adj G
  have hR : symm0 R := adj_symm0 ho
  have h0 (x y z : V) :
      bit (R x z ∨ R y z) = bit (R x z) + bit (R y z) - bit (R x z) * bit (R y z) := by
    by_cases h1 : R x z <;> by_cases h2 : R y z <;> simp [bit, h1, h2]
  have h₁ : (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, bit (R x y) * bit (R x z)) =
      squares R B := by
    unfold squares deg
    simp only [←mul_sum, ←sum_mul, pow_two]
  have h₂ : (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, bit (R x y) * bit (R y z)) =
      squares R B := by
    rw [sum_comm, ←h₁]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    have hh : R x y ↔ R y x := ⟨hR.2 x y, hR.2 y x⟩
    simp only [hh]
  have hp : phi2 R B =
      ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, bit (R x y) * bit (R x z ∨ R y z) := by
    simp only [h0, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ←mul_assoc, h₁, h₂]
    unfold phi2 tri6
    ring
  have harc : arcs R B = 2 * arcs G B := by
    change arcs (adj G) B = _
    simp only [arcs, deg, bit_adj ho, sum_add_distrib, two_mul]
    congr 1
    exact sum_comm
  change phi2 R B ≤ _
  rw [hp, show 2 * (B.card : ℤ) * arcs G B = (B.card : ℤ) * (2 * arcs G B) by ring, ←harc]
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, ∑ _z ∈ B, bit (R x y) * 1 := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left (bit_le_one _) (bit_nonneg _)
    _ = _ := by
      simp only [mul_one, sum_const, nsmul_eq_mul, arcs, deg, mul_sum]

open scoped Classical in
theorem clone_merge_image (B : Finset V) (f : V → V) (a b : V)
    (ha : a ∈ B.image f) (hb : b ∈ B.image f) (hn : a ≠ b) :
    let U := B.filter fun x => f x = a
    let W := B.filter fun x => f x = b
    (B.image (clonePatch f U W a a)).card < (B.image f).card := by
  classical
  dsimp only
  refine lt_of_le_of_lt (card_le_card (t := (B.image f).erase b) ?_) ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    by_cases hxa : f x = a
    · simp [clonePatch, hx, hxa, mem_erase, ha, hn]
    · by_cases hxb : f x = b
      · simp [clonePatch, hx, hxb, mem_erase, ha, hn]
      · simp [clonePatch, hx, hxa, hxb, mem_erase, mem_image_of_mem f hx]
  · exact card_erase_lt_of_mem hb

open scoped Classical in
theorem clone_potential_bound {G : V → V → Prop} (A B : Finset V) (r : ℤ)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B) (hr : 2 ≤ r)
    (base : ∀ G' : V → V → Prop, oriented G' → clean G' → arcs G' B = 0 →
      3 * qsum G' (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G' A B) :
    3 * clonePotential G A B r ≥ 2 * r * (r - 1) * (2 * r - 1) := by
  classical
  have solve : ∀ k : ℕ, ∀ f : V → V, (B.image f).card = k →
      3 * clonePotential (cloneLift G f) A B r ≥ 2 * r * (r - 1) * (2 * r - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f hk
      by_cases hex : ∃ a ∈ B.image f, ∃ b ∈ B.image f, G a b
      · obtain ⟨a, ha, b, hb, hab⟩ := hex
        let U := B.filter fun x => f x = a
        let W := B.filter fun x => f x = b
        have hU : U ⊆ B := filter_subset _ _
        have hW : W ⊆ B := filter_subset _ _
        have hn : a ≠ b := fun h => ho.1 b (h ▸ hab)
        have hUW : Disjoint U W := by
          apply disjoint_left.mpr
          intro x hx hy
          exact hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
        have hUn : U.Nonempty := by
          obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
          exact ⟨x, mem_filter.mpr ⟨hx, hxa⟩⟩
        have hWn : W.Nonempty := by
          obtain ⟨x, hx, hxb⟩ := mem_image.mp hb
          exact ⟨x, mem_filter.mpr ⟨hx, hxb⟩⟩
        have hself : clonePatch f U W a b = f := by
          funext x
          by_cases hxU : x ∈ U
          · simp [clonePatch, hxU, (mem_filter.mp hxU).2]
          · by_cases hxW : x ∈ W
            · simp [clonePatch, hxU, hxW, (mem_filter.mp hxW).2]
            · simp [clonePatch, hxU, hxW]
        have hp := clone_potential_mean G f A B U W r a b hU hW hUW hd ho hab hr hUn hWn
        dsimp only at hp
        rw [hself] at hp
        have hlt1 : (B.image (clonePatch f U W a a)).card < k :=
          lt_of_lt_of_le (clone_merge_image B f a b ha hb hn) (le_of_eq hk)
        have hswap : clonePatch f W U b b = clonePatch f U W b b := by
          funext x
          by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ W <;> simp [clonePatch, h1, h2]
        have hlt2 : (B.image (clonePatch f U W b b)).card < k := by
          rw [←hswap]
          exact lt_of_lt_of_le (clone_merge_image B f b a hb ha (Ne.symm hn)) (le_of_eq hk)
        by_cases hleft : clonePotential (cloneLift G (clonePatch f U W a a)) A B r ≤
            clonePotential (cloneLift G f) A B r
        · have hh := ih _ hlt1 (clonePatch f U W a a) rfl
          linarith
        · have hright : clonePotential (cloneLift G (clonePatch f U W b b)) A B r ≤
              clonePotential (cloneLift G f) A B r := by
            by_contra! hr'
            have hu : 0 < (U.card : ℤ) := by exact_mod_cast card_pos.mpr hUn
            have hv : 0 < (W.card : ℤ) := by exact_mod_cast card_pos.mpr hWn
            have hh1 := mul_lt_mul_of_pos_left (lt_of_not_ge hleft) hu
            have hh2 := mul_lt_mul_of_pos_left hr' hv
            ring_nf at hp hh1 hh2
            linarith only [hp, hh1, hh2]
          have hh := ih _ hlt2 (clonePatch f U W b b) rfl
          linarith
      · have hz (x y : V) (hx : x ∈ B) (hy : y ∈ B) : ¬ cloneLift G f x y :=
          fun h => hex ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy, h⟩
        have hza : arcs (cloneLift G f) B = 0 := by
          unfold arcs deg
          apply sum_eq_zero
          intro x hx
          apply sum_eq_zero
          intro y hy
          simp [bit, hz x y hx hy]
        have hzd (x : V) (hx : x ∈ B) : deg (adj (cloneLift G f)) B x = 0 := by
          unfold deg
          apply sum_eq_zero
          intro y hy
          simp [bit, adj, hz x y hx hy, hz y x hy hx]
        have hzp : phi2 (adj (cloneLift G f)) B = 0 := by
          have h1 : squares (adj (cloneLift G f)) B = 0 := by
            unfold squares
            exact sum_eq_zero fun x hx => by simp [hzd x hx]
          have h2 : tri6 (adj (cloneLift G f)) B = 0 := by
            unfold tri6
            apply sum_eq_zero
            intro x hx
            apply sum_eq_zero
            intro y hy
            apply sum_eq_zero
            intro z _
            simp [bit, adj, hz x y hx hy, hz y x hy hx]
          simp [phi2, h1, h2]
        have hh := base (cloneLift G f) (clone_oriented_pull ho f) (clone_clean_pull ho hc f) hza
        simp only [clonePotential, hza, hzp, mul_zero, add_zero] at ⊢
        ring_nf at hh ⊢
        linarith only [hh]
  exact solve _ id rfl

open scoped Classical in
theorem qsum_clone_bounds {G : V → V → Prop} (A B : Finset V) (r : ℤ)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B) (hr : 2 ≤ r)
    (_ha : r ≤ (A.card : ℤ)) (_hb : r ≤ (B.card : ℤ))
    (base : ∀ G' : V → V → Prop, oriented G' → clean G' → arcs G' B = 0 →
      3 * qsum G' (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G' A B) :
    (3 * qsum G (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B -
      3 * ((A.card : ℤ) + (B.card : ℤ) - 2) * arcs G B) ∧
    (6 * qsum G (A ∪ B) r ≥ 2 * r * (r - 1) * (2 * r - 1) - 12 * (r - 1) * err G A B -
      6 * ((A.card : ℤ) - 2) * arcs G B - 3 * phi2 (adj G) B) := by
  have hp := clone_potential_bound A B r ho hc hd hr base
  unfold clonePotential at hp
  have hc' := clone_phi_cap G B ho
  constructor <;> ring_nf at hp hc' ⊢ <;> linarith only [hp, hc']

end Fdf
