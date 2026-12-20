/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordDelete

/-! # Coord Jump -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_deg_le (G : V → V → Prop) (S : Finset V) (v : V) :
    deg G S v ≤ S.card := by
  have h := coord_deg_compl G S v
  have h0 := deg_nonneg (fun a b => ¬G a b) S v
  omega

open scoped Classical in
theorem coord_score_eq {G R : V → V → Prop} (n : ℤ) (A B : Finset V)
    (h : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, G x y ↔ R x y) :
    score G A B n = score R A B n := by
  have he (U : Finset V) (hu : U ⊆ A ∪ B) : arcs G U = arcs R U := by
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [h x (hu hx) y (hu hy)]
  have hc : links G A B = links R A B := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    unfold adj
    rw [h x (mem_union_left _ hx) y (mem_union_right _ hy),
        h y (mem_union_right _ hy) x (mem_union_left _ hx)]
  rw [score_linear, score_linear, he A subset_union_left, he B subset_union_right, hc]

open scoped Classical in
theorem coord_score_move_left {G R : V → V → Prop} (hg : oriented G) (hr : oriented R)
    (n : ℤ) (A B : Finset V) (v : V) (hv : v ∈ A) (hd : Disjoint A B)
    (h : ∀ x y, x ≠ v → y ≠ v → (G x y ↔ R x y)) :
    score R A B n ≤ score G A B n + ((A.card : ℤ) + B.card) := by
  have hneq (x : V) (hx : x ∈ (A.erase v) ∪ B) : x ≠ v := by
    rcases mem_union.mp hx with ha | hb
    · exact (mem_erase.mp ha).1
    · intro he
      subst x
      exact disjoint_left.mp hd hv hb
  have h0 : score G (A.erase v) B n = score R (A.erase v) B n :=
    coord_score_eq n _ _ (fun x hx y hy => h x y (hneq _ hx) (hneq _ hy))
  rw [score_erase_left hg A B n v hv, score_erase_left hr A B n v hv] at h0
  have h1 := coord_deg_le (adj G) A v
  have h2 := coord_deg_le (fun a b => ¬adj G a b) B v
  have h3' := deg_nonneg (adj R) A v
  have h4 := deg_nonneg (fun a b => ¬adj R a b) B v
  omega

open scoped Classical in
theorem coord_score_move {G R : V → V → Prop} (hg : oriented G) (hr : oriented R)
    (n : ℤ) (A B : Finset V) (v : V) (hd : Disjoint A B)
    (h : ∀ x y, x ≠ v → y ≠ v → (G x y ↔ R x y)) :
    score R A B n ≤ score G A B n + ((A.card : ℤ) + B.card) := by
  by_cases ha : v ∈ A
  · exact coord_score_move_left hg hr n A B v ha hd h
  by_cases hb : v ∈ B
  · rw [score_swap R A B, score_swap G A B, add_comm (A.card : ℤ)]
    exact coord_score_move_left hg hr n B A v hb hd.symm h
  have he : v ∉ A ∪ B := by simp [ha, hb]
  have hn (x : V) (hx : x ∈ A ∪ B) : x ≠ v := by rintro rfl; exact he hx
  rw [coord_score_eq (G:=G) (R:=R) n A B (fun x hx y hy => h x y (hn _ hx) (hn _ hy))]
  omega

open scoped Classical in
/-- The conditional core estimate for an oriented graph that has a positive bipartite core. -/
def coordConditional (V : Type) : Prop :=
  ∀ (G : V → V → Prop) (S : Finset V) (n : ℤ), oriented G → (S.card : ℤ) = 3 * n →
    hasCore G S n → ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      n < (A.card : ℤ) ∧ n < (B.card : ℤ) ∧ 0 < score G A B n ∧ h3 G S n ≤ 3 * pot G A B n

open scoped Classical in
theorem coord_no_jump (hu : coordConditional V)
    {G R : V → V → Prop} (hg : oriented G) (hr : oriented R)
    (n : ℤ) (S : Finset V) (hs : (S.card : ℤ) = 3 * n)
    (v : V) (h : ∀ x y, x ≠ v → y ≠ v → (G x y ↔ R x y))
    (h0 : ¬hasCore G S n) (h1 : hasCore R S n) :
    h3 R S n ≤ 3 * (S.card : ℤ) ^ 2 := by
  obtain ⟨A, B, ha, hb, hd, hna, hnb, hp, hbound⟩ := hu R S n hr hs h1
  have hn : score G A B n ≤ 0 := by
    by_contra! ht
    exact h0 ⟨A, B, ha, hb, hd, hna, hnb, ht⟩
  have hscore := coord_score_move hg hr n A B v hd h
  have hsize := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hd] at hsize
  apply hbound.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by omega) (by omega) hp.le (by omega)) (by norm_num)

open scoped Classical in
theorem coord_h3_cap {G : V → V → Prop} (S : Finset V) (n : ℤ) (hn : 0 ≤ n) :
    h3 G S n ≤ 3 * (S.card : ℤ) ^ 3 := by
  have ht : 0 ≤ tri6 (adj G) S := by
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  have hs : squares (adj G) S ≤ (S.card : ℤ) ^ 3 := by
    calc
      _ ≤ ∑ _x ∈ S, (S.card : ℤ) ^ 2 := by
        exact sum_le_sum fun x _ =>
          pow_le_pow_left₀ (deg_nonneg _ _ _) (coord_deg_le (adj G) S x) 2
      _ = _ := by simp; ring
  unfold h3
  linarith only [hs, ht, mul_nonneg hn (arcs_nonneg G S), pow_nonneg hn 3]

end Fdf
