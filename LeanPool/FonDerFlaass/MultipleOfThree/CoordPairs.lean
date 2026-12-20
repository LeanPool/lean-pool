/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Coord Pairs -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
/-- Count the undirected adjacencies from vertices of `A` to vertices of `B`. -/
def links (G : V → V → Prop) (A B : Finset V) : ℤ :=
  ∑ u ∈ A, deg (adj G) B u

open scoped Classical in
theorem links_reverse (G : V → V → Prop) (A B : Finset V) :
    links G A B = links G B A := by
  unfold links deg
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [show adj G u v = adj G v u from propext or_comm]

open scoped Classical in
theorem links_union_left (G : V → V → Prop) (A B C : Finset V) (h : Disjoint A B) :
    links G (A ∪ B) C = links G A C + links G B C := by
  exact sum_union h

open scoped Classical in
theorem links_union_right (G : V → V → Prop) (A B C : Finset V) (h : Disjoint A B) :
    links G C (A ∪ B) = links G C A + links G C B := by
  rw [links_reverse, links_union_left _ _ _ _ h, links_reverse G A C, links_reverse G B C]

open scoped Classical in
theorem links_diag {G : V → V → Prop} (ho : oriented G) (A : Finset V) :
    links G A A = 2 * arcs G A := by
  unfold links arcs deg
  simp_rw [bit_adj ho, sum_add_distrib]
  rw [sum_comm (s := A) (t := A) (f := fun u v => bit (G v u))]
  ring

open scoped Classical in
theorem links_missing (G : V → V → Prop) (A B : Finset V) :
    links G A B + miss G A B = (A.card : ℤ) * B.card := by
  unfold links deg miss
  rw [← sum_add_distrib]
  calc
    _ = ∑ _u ∈ A, ∑ _v ∈ B, (1 : ℤ) := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : adj G u v <;> simp [bit, h]
    _ = _ := by simp

open scoped Classical in
theorem arcs_union {G : V → V → Prop} (ho : oriented G)
    (A B : Finset V) (h : Disjoint A B) :
    arcs G (A ∪ B) = arcs G A + arcs G B + links G A B := by
  have hh := links_diag ho (A ∪ B)
  rw [links_union_left _ _ _ _ h, links_union_right _ _ _ _ h, links_union_right _ _ _ _ h,
    links_diag ho, links_diag ho, links_reverse G B A] at hh
  omega

open scoped Classical in
theorem score_linear (G : V → V → Prop) (A B : Finset V) (n : ℤ) :
    score G A B n = n ^ 2 - n * ((A.card : ℤ) + B.card) + links G A B - arcs G A - arcs G B := by
  unfold score err
  linarith only [links_missing G A B]

open scoped Classical in
theorem links_one (G : V → V → Prop) (v : V) (A : Finset V) :
    links G {v} A = deg (adj G) A v := by simp [links]

open scoped Classical in
theorem arcs_one {G : V → V → Prop} (ho : oriented G) (v : V) :
    arcs G {v} = 0 := by simp [arcs, deg, bit, ho.1 v]

open scoped Classical in
theorem score_add {G : V → V → Prop} (ho : oriented G) (A B X Y : Finset V)
    (n : ℤ) (ha : Disjoint A X) (hb : Disjoint B Y) :
    score G (A ∪ X) (B ∪ Y) n =
      score G A B n - (n * (X.card : ℤ) + links G X A - links G X B)
        - (n * (Y.card : ℤ) + links G Y B - links G Y A)
        - arcs G X - arcs G Y + links G X Y := by
  rw [score_linear, score_linear, card_union_of_disjoint ha, card_union_of_disjoint hb,
    links_union_left _ _ _ _ ha, links_union_right _ _ _ _ hb, links_union_right _ _ _ _ hb,
    arcs_union ho _ _ ha, arcs_union ho _ _ hb, links_reverse G A X, links_reverse G B Y,
    links_reverse G A Y]
  push_cast
  ring

open scoped Classical in
theorem score_swap (G : V → V → Prop) (A B : Finset V) (n : ℤ) :
    score G A B n = score G B A n := by
  rw [score_linear, score_linear, links_reverse]
  ring

open scoped Classical in
theorem pot_swap (G : V → V → Prop) (A B : Finset V) (n : ℤ) :
    pot G A B n = pot G B A n := by
  unfold pot
  rw [score_swap, add_comm (A.card : ℤ)]

end Fdf
