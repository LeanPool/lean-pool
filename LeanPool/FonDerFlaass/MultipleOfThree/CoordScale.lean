/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPairs
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordMax
public import Mathlib.Data.Finset.Prod

/-! # Coord Scale -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}

variable {W : Type}

open scoped Classical in
/-- Lift a graph to a product of its vertices with copy indices by using only the base vertices.
-/
def coordLift (G : V → V → Prop) (x y : V × W) : Prop := G x.1 y.1

open scoped Classical in
theorem lift_oriented {G : V → V → Prop} (ho : oriented G) :
    oriented (coordLift G (W:=W)) :=
  ⟨fun x => ho.1 x.1, fun x y => ho.2 x.1 y.1⟩

open scoped Classical in
theorem lift_adj (G : V → V → Prop) : adj (coordLift G (W:=W)) = coordLift (adj G) := rfl

open scoped Classical in
theorem lift_sum (S : Finset V) (T : Finset W) (f : V → ℤ) :
    (∑ x ∈ S ×ˢ T, f x.1) = (T.card : ℤ) * ∑ a ∈ S, f a := by
  rw [sum_product]
  simp [mul_sum]

open scoped Classical in
theorem lift_deg (G : V → V → Prop) (S : Finset V) (T : Finset W) (x : V × W) :
    deg (coordLift G) (S ×ˢ T) x = (T.card : ℤ) * deg G S x.1 :=
  lift_sum S T (fun a => bit (G x.1 a))

open scoped Classical in
theorem lift_arcs (G : V → V → Prop) (S : Finset V) (T : Finset W) :
    arcs (coordLift G) (S ×ˢ T) = (T.card : ℤ) ^ 2 * arcs G S := by
  unfold arcs
  simp_rw [lift_deg]
  rw [← mul_sum, lift_sum S T (deg G S)]
  ring

open scoped Classical in
theorem lift_links (G : V → V → Prop) (A B : Finset V) (T : Finset W) :
    links (coordLift G) (A ×ˢ T) (B ×ˢ T) = (T.card : ℤ) ^ 2 * links G A B := by
  unfold links
  simp_rw [lift_adj, lift_deg]
  rw [← mul_sum, lift_sum A T (deg (adj G) B)]
  ring

open scoped Classical in
theorem lift_score (G : V → V → Prop) (A B : Finset V) (T : Finset W) (n : ℤ) :
    score (coordLift G) (A ×ˢ T) (B ×ˢ T) (n * T.card) = (T.card : ℤ) ^ 2 * score G A B n := by
  rw [score_linear, score_linear, card_product, card_product, lift_links, lift_arcs, lift_arcs]
  push_cast
  ring

open scoped Classical in
theorem lift_squares (G : V → V → Prop) (S : Finset V) (T : Finset W) :
    squares (coordLift G) (S ×ˢ T) = (T.card : ℤ) ^ 3 * squares G S := by
  unfold squares
  simp_rw [lift_deg, mul_pow]
  rw [← mul_sum, lift_sum S T (fun a => (deg G S a) ^ 2)]
  ring

open scoped Classical in
theorem lift_tri6 (G : V → V → Prop) (S : Finset V) (T : Finset W) :
    tri6 (coordLift G) (S ×ˢ T) = (T.card : ℤ) ^ 3 * tri6 G S := by
  let f := fun a b c => bit (G a b) * bit (G a c) * bit (G b c)
  have step1 (a b : V) :
      (∑ z ∈ S ×ˢ T, f a b z.1) = (T.card : ℤ)*∑ c ∈ S, f a b c :=
    lift_sum S T (f a b)
  have step2 (a : V) :
      (∑ y ∈ S ×ˢ T, ∑ z ∈ S ×ˢ T, f a y.1 z.1) =
        (T.card : ℤ) ^ 2*∑ b ∈ S, ∑ c ∈ S, f a b c := by
    simp_rw [step1]
    rw [← mul_sum, lift_sum S T (fun b => ∑ c ∈ S, f a b c)]
    ring
  change (∑ x ∈ S ×ˢ T, ∑ y ∈ S ×ˢ T, ∑ z ∈ S ×ˢ T, f x.1 y.1 z.1) =
    (T.card : ℤ) ^ 3*∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f a b c
  simp_rw [step2]
  rw [← mul_sum, lift_sum S T (fun a => ∑ b ∈ S, ∑ c ∈ S, f a b c)]
  ring

open scoped Classical in
theorem lift_h3 (G : V → V → Prop) (S : Finset V) (T : Finset W) (n : ℤ) :
    h3 (coordLift G) (S ×ˢ T) (n * T.card) = (T.card : ℤ) ^ 3 * h3 G S n := by
  unfold h3
  rw [lift_adj, lift_squares, lift_arcs, lift_tri6]
  ring

end Fdf
