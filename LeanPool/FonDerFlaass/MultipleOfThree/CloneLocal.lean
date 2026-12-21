/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CloneScalar

/-! # Clone Local -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- Replace the labels of the two selected subsets by their respective representative vertices.
-/
def clonePatch (f : V → V) (U W : Finset V) (a b : V) (x : V) : V :=
  if x ∈ U then a else if x ∈ W then b else f x

open scoped Classical in
/-- Pull back the relation through a map sending each copy to its label. -/
def cloneLift (G : V → V → Prop) (f : V → V) (x y : V) : Prop := G (f x) (f y)

open scoped Classical in
theorem clone_sum_patch (f : V → V) (S U W : Finset V) (a b : V)
    (hU : U ⊆ S) (hW : W ⊆ S) (hd : Disjoint U W) (p : V → ℤ) :
    (∑ x ∈ S, p (clonePatch f U W a b x)) =
      (∑ x ∈ S \ (U ∪ W), p (f x)) + (U.card : ℤ) * p a + (W.card : ℤ) * p b := by
  have hs : U ∪ W ⊆ S := union_subset hU hW
  rw [← sum_sdiff hs (f := fun x => p (clonePatch f U W a b x)), sum_union hd]
  have h0 : (∑ x ∈ S \ (U ∪ W), p (clonePatch f U W a b x)) =
      ∑ x ∈ S \ (U ∪ W), p (f x) := by
    apply sum_congr rfl
    intro x hx
    have h := (mem_sdiff.mp hx).2
    simp [clonePatch, show x ∉ U from fun e => h (mem_union_left _ e),
      show x ∉ W from fun e => h (mem_union_right _ e)]
  have h1 : (∑ x ∈ U, p (clonePatch f U W a b x)) = (U.card : ℤ) * p a := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_congr rfl
    intro x hx
    simp [clonePatch, hx]
  have h2 : (∑ x ∈ W, p (clonePatch f U W a b x)) = (W.card : ℤ) * p b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_congr rfl
    intro x hx
    simp [clonePatch, hx, show x ∉ U from fun e => (disjoint_left.mp hd) e hx]
  rw [h0, h1, h2]
  ring

open scoped Classical in
/-- The out-degree at `z` with the outside labels and with multiplicities `u` and `v`. -/
def cloneD (G : V → V → Prop) (f : V → V) (O : Finset V)
    (a b : V) (u v : ℤ) (z : V) : ℤ :=
  (∑ y ∈ O, bit (G z (f y))) + u * bit (G z a) + v * bit (G z b)

open scoped Classical in
/-- The total directed penalty computed from the out-degrees after assigning the two
multiplicities. -/
def cloneQ (G : V → V → Prop) (f : V → V) (O : Finset V)
    (r : ℤ) (a b : V) (u v : ℤ) : ℤ :=
  (∑ x ∈ O, cost r (cloneD G f O a b u v (f x))) +
    u * cost r (cloneD G f O a b u v a) + v * cost r (cloneD G f O a b u v b)

open scoped Classical in
theorem clone_qsum_eq (G : V → V → Prop) (f : V → V) (S U W : Finset V)
    (r : ℤ) (a b : V)
    (hU : U ⊆ S) (hW : W ⊆ S) (hd : Disjoint U W) :
    qsum (cloneLift G (clonePatch f U W a b)) S r =
      cloneQ G f (S \ (U ∪ W)) r a b U.card W.card := by
  unfold qsum deg cloneLift
  calc
    _ = ∑ x ∈ S, cost r (cloneD G f (S \ (U ∪ W)) a b U.card W.card (clonePatch f U W a b x)) := by
      apply sum_congr rfl
      intro x _
      congr 1
      exact clone_sum_patch f S U W a b hU hW hd (fun y => bit (G (clonePatch f U W a b x) y))
    _ = _ := clone_sum_patch f S U W a b hU hW hd
      (fun z => cost r (cloneD G f (S \ (U ∪ W)) a b U.card W.card z))

open scoped Classical in
/-- Count outside vertices that send an arc to exactly one of the two representatives. -/
def cloneSplit (G : V → V → Prop) (f : V → V) (O : Finset V) (a b : V) : ℤ :=
  ∑ x ∈ O, bit ((G (f x) a ∧ ¬ G (f x) b) ∨ (G (f x) b ∧ ¬ G (f x) a))

open scoped Classical in
theorem clone_q_mean (G : V → V → Prop) (f : V → V) (O : Finset V)
    (r u v : ℤ) (a b : V) (hr : 2 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ho : oriented G) (hab : G a b) :
    u * cloneQ G f O r a a (u + v) 0 + v * cloneQ G f O r b b 0 (u + v) ≤
      (u + v) * cloneQ G f O r a b u v +
        (u + v) * u * v * (cloneSplit G f O a b + 2 * (r - 1)) := by
  let p : V → ℤ := fun z => ∑ y ∈ O, bit (G z (f y))
  have hl : ∀ x : V,
      u * cost r (p (f x) + (u + v) * bit (G (f x) a)) +
        v * cost r (p (f x) + (u + v) * bit (G (f x) b)) ≤
      (u + v) * cost r (p (f x) + u * bit (G (f x) a) + v * bit (G (f x) b)) +
        (u + v) * u * v * bit ((G (f x) a ∧ ¬ G (f x) b) ∨ (G (f x) b ∧ ¬ G (f x) a)) := by
    intro x
    by_cases ha : G (f x) a <;> by_cases hb : G (f x) b
    · simp [bit, ha, hb, ← add_assoc, ← add_mul]
    · simpa [bit, ha, hb, add_assoc] using clone_cost_jensen r (p (f x)) u v hu hv
    · have hh := clone_cost_jensen r (p (f x)) v u hv hu
      simpa [bit, ha, hb, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
        mul_assoc] using hh
    · simp [bit, ha, hb, ← add_mul]
  have hsum := sum_le_sum (s:=O) (fun x _ => hl x)
  rw [sum_add_distrib, sum_add_distrib, ←mul_sum, ←mul_sum, ←mul_sum, ←mul_sum] at hsum
  have hp : 0 ≤ p a := sum_nonneg fun _ _ => bit_nonneg _
  have hdrop : cost r (p a) - cost r (p a + v) ≤ 2 * (r - 1) * v := by
    obtain ⟨v', rfl⟩ := Int.eq_ofNat_of_zero_le hv
    exact clone_cost_drop r (p a) v' hr hp
  have hd := mul_le_mul_of_nonneg_left hdrop (mul_nonneg (add_nonneg hu hv) hu)
  let Sa : ℤ := ∑ x ∈ O, cost r (p (f x) + (u + v) * bit (G (f x) a))
  let Sb : ℤ := ∑ x ∈ O, cost r (p (f x) + (u + v) * bit (G (f x) b))
  let S0 : ℤ := ∑ x ∈ O, cost r (p (f x) + u * bit (G (f x) a) + v * bit (G (f x) b))
  let C : ℤ := cloneSplit G f O a b
  change u * Sa + v * Sb ≤ (u + v) * S0 + (u + v) * u * v * C at hsum
  unfold cloneQ cloneD
  simp only [bit, ho.1 a, ho.1 b, hab, ho.2 a b hab, ite_false, ite_true,
    mul_one, mul_zero, zero_mul, add_zero]
  change u * (Sa + (u + v) * cost r (p a)) + v * (Sb + (u + v) * cost r (p b)) ≤
    (u + v) * (S0 + u * cost r (p a + v) + v * cost r (p b)) + (u + v) * u * v * (C + 2 * (r - 1))
  have hh : (u + v) * u * cost r (p a) ≤
      (u + v) * u * cost r (p a + v) + (u + v) * u * (2 * (r - 1) * v) := by
    rw [mul_sub, sub_le_iff_le_add] at hd
    simpa only [add_comm] using hd
  calc
    _ = (u * Sa + v * Sb) + (u + v) * u * cost r (p a) + (u + v) * v * cost r (p b) := by ring
    _ ≤ ((u + v) * S0 + (u + v) * u * v * C) +
          ((u + v) * u * cost r (p a + v) + (u + v) * u * (2 * (r - 1) * v)) +
          (u + v) * v * cost r (p b) := add_le_add (add_le_add hsum hh) le_rfl
    _ = _ := by ring

end Fdf
