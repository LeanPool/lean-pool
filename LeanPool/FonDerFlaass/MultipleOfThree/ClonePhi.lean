/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CloneLocal

/-! # Clone Phi -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- Evaluate an integer vertex function on the outside labels with two additional weighted
labels. -/
def cloneLin (O : Finset V) (f : V → V)
    (a b : V) (u v : ℤ) (p : V → ℤ) : ℤ :=
  (∑ x ∈ O, p (f x)) + u * p a + v * p b

open scoped Classical in
/-- Sum a three-vertex kernel against the outside labels and two weighted labels in each
coordinate. -/
def cloneTri (O : Finset V) (f : V → V) (a b : V) (u v : ℤ)
    (K : V → V → V → ℤ) : ℤ :=
  cloneLin O f a b u v fun x =>
    cloneLin O f a b u v fun y =>
      cloneLin O f a b u v (K x y)

open scoped Classical in
theorem clone_tri_eq (S U W : Finset V) (f : V → V) (a b : V)
    (hU : U ⊆ S) (hW : W ⊆ S) (hd : Disjoint U W) (K : V → V → V → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
      K (clonePatch f U W a b x) (clonePatch f U W a b y) (clonePatch f U W a b z)) =
    cloneTri (S \ (U ∪ W)) f a b U.card W.card K := by
  let L := cloneLin (S \ (U ∪ W)) f a b U.card W.card
  have h3 (x y : V) : (∑ z ∈ S, K x y (clonePatch f U W a b z)) =
      L (K x y) := clone_sum_patch f S U W a b hU hW hd (K x y)
  have h2 (x : V) :
      (∑ y ∈ S, ∑ z ∈ S, K x (clonePatch f U W a b y) (clonePatch f U W a b z)) =
      L (fun y => L (K x y)) := by
    simp_rw [h3]
    exact clone_sum_patch f S U W a b hU hW hd (fun y => L (K x y))
  change _ = L (fun x => L (fun y => L (K x y)))
  simp_rw [h2]
  exact clone_sum_patch f S U W a b hU hW hd (fun x => L (fun y => L (K x y)))

open scoped Classical in
theorem clone_tri_diff (O : Finset V) (f : V → V) (a b : V) (u v : ℤ)
    (K : V → V → V → ℤ) (haa : K a a a = 0) (hbb : K b b b = 0) :
    u * cloneTri O f a a (u + v) 0 K + v * cloneTri O f b b 0 (u + v) K -
      (u + v) * cloneTri O f a b u v K =
    (u + v) * u * v * (
      (∑ x ∈ O, (
        K a a (f x) + K a (f x) a + K (f x) a a +
        K b b (f x) + K b (f x) b + K (f x) b b -
        K a b (f x) - K a (f x) b - K (f x) a b -
        K b a (f x) - K b (f x) a - K (f x) b a))
      - u * (K a a b + K a b a + K b a a)
      - v * (K a b b + K b a b + K b b a)) := by
  simp only [cloneTri, cloneLin, haa, hbb, zero_mul, add_zero]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

open scoped Classical in
/-- The degree-square and triangle kernel for the shadow contribution under cloning. -/
def cloneK (R : V → V → Prop) (x y z : V) : ℤ :=
  2 * (bit (R x y) * bit (R x z) + bit (R y x) * bit (R y z) + bit (R z x) * bit (R z y)) -
    3 * (bit (R x y) * bit (R x z) * bit (R y z))

open scoped Classical in
theorem clone_k_sum (R : V → V → Prop) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, cloneK R x y z) = 3 * phi2 R S := by
  have h₁ : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, bit (R x y) * bit (R x z)) =
      squares R S := by
    unfold squares deg
    simp only [← mul_sum, ← sum_mul, pow_two]
  have h₂ : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, bit (R y x) * bit (R y z)) =
      squares R S := by
    rw [sum_comm]
    exact h₁
  have h₃ : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, bit (R z x) * bit (R z y)) =
      squares R S := by
    have hh : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, bit (R z x) * bit (R z y)) =
        ∑ x ∈ S, ∑ z ∈ S, ∑ y ∈ S, bit (R z x) * bit (R z y) := by
      apply sum_congr rfl
      intro x _
      exact sum_comm
    rw [hh, sum_comm]
    exact h₁
  simp only [←mul_sum] at h₁ h₂ h₃
  simp only [cloneK, phi2, sum_add_distrib, sum_sub_distrib, ←mul_sum,
    h₁, h₂, h₃, tri6]
  ring

open scoped Classical in
theorem clone_phi_mean (R : V → V → Prop) (f : V → V)
    (S U W : Finset V) (a b : V)
    (hU : U ⊆ S) (hW : W ⊆ S) (hd : Disjoint U W)
    (hR : symm0 R) (hab : R a b) :
    let u : ℤ := U.card
    let v : ℤ := W.card
    u * phi2 (cloneLift R (clonePatch f U W a a)) S +
      v * phi2 (cloneLift R (clonePatch f U W b b)) S -
        (u + v) * phi2 (cloneLift R (clonePatch f U W a b)) S =
      -2 * (u + v) * u * v * ((∑ x ∈ S \ (U ∪ W), bit (R a (f x) ∨ R b (f x))) + u + v) := by
  let u : ℤ := U.card
  let v : ℤ := W.card
  let O := S \ (U ∪ W)
  let K := cloneK R
  have hab' := hR.2 a b hab
  have hdiag : ∀ x : V, K x x x = 0 := by
    intro x
    simp [K, cloneK, bit, hR.1 x]
  have hpts : K a a b = 2 ∧ K a b a = 2 ∧ K b a a = 2 ∧
      K a b b = 2 ∧ K b a b = 2 ∧ K b b a = 2 := by
    norm_num [K, cloneK, bit, hR.1 a, hR.1 b, hab, hab']
  obtain ⟨haab, haba, hbaa, habb, hbab, hbba⟩ := hpts
  have hext (z : V) :
      K a a z + K a z a + K z a a + K b b z + K b z b + K z b b -
        K a b z - K a z b - K z a b - K b a z - K b z a - K z b a =
      -6 * bit (R a z ∨ R b z) := by
    have hza : R z a ↔ R a z := ⟨hR.2 z a, hR.2 a z⟩
    have hzb : R z b ↔ R b z := ⟨hR.2 z b, hR.2 b z⟩
    by_cases ha : R a z <;> by_cases hb : R b z <;>
      norm_num [K, cloneK, bit, hR.1 a, hR.1 b, hab, hab', hza, hzb, ha, hb]
  have hdiff := clone_tri_diff O f a b u v K (hdiag a) (hdiag b)
  simp_rw [hext] at hdiff
  simp only [haab, haba, hbaa, habb, hbab, hbba, ←mul_sum] at hdiff
  have hh (c d : V) :
      cloneTri O f c d u v K = 3 * phi2 (cloneLift R (clonePatch f U W c d)) S := by
    rw [← clone_tri_eq S U W f c d hU hW hd]
    exact clone_k_sum _ _
  have heqa : cloneTri O f a a (u + v) 0 K = cloneTri O f a a u v K := by
    have h (p : V → ℤ) : cloneLin O f a a (u + v) 0 p = cloneLin O f a a u v p := by
      simp [cloneLin, add_mul, add_assoc]
    unfold cloneTri
    simp_rw [h]
  have heqb : cloneTri O f b b 0 (u + v) K = cloneTri O f b b u v K := by
    have h (p : V → ℤ) : cloneLin O f b b 0 (u + v) p = cloneLin O f b b u v p := by
      simp [cloneLin, add_mul, add_assoc]
    unfold cloneTri
    simp_rw [h]
  rw [heqa, heqb, hh a a, hh b b, hh a b] at hdiff
  change u * _ + v * _ - (u + v) * _ = _
  linarith only [hdiff]

end Fdf
