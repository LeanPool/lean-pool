/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # Closed Rows

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.ClosedRows
open Finset
variable {C k F ι J : Type*} [Field C] [Field k] [Field F] [Algebra C k] [Algebra C F]
    [Algebra k F] [Fintype ι] [Fintype J]
local notation "j" => algebraMap k F

/-- The guest logarithmic derivative minus the corresponding host derivative for one row and axis.
-/
@[expose] def row (p : J → Derivation C k k) (x y : ι → k) (i : ι) (m : J) :=
  p m (y i)/y i-p m (x i)

omit [Fintype ι] [Fintype J] in
theorem closed (p : J → Derivation C k k) (x y : ι → k)
    (hc : ∀ m n z, p m (p n z) = p n (p m z)) (i : ι) (m n : J) :
    p m (row p x y i n)=p n (row p x y i m) := by
  unfold row
  rw [map_sub,map_sub,Derivation.leibniz_div,Derivation.leibniz_div,hc m n (y i),hc m n (x i)]
  simp only [smul_eq_mul]
  ring

/-- A relation among the closed logarithmic-minus-exact forms remains a relation
after differentiating its coefficients by the true ambient derivation, despite
F-valued row velocities not lying in the finite generated field k. -/
theorem kernel_derivative
    (d : Derivation C F F) (p : J → Derivation C k k) (v : J → F)
    (expand : ∀ a : k, d (j a)=∑ l,v l*j (p l a))
    (ω : ι → J → k) (hclosed : ∀ i m l,p l (ω i m)=p m (ω i l))
    (hann : ∀ i, ∑ l,v l*j (ω i l)=0)
    (a : ι → k) (hrel : ∀ l,∑ i, a i*ω i l=0) :
    ∀ m,∑ i,d (j (a i))*j (ω i m)=0 := by
  classical
  have diff l m : (∑ i, j (p l (a i))*j (ω i m)) = -(∑ i,j (a i)*j (p l (ω i m))) := by
    have h := congrArg (p l) (hrel m)
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,map_zero,sum_add_distrib] at h
    have h' := congrArg j h
    simp only [map_add,map_sum,map_mul,map_zero] at h'
    rw [eq_neg_iff_add_eq_zero,add_comm]
    convert h' using 1
    apply congrArg (_+·)
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _
  intro m
  calc
    (∑ i,d (j (a i))*j (ω i m)) = ∑ l,v l*(∑ i,j (p l (a i))*j (ω i m)) := by
      simp_rw [expand,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ = ∑ l,v l*(∑ i,j (p m (a i))*j (ω i l)) := by
      apply sum_congr rfl; intro l _
      rw [diff l m,diff m l]
      apply congrArg (v l*·)
      apply congrArg Neg.neg
      apply sum_congr rfl; intro i _
      rw [hclosed i m l]
    _ = ∑ i,j (p m (a i))*(∑ l,v l*j (ω i l)) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro l _
      ring
    _ = 0 := by simp [hann]
end C179Ax.ClosedRows
