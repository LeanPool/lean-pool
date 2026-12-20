/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.ClonePhi

/-! # Clone Edges -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
theorem clone_arcs_eq (R : V → V → Prop) (f : V → V) (S U W : Finset V)
    (a b : V) (hU : U ⊆ S) (hW : W ⊆ S) (hd : Disjoint U W) :
    arcs (cloneLift R (clonePatch f U W a b)) S =
      cloneLin (S \ (U ∪ W)) f a b U.card W.card (fun x =>
        cloneLin (S \ (U ∪ W)) f a b U.card W.card (fun y => bit (R x y))) := by
  let L := cloneLin (S \ (U ∪ W)) f a b U.card W.card
  change (∑ x ∈ S, ∑ y ∈ S, bit (R (clonePatch f U W a b x) (clonePatch f U W a b y))) = _
  have hh (x : V) : (∑ y ∈ S, bit (R x (clonePatch f U W a b y))) =
      L (fun y => bit (R x y)) :=
    clone_sum_patch f S U W a b hU hW hd (fun y => bit (R x y))
  simp_rw [hh]
  exact clone_sum_patch f S U W a b hU hW hd (fun x => L (fun y => bit (R x y)))

open scoped Classical in
theorem clone_arc_mean (G : V → V → Prop) (f : V → V) (S U W : Finset V)
    (a b : V) (hU : U ⊆ S) (hW : W ⊆ S) (hd : Disjoint U W)
    (ho : oriented G) (hab : G a b) :
    let u : ℤ := U.card
    let v : ℤ := W.card
    u * arcs (cloneLift G (clonePatch f U W a a)) S +
      v * arcs (cloneLift G (clonePatch f U W b b)) S =
        (u + v) * arcs (cloneLift G (clonePatch f U W a b)) S - (u + v) * u * v := by
  dsimp only
  rw [clone_arcs_eq G f S U W a a hU hW hd, clone_arcs_eq G f S U W b b hU hW hd,
    clone_arcs_eq G f S U W a b hU hW hd]
  simp only [cloneLin, sum_add_distrib, ←mul_sum,
    show bit (G a a) = 0 by simp [bit, ho.1 a],
    show bit (G b b) = 0 by simp [bit, ho.1 b],
    show bit (G a b) = 1 by simp [bit, hab],
    show bit (G b a) = 0 by simp [bit, ho.2 a b hab], mul_zero, mul_one, add_zero]
  ring

open scoped Classical in
theorem clone_miss_eq (G : V → V → Prop) (f : V → V) (A B U W : Finset V)
    (a b : V) (hU : U ⊆ B) (hW : W ⊆ B) (hd : Disjoint U W)
    (hAB : Disjoint A B) :
    miss (cloneLift G (clonePatch f U W a b)) A B =
      (∑ x ∈ A, ∑ y ∈ B \ (U ∪ W), bit (¬ adj G (f x) (f y))) +
      (U.card : ℤ) * (∑ x ∈ A, bit (¬ adj G (f x) a)) +
      (W.card : ℤ) * (∑ x ∈ A, bit (¬ adj G (f x) b)) := by
  unfold miss
  have hA (x : V) (hx : x ∈ A) : clonePatch f U W a b x = f x :=
    by simp [clonePatch, show x ∉ U from fun h => (disjoint_left.mp hAB) hx (hU h),
      show x ∉ W from fun h => (disjoint_left.mp hAB) hx (hW h)]
  calc
    _ = ∑ x ∈ A, ((∑ y ∈ B \ (U ∪ W), bit (¬ adj G (f x) (f y))) +
          (U.card : ℤ) * bit (¬ adj G (f x) a) + (W.card : ℤ) * bit (¬ adj G (f x) b)) := by
      apply sum_congr rfl
      intro x hx
      change (∑ y ∈ B, bit (¬ adj G (clonePatch f U W a b x) (clonePatch f U W a b y))) = _
      rw [hA x hx]
      exact clone_sum_patch f B U W a b hU hW hd (fun y => bit (¬adj G (f x) y))
    _ = _ := by simp [sum_add_distrib, ←mul_sum]

open scoped Classical in
theorem clone_miss_mean (G : V → V → Prop) (f : V → V) (A B U W : Finset V)
    (a b : V) (hU : U ⊆ B) (hW : W ⊆ B) (hd : Disjoint U W)
    (hAB : Disjoint A B) :
    let u : ℤ := U.card
    let v : ℤ := W.card
    u * miss (cloneLift G (clonePatch f U W a a)) A B +
      v * miss (cloneLift G (clonePatch f U W b b)) A B =
        (u + v) * miss (cloneLift G (clonePatch f U W a b)) A B := by
  dsimp only
  rw [clone_miss_eq G f A B U W a a hU hW hd hAB,
    clone_miss_eq G f A B U W b b hU hW hd hAB,
    clone_miss_eq G f A B U W a b hU hW hd hAB]
  ring

open scoped Classical in
theorem clone_arc_A (G : V → V → Prop) (f : V → V) (A B U W : Finset V)
    (a b : V) (hU : U ⊆ B) (hW : W ⊆ B) (hAB : Disjoint A B) :
    arcs (cloneLift G (clonePatch f U W a b)) A = arcs (cloneLift G f) A := by
  unfold arcs deg
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  have hA (z : V) (hz : z ∈ A) : clonePatch f U W a b z = f z :=
    by simp [clonePatch, show z ∉ U from fun h => (disjoint_left.mp hAB) hz (hU h),
      show z ∉ W from fun h => (disjoint_left.mp hAB) hz (hW h)]
  simp [cloneLift, hA x hx, hA y hy]

open scoped Classical in
theorem clone_err_mean (G : V → V → Prop) (f : V → V) (A B U W : Finset V)
    (a b : V) (hU : U ⊆ B) (hW : W ⊆ B) (hd : Disjoint U W)
    (hAB : Disjoint A B) (ho : oriented G) (hab : G a b) :
    let u : ℤ := U.card
    let v : ℤ := W.card
    u * err (cloneLift G (clonePatch f U W a a)) A B +
      v * err (cloneLift G (clonePatch f U W b b)) A B =
        (u + v) * err (cloneLift G (clonePatch f U W a b)) A B - (u + v) * u * v := by
  dsimp only
  unfold err
  rw [clone_arc_A G f A B U W a a hU hW hAB, clone_arc_A G f A B U W b b hU hW hAB,
    clone_arc_A G f A B U W a b hU hW hAB]
  have h1 := clone_arc_mean G f B U W a b hU hW hd ho hab
  have h2 := clone_miss_mean G f A B U W a b hU hW hd hAB
  dsimp only at h1 h2
  ring_nf at h1 h2 ⊢
  linarith only [h1, h2]

end Fdf
