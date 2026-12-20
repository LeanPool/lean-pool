/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPairs
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreSums

/-! # Coord Move -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
/-- Pull back an orientation along a vertex map used in a coordinate change. -/
def coordRemap (G : V → V → Prop) (f : V → V) (x y : V) : Prop := G (f x) (f y)

open scoped Classical in
theorem coord_remap_oriented {G : V → V → Prop} (ho : oriented G) (f : V → V) :
    oriented (coordRemap G f) := ⟨fun x => ho.1 (f x), fun x y => ho.2 (f x) (f y)⟩

open scoped Classical in
/-- The product of the three edge indicators for one ordered triple. -/
def coordTri (R : V → V → Prop) (x y z : V) : ℤ :=
  bit (R x y) * bit (R x z) * bit (R y z)

open scoped Classical in
/-- The ordered triangle sum through vertex `z` with the other two vertices in `O`. -/
def coordTriAt (R : V → V → Prop) (O : Finset V) (z : V) : ℤ :=
  ∑ x ∈ O, ∑ y ∈ O, coordTri R x y z

open scoped Classical in
/-- Contribution of one additional vertex to the shadow estimate over `O`. -/
def coordContribution (G : V → V → Prop) (O : Finset V) (n : ℤ) (z : V) : ℤ :=
  3 * (deg (adj G) O z) ^ 2 - 6 * n * deg (adj G) O z - 6 * coordTriAt (adj G) O z

open scoped Classical in
theorem coord_move_tri {R : V → V → Prop} (hr : symm0 R) (f : V → V)
    (D O : Finset V) (hd : Disjoint D O) (hf : ∀ x ∈ O, f x = x)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ¬R (f x) (f y)) :
    tri6 (coordRemap R f) (D ∪ O) = tri6 R O + 3*∑ z ∈ D, coordTriAt R O (f z) := by
  let t := coordTri (coordRemap R f)
  have hsymm (x y : V) : coordRemap R f x y = coordRemap R f y x :=
    propext ⟨hr.2 _ _, hr.2 _ _⟩
  have h12 (x y z : V) : t x y z = t y x z := by
    unfold t coordTri
    rw [hsymm x y]
    ring
  have h23 (x y z : V) : t x y z = t x z y := by
    unfold t coordTri
    rw [hsymm y z]
    ring
  have h0 (U : Finset V) : coreTripleSum t D D U = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z _ => ?_
    simp [t, coordTri, coordRemap, bit, hD x hx y hy]
  have ht : coreTripleSum t O O O = tri6 R O := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      sum_congr rfl fun z hz => ?_
    simp only [t, coordTri, coordRemap, hf x hx, hf y hy, hf z hz]
  have h1 : coreTripleSum t O O D = ∑ z ∈ D, coordTriAt R O (f z) := by
    rw [coreTripleSum_swap23 t h23 O O D, coreTripleSum_swap12 t h12 O D O]
    refine sum_congr rfl fun z _ => sum_congr rfl fun x hx =>
      sum_congr rfl fun y hy => ?_
    rw [h12 z x y, h23 x z y]
    simp only [t, coordTri, coordRemap, hf x hx, hf y hy]
  change coreTripleSum t _ _ _ = _
  rw [coreTripleSum_union t h12 h23 D O hd, h0 D, h0 O, h1, ht]
  ring

open scoped Classical in
theorem coord_move_degree (R : V → V → Prop) (f : V → V)
    (O : Finset V) (hf : ∀ x ∈ O, f x = x) (x : V) :
    deg (coordRemap R f) O x = deg R O (f x) := by
  refine sum_congr rfl fun y hy => ?_
  rw [coordRemap, hf y hy]

open scoped Classical in
theorem coord_move_h3 {G : V → V → Prop} (ho : oriented G) (f : V → V)
    (n : ℤ) (D O : Finset V) (hd : Disjoint D O) (hf : ∀ x ∈ O, f x = x)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ¬adj G (f x) (f y)) :
    h3 (coordRemap G f) (D ∪ O) n =
      3 * (∑ x ∈ O, (deg (adj G) O x + ∑ z ∈ D, bit (adj G x (f z))) ^ 2)
      - 6 * n * arcs G O - 2 * tri6 (adj G) O - 6 * n ^ 3 +
      ∑ z ∈ D, coordContribution G O n (f z) := by
  have hf0 := coord_remap_oriented ho f
  have hF : adj (coordRemap G f) = coordRemap (adj G) f := rfl
  have hre (z : V) : deg (adj (coordRemap G f)) O z = deg (adj G) O (f z) :=
    coord_move_degree (adj G) f O hf z
  have hDD (z : V) (hz : z ∈ D) : deg (adj (coordRemap G f)) D z = 0 := by
    exact sum_eq_zero fun y hy => by simp [hF, coordRemap, bit, hD z hz y hy]
  have h0 : arcs (coordRemap G f) D = 0 := by
    refine sum_eq_zero fun z hz => sum_eq_zero fun y hy => ?_
    have hn : ¬G (f z) (f y) := fun h => hD z hz y hy (Or.inl h)
    simp [coordRemap, bit, hn]
  have hO : arcs (coordRemap G f) O = arcs G O := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [coordRemap, hf x hx, hf y hy]
  have hL : links (coordRemap G f) D O = ∑ z ∈ D, deg (adj G) O (f z) :=
    sum_congr rfl fun z _ => hre z
  have hSq : squares (adj (coordRemap G f)) (D ∪ O) =
      (∑ z ∈ D, (deg (adj G) O (f z)) ^ 2) +
      ∑ x ∈ O, (deg (adj G) O x + ∑ z ∈ D, bit (adj G x (f z))) ^ 2 := by
    unfold squares
    rw [sum_union hd]
    congr 1
    · refine sum_congr rfl fun z hz => ?_
      have he : deg (adj (coordRemap G f)) (D ∪ O) z =
          deg (adj (coordRemap G f)) D z + deg (adj (coordRemap G f)) O z := sum_union hd
      rw [he, hDD z hz, zero_add, hre]
    · refine sum_congr rfl fun x hx => ?_
      have he : deg (adj (coordRemap G f)) (D ∪ O) x =
          deg (adj (coordRemap G f)) D x + deg (adj (coordRemap G f)) O x := sum_union hd
      rw [he, hre, hf x hx, add_comm]
      have hw : deg (adj (coordRemap G f)) D x = ∑ z ∈ D, bit (adj G x (f z)) := by
        refine sum_congr rfl fun z _ => ?_
        rw [hF, coordRemap, hf x hx]
      rw [hw]
  unfold h3
  rw [hSq, arcs_union hf0 D O hd, h0, hO, hL, hF, coord_move_tri (adj_symm0 ho) f D O hd hf hD]
  simp only [coordContribution, sum_sub_distrib, ← mul_sum]
  ring

end Fdf
