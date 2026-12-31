/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Pattern
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

/-! Ordered edge degrees, private pairs, and their weights. -/

@[expose] public section

noncomputable section
open Finset

namespace Apex

variable {n : ℕ}

open scoped Classical in
/-- Whether the apex, two centres and private pair constitute an edge of the host. -/
def E (G : Host n) (a x y : Fin n) (p : Pair n) : Prop :=
  insert a ({x, y, p.1, p.2} : Finset (Fin n)) ∈ G

/-- Regroup three of the non-apex vertices into the other centre pairs. -/
theorem E.reorder {G : Host n} {a x y z w : Fin n} (h : E G a x y (z, w)) :
    E G a x z (y, w) ∧ E G a y z (x, w) := by
  constructor
  · change ({a, x, z, y, w} : Finset (Fin n)) ∈ G
    rw [insert_comm z y]
    exact h
  · change ({a, y, z, x, w} : Finset (Fin n)) ∈ G
    rw [insert_comm z x, insert_comm y x]
    exact h

open scoped Classical in
/-- Real-valued indicator of an ordered five-vertex edge. -/
def edge (G : Host n) (a x y z w : Fin n) : ℝ :=
  if E G a x y (z, w) then 1 else 0

open scoped Classical in
/-- Number of common apices over a fixed ordered four-tuple. -/
def L (G : Host n) (x y z w : Fin n) : ℝ := ∑ a, edge G a x y z w

open scoped Classical in
/-- Ordered edge degree at a specified apex and pair of centres. -/
def D (G : Host n) (a x y : Fin n) : ℝ := ∑ z, ∑ w, edge G a x y z w

open scoped Classical in
/-- Total ordered edge degree of a centre pair over all apices. -/
def B (G : Host n) (x y : Fin n) : ℝ := ∑ a, D G a x y

open scoped Classical in
/-- Total number of ordered host edges, counting each ordering separately. -/
def mass (G : Host n) : ℝ := ∑ a, ∑ x, ∑ y, D G a x y

open scoped Classical in
/-- A private pair avoids every vertex already used by a partial embedding. -/
def Fresh (S : Finset (Fin n)) (p : Pair n) : Prop := p.1 ∉ S ∧ p.2 ∉ S

open scoped Classical in
/-- The common-apex count divided by the ordered degree of the centre pair. -/
def wt (G : Host n) (x y : Fin n) (p : Pair n) : ℝ := L G x y p.1 p.2 / B G x y

open scoped Classical in
/-- Cube root of the normalized weight, one factor for each row of a triangle. -/
def rootWt (G : Host n) (x y : Fin n) (p : Pair n) : ℝ := (wt G x y p) ^ (1 / 3 : ℝ)

open scoped Classical in
/-- Allow collisions in moment zero and exclude specified vertices in positive moments. -/
def veto (j : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  if j = 0 then ∅ else S

open scoped Classical in
/-- Contribution of a private pair satisfying the edge and exclusion conditions. -/
def leaf (G : Host n) (a x y : Fin n) (S : Finset (Fin n)) (p : Pair n) : ℝ :=
  if E G a x y p ∧ Fresh S p then rootWt G x y p else 0

open scoped Classical in
/-- The three rows form host edges at a common apex with the selected collision convention. -/
def Fits (G : Host n) (j : ℕ) (a x y z : Fin n) (p q r : Pair n) : Prop :=
  (E G a x y p ∧ Fresh (veto j {z}) p) ∧
  (E G a x z q ∧ Fresh (veto j {y, p.1, p.2}) q) ∧
  (E G a y z r ∧ Fresh (veto j {x, p.1, p.2, q.1, q.2}) r)

open scoped Classical in
/-- Common apices for the three rows of a labelled loose triangle. -/
def apices (G : Host n) (j : ℕ) (f : Fin 9 → Fin n) : Finset (Fin n) :=
  univ.filter fun a => Fits G j a (f 0) (f 1) (f 2) (f 3, f 4) (f 5, f 6) (f 7, f 8)

open scoped Classical in
/-- Sum of the three-halves powers of all common-apex counts. -/
def moment (G : Host n) (j : ℕ) : ℝ :=
  ∑ f : Fin 9 → Fin n, ((apices G j f).card : ℝ) ^ (3 / 2 : ℝ)

open scoped Classical in
/-- Weighted contribution from all choices of private pairs over the fixed centres. -/
def score (G : Host n) (j : ℕ) (a x y z : Fin n) : ℝ :=
  ∑ p, leaf G a x y (veto j {z}) p *
    ∑ q, leaf G a x z (veto j {y, p.1, p.2}) q *
      ∑ r, leaf G a y z (veto j {x, p.1, p.2, q.1, q.2}) r

open scoped Classical in
/-- Sum of the weighted triangle contributions over all apices and centres. -/
def total (G : Host n) (j : ℕ) : ℝ := ∑ a, ∑ x, ∑ y, ∑ z, score G j a x y z

open scoped Classical in
theorem edge_nonneg (G : Host n) (a x y z w : Fin n) : 0 ≤ edge G a x y z w := by
  unfold edge
  split <;> norm_num

open scoped Classical in
theorem L_nonneg (G : Host n) (x y z w : Fin n) : 0 ≤ L G x y z w :=
  sum_nonneg fun _ _ => edge_nonneg ..

open scoped Classical in
theorem D_nonneg (G : Host n) (a x y : Fin n) : 0 ≤ D G a x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg ..

open scoped Classical in
theorem B_nonneg (G : Host n) (x y : Fin n) : 0 ≤ B G x y :=
  sum_nonneg fun _ _ => D_nonneg ..

open scoped Classical in
theorem mass_nonneg (G : Host n) : 0 ≤ mass G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => D_nonneg ..

open scoped Classical in
theorem wt_nonneg (G : Host n) (x y : Fin n) (p : Pair n) : 0 ≤ wt G x y p :=
  div_nonneg (L_nonneg ..) (B_nonneg ..)

open scoped Classical in
theorem rootWt_nonneg (G : Host n) (x y : Fin n) (p : Pair n) : 0 ≤ rootWt G x y p :=
  Real.rpow_nonneg (wt_nonneg ..) _

open scoped Classical in
theorem rootWt_cube (G : Host n) (x y : Fin n) (p : Pair n) : rootWt G x y p ^ 3 = wt G x y p := by
  simpa only [rootWt, Nat.cast_ofNat, one_div] using
    Real.rpow_inv_natCast_pow (wt_nonneg G x y p) (by decide : (3 : ℕ) ≠ 0)

open scoped Classical in
theorem leaf_nonneg (G : Host n) (a x y : Fin n) (S : Finset (Fin n)) (p : Pair n) :
    0 ≤ leaf G a x y S p := by
  unfold leaf
  split
  · exact rootWt_nonneg ..
  · exact le_rfl

open scoped Classical in
theorem edge_eq (G : Host n) {a x y z w b u v i j : Fin n}
    (he : ({a, x, y, z, w} : Finset (Fin n)) = {b, u, v, i, j}) :
    edge G a x y z w = edge G b u v i j := by
  have he' : E G a x y (z, w) = E G b u v (i, j) := congrArg (· ∈ G) he
  unfold edge
  simp only [he']

open scoped Classical in
theorem edge_swap (G : Host n) (a x y z w : Fin n) :
    edge G a x y z w = edge G w x y z a := by
  apply edge_eq
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

open scoped Classical in
theorem L_sum (G : Host n) (a x y z : Fin n) :
    L G a x y z = ∑ w, edge G a x y z w := by
  apply sum_congr rfl
  intro w _
  apply edge_eq
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

open scoped Classical in
theorem sum_L (G : Host n) (a x y : Fin n) :
    ∑ z, L G a x y z = D G a x y := by
  simp_rw [L_sum]
  rfl

open scoped Classical in
theorem B_sum (G : Host n) (x y : Fin n) :
    B G x y = ∑ p : Pair n, L G x y p.1 p.2 := by
  unfold B D L
  rw [Fintype.sum_prod_type]
  simp only
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_comm

open scoped Classical in
theorem D_card (G : Host n) (a x y : Fin n) :
    D G a x y = ((univ.filter fun p => E G a x y p).card : ℝ) := by
  rw [← sum_boole, Fintype.sum_prod_type]
  rfl

open scoped Classical in
theorem weight_upper (G : Host n) (x y : Fin n) : (∑ p, wt G x y p) ≤ 1 := by
  unfold wt
  rw [← sum_div, ← B_sum]
  exact div_self_le_one _

end Apex
