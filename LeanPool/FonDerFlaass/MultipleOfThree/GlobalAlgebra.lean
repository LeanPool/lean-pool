/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalLocal

/-! # Global Algebra -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- Sum a function over all ordered triples from `S`. -/
def globalSum3 (S : Finset V) (f : V → V → V → ℤ) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w

open scoped Classical in
private theorem globalSwap12 (S : Finset V) (f : V → V → V → ℤ) :
    globalSum3 S (fun u v w => f v u w) = globalSum3 S f := by
  unfold globalSum3
  exact sum_comm

open scoped Classical in
private theorem globalSwap23 (S : Finset V) (f : V → V → V → ℤ) :
    globalSum3 S (fun u v w => f u w v) = globalSum3 S f := by
  unfold globalSum3
  exact sum_congr rfl fun _ _ => sum_comm

open scoped Classical in
private theorem globalRotate (S : Finset V) (f : V → V → V → ℤ) :
    globalSum3 S (fun u v w => f v w u) = globalSum3 S f := by
  calc
    _ = globalSum3 S (fun u v w => f u w v) :=
      globalSwap12 S (fun u v w => f u w v)
    _ = _ := globalSwap23 S f

open scoped Classical in
private theorem globalRotate' (S : Finset V) (f : V → V → V → ℤ) :
    globalSum3 S (fun u v w => f w u v) = globalSum3 S f := by
  calc
    _ = globalSum3 S (fun u v w => f v w u) :=
      globalRotate S (fun u v w => f v w u)
    _ = _ := globalRotate S f

open scoped Classical in
private theorem globalWedge (S : Finset V) (G : V → V → Prop) :
    globalSum3 S (fun u v w => bit (G u v) * bit (G u w)) = squares G S := by
  unfold globalSum3 squares deg
  simp only [← mul_sum, ← sum_mul]
  exact sum_congr rfl fun u _ => by ring

open scoped Classical in
private theorem globalDiagonal (S : Finset V) (G : V → V → Prop) :
    globalSum3 S (fun u v w => bit (u = v) * bit (G u w)) = arcs G S := by
  unfold globalSum3 arcs deg
  apply sum_congr rfl
  intro u hu
  simp only [bit, ite_mul, one_mul, zero_mul, eq_comm (a := u)]
  simp [hu]

open scoped Classical in
theorem globalSum3_eq (S : Finset V) (G : V → V → Prop) (ho : oriented G) :
    globalSum3 S (fun u v w => bit (globalGoodOrd G u v w)) =
      3 * squares (adj G) S - 2 * tri6 (adj G) S - 3 * squares G S - 3 * arcs G S := by
  let w (R : V → V → Prop) (u v w : V) : ℤ := bit (R u v) * bit (R u w)
  let d (u v w : V) : ℤ := bit (u = v) * bit (G u w)
  let t (u v w : V) : ℤ := bit (adj G u v) * bit (adj G u w) * bit (adj G v w)
  have hw1 (R : V → V → Prop) := globalWedge S R
  have hw2 (R : V → V → Prop) :
      globalSum3 S (fun u v w' => w R v u w') = squares R S := by
    rw [globalSwap12 S (w R)]
    exact hw1 R
  have hw3 (R : V → V → Prop) :
      globalSum3 S (fun u v w' => w R w' u v) = squares R S := by
    rw [globalRotate' S (w R)]
    exact hw1 R
  have hd1 := globalDiagonal S G
  have hd2 : globalSum3 S (fun u v w => d u w v) = arcs G S := by
    rw [globalSwap23 S d]
    exact hd1
  have hd3 : globalSum3 S (fun u v w => d v w u) = arcs G S := by
    rw [globalRotate S d]
    exact hd1
  have hp :
      globalSum3 S (fun u v w' => bit (globalGoodOrd G u v w')) =
        globalSum3 S (fun u v w' =>
          w (adj G) u v w' + w (adj G) v u w' + w (adj G) w' u v -
          2 * t u v w' - (w G u v w' + w G v u w' + w G w' u v) -
          (d u v w' + d u w' v + d v w' u)) := by
    unfold globalSum3
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
      sum_congr rfl fun w' _ => globalLocal_eq G ho u v w'
  rw [hp]
  simp only [globalSum3, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change globalSum3 S (w (adj G)) + globalSum3 S (fun u v w' => w (adj G) v u w') +
    globalSum3 S (fun u v w' => w (adj G) w' u v) - 2 * tri6 (adj G) S -
    (globalSum3 S (w G) + globalSum3 S (fun u v w' => w G v u w') +
    globalSum3 S (fun u v w' => w G w' u v)) -
    (globalSum3 S d + globalSum3 S (fun u v w' => d u w' v) +
    globalSum3 S (fun u v w' => d v w' u)) = _
  rw [hw1 (adj G), hw2, hw3, hw1 G, hw2, hw3, hd1, hd2, hd3]
  ring

open scoped Classical in
theorem globalDeficit_eq (S : Finset V) (G : V → V → Prop) (n : ℤ) :
    deficit G S n = (S.card : ℤ) * (n ^ 2 - n) - (2 * n - 1) * arcs G S + squares G S := by
  unfold deficit arcs squares
  calc
    _ = ∑ u ∈ S, (n ^ 2 - n - (2 * n - 1) * deg G S u + (deg G S u) ^ 2) :=
      sum_congr rfl fun u _ => by ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring

end Fdf
