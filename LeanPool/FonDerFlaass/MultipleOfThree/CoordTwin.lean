/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordMove
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordJump

/-! # Coord Twin -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
/-- Every pair of nonadjacent vertices of `S` has the same neighbours in `S`. -/
def coordFlat (G : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬adj G x y → (∀ z ∈ S, (adj G x z ↔ adj G y z))

open scoped Classical in
/-- Send `y` to the vertex `x` whose incident edges it copies and fix all other labels. -/
def coordCopy (x y v : V) : V := if v = y then x else v

open scoped Classical in
/-- The shadow functional for two additional labels, including their individual contributions.
-/
def coordTwo (G : V → V → Prop) (O : Finset V) (n : ℤ) (a b : V) : ℤ :=
  3 * (∑ z ∈ O, (deg (adj G) O z + (bit (adj G z a) + bit (adj G z b))) ^ 2)
    - 6 * n * arcs G O - 2 * tri6 (adj G) O - 6 * n ^ 3 +
    (coordContribution G O n a + coordContribution G O n b)

open scoped Classical in
theorem coord_two_convex (G : V → V → Prop) (O : Finset V) (n : ℤ) (x y : V) :
    coordTwo G O n x x + coordTwo G O n y y - 2 * coordTwo G O n x y =
    6*∑ z ∈ O, (bit (adj G z x) - bit (adj G z y)) ^ 2 := by
  let f (a b z : V) := (deg (adj G) O z + (bit (adj G z a) + bit (adj G z b))) ^ 2
  have h : (∑ z ∈ O, (f x x z + f y y z - 2 * f x y z)) =
      ∑ z ∈ O, 2 * (bit (adj G z x) - bit (adj G z y)) ^ 2 := by
    refine sum_congr rfl fun z _ => ?_
    unfold f
    ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  unfold coordTwo
  unfold f at h
  linarith only [h]

open scoped Classical in
theorem coord_best_flat {G : V → V → Prop} (S : Finset V) (n : ℤ) (ho : oriented G)
    (hmax : ∀ x ∈ S, ∀ y ∈ S, h3 (coordRemap G (coordCopy x y)) S n ≤ h3 G S n) :
    coordFlat G S := by
  intro x hx y hy hn z hz
  by_cases hxy : x = y
  · subst y; exact Iff.rfl
  let D : Finset V := {x, y}
  let O := S \ D
  have hd : Disjoint D O := sdiff_disjoint.symm
  have hsub : D ⊆ S := by
    intro u hu'
    simp only [D, mem_insert, mem_singleton] at hu'
    rcases hu' with rfl | rfl <;> assumption
  have hu : D ∪ O = S := union_sdiff_of_subset hsub
  have hi : ∀ u ∈ D, ∀ v ∈ D, ¬adj G u v := by
    have hrev : ¬adj G y x := fun h => hn (Or.symm h)
    intro u h1 v h2
    simp only [D, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | assumption | exact (adj_symm0 ho).1 _
  have he (f : V → V) (hf : ∀ u ∈ O, f u = u) (hD : ∀ u ∈ D, f u ∈ D) :
      h3 (coordRemap G f) S n = coordTwo G O n (f x) (f y) := by
    have h := coord_move_h3 ho f n D O hd hf (fun u h1 v h2 => hi _ (hD u h1) _ (hD v h2))
    rw [hu] at h
    have hne : x ∉ ({y}:Finset V) := by simpa using hxy
    simp only [D, sum_insert hne, sum_singleton] at h
    exact h
  have hbase : h3 G S n = coordTwo G O n x y := he id (fun _ _ => rfl) (fun _ h => h)
  have hxD : x ∈ D := by simp [D]
  have hyD : y ∈ D := by simp [D]
  have hfix (a b : V) (hb : b ∈ D) : ∀ u ∈ O, coordCopy a b u = u := by
    intro u h
    have hne : u ≠ b := by rintro rfl; exact (mem_sdiff.mp h).2 hb
    simp [coordCopy, hne]
  have hins (a b : V) (ha : a ∈ D) : ∀ u ∈ D, coordCopy a b u ∈ D := by
    intro u h
    unfold coordCopy
    split <;> assumption
  have hm := hmax x hx y hy
  have hm' := hmax y hy x hx
  rw [he _ (hfix x y hyD) (hins x y hxD), hbase] at hm
  rw [he _ (hfix y x hxD) (hins y x hyD), hbase] at hm'
  have at_source (a b : V) : coordCopy a b b = a := by simp [coordCopy]
  have at_target (a b : V) (hab : a ≠ b) : coordCopy a b a = a := by simp [coordCopy, hab]
  rw [at_target x y hxy, at_source] at hm
  rw [at_source, at_target y x (Ne.symm hxy)] at hm'
  by_cases hzd : z ∈ D
  · exact iff_of_false (hi x hxD z hzd) (hi y hyD z hzd)
  have hzo : z ∈ O := mem_sdiff.mpr ⟨hz, hzd⟩
  have hle : (bit (adj G z x) - bit (adj G z y)) ^ 2 ≤
       ∑ w ∈ O, (bit (adj G w x) - bit (adj G w y)) ^ 2 :=
    single_le_sum (f:=fun w => (bit (adj G w x) - bit (adj G w y)) ^ 2)
      (fun _ _ => sq_nonneg _) hzo
  have h0 : (bit (adj G z x) - bit (adj G z y)) ^ 2 ≤ 0 := by
    linarith only [hle, coord_two_convex G O n x y, hm, hm']
  rw [show adj G x z = adj G z x from propext or_comm,
    show adj G y z = adj G z y from propext or_comm]
  by_cases ha : adj G z x <;> by_cases hb : adj G z y <;> simp [bit, ha, hb] at h0 ⊢

end Fdf
