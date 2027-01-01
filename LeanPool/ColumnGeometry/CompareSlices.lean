/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Tile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing translated restrictions

The slices on a subgroup of order 64 are compared through their differences.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

omit e in
theorem shiftQuad (f : G → Bool) (q : quad f) (a : G) : quad (tr f a) := by
  intro u v x y
  simpa only [D, tr, add_assoc] using q u v (a + x) (a + y)

omit e in
theorem shiftCube (f : G → Bool) (q : cube f) (a : G) : cube (tr f a) := by
  intro u
  have : D (tr f a) u = tr (D f u) a := by ext; simp only [tr, D, add_assoc]
  rw [this]
  exact shiftQuad _ (q u) _

open scoped Classical in
theorem minCube (H : Finset G) (hc : closed H) (size : H.card = 64)
    (f : G → Bool) (q : cube f) : wt H f = 0 ∨ 8 ≤ wt H f := by
  by_contra! bad
  have c : ∀ x ∈ H, f x = f 0 := by
    intro x hx
    have b := dbl e H hc f x hx
    have l := positive H (D f x)
    have z : wt H (D f x) = 0 := by
      by_contra nz
      have m := (low e H hc _ (q x) (by omega) (by omega) (by omega)).1
      omega
    simpa [D, eq_comm (a := f 0)] using (zero _ _).mp z 0 hc.1
  have r : wt H f = ∑ _ ∈ H, bit (f 0) := sum_congr rfl fun x hx => by rw [c x hx]
  cases z : f 0 <;> simp [z, bit, size] at r <;> omega

variable (H : Finset G) (hc : closed H) (size : H.card = 64)
  (f : G → Bool) (q : cube f) (a b : G)

include hc size q

omit size in
open scoped Classical in
theorem mixed (u : G) (hu : u ∈ H) :
    ∃ g : G → Bool, quad g ∧ g = (fun x => xor (tr f a x) (tr f b (x + u))) ∧
      wt H g ≤ wt H (tr f a) + wt H (tr f b) ∧
      (wt H g = 0 → wt H (tr f a) = wt H (tr f b)) := by
  let g := fun x => xor (tr f a x) (tr f b (x + u))
  have cg : g = tr (D f (a + (b + u))) a := by
    ext x
    have t : a + x + (a + (b + u)) = b + (x + u) := by
      calc
        _ = a + a + (b + (x + u)) := by ac_rfl
        _ = _ := by rw [e, zero_add]
    simp only [g, tr, D, t]
  refine ⟨g, by rw [cg]; exact shiftQuad _ (q _) _, rfl, ?_ , ?_⟩
  · have i : ∀ x y, bit (xor x y) ≤ bit x + bit y := by decide
    have t := sum_le_sum (s := H) fun x _ => i (tr f a x) (tr f b (x + u))
    rw [sum_add_distrib, shift e H hc (fun x => bit (tr f b x)) u hu] at t
    exact t
  · intro z
    unfold wt
    rw [← shift e H hc (fun x => bit (tr f b x)) u hu]
    apply sum_congr rfl
    intro x hx
    have d := (zero _ _).mp z x hx
    have h : tr f a x = tr f b (x + u) :=
      (by decide : ∀ p q : Bool, xor p q = false → p = q) _ _ d
    rw [h]

open scoped Classical in
theorem emptySide (u : G) (hu : u ∈ H) (nu : u ≠ 0)
    (period : ∀ x ∈ H, tr f b (x + u) = tr f b x)
    (z : wt H (tr f a) = 0) :
    wt H (tr f b) = 0 ∨ ((wt H (tr f b) = 16 ∨ 24 ≤ wt H (tr f b)) ∧ wt H (tr f b) ≠ 28) := by
  obtain ⟨g, t, rfl', _, _⟩ := mixed e H hc f q a b 0 hc.1
  have eq (x) (hx : x ∈ H) : g x = tr f b x := by
    simp [rfl', (zero _ _).mp z x hx]
  have w : wt H (tr f b) = wt H g := sum_congr rfl fun x hx => by rw [eq x hx]
  rw [w]
  by_cases j : wt H g = 0
  · exact Or.inl j
  have pos := positive H g
  right
  constructor
  · by_contra! lo
    have l := (low e H hc _ t (by omega) (by omega) (by omega)).1
    omega
  · intro h
    have m := quadraticEq e H hc _ t (by omega)
    have i : u ∈ Per H g := mem_filter.mpr ⟨hu, fun x hx => by
      rw [eq _ (hc.2 _ hx _ hu), eq _ hx, period _ hx]⟩
    have p : 1 < (Per H g).card := one_lt_card.mpr ⟨u, i, 0, (perClosed H hc g).1, nu⟩
    rw [h, size] at m
    norm_num at m
    omega

open scoped Classical in
theorem same (lo : 8 ≤ wt H (tr f a)) (lo' : 8 ≤ wt H (tr f b))
    (s : wt H (tr f a) + wt H (tr f b) ≤ 20) :
    wt H (tr f a) = wt H (tr f b) := by
  by_contra ne
  have r := avg e H hc (tr f a) (tr f b)
  have t : ∀ u ∈ H, wt H (fun x => xor (tr f a x) (tr f b (x + u))) = 16 := by
    intro u hu
    obtain ⟨g, z, k, v, l⟩ := mixed e H hc f q a b u hu
    rw [← k]
    have nz := mt l ne
    have pos := positive H g
    have d := (low e H hc g z (by omega) (by omega) (by omega)).1
    omega
  rw [sum_congr rfl t, sum_const, nsmul_eq_mul, size] at r
  norm_num at r
  have aux (x y : ℤ) (i : 8 ≤ x) (j : x < y) (k : x + y ≤ 20)
      (m : 1024 = 64 * (x + y) - 2 * x * y) : False := by
    have h : x = 8 ∨ x = 9 := by omega
    rcases h with rfl | rfl <;> omega
  rcases lt_or_gt_of_ne ne with j | j
  · exact aux _ _ lo j s r
  · exact aux _ _ lo' j (by omega) (by linarith)

end

end LeanPool.ColumnGeometry.Low
