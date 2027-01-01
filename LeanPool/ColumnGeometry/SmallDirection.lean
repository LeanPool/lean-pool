/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.CompareSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A direction of small difference weight

A direction of weight 64 gives a decomposition into four translates.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

omit e in
open scoped Classical in
theorem pmem (S : Finset G) (g : G → Bool) (u : G) :
    u ∈ Per S g ↔ u ∈ S ∧ ∀ y ∈ S, g (y + u) = g y := mem_filter

variable [Fintype G]

omit e in
open scoped Classical in
theorem full : closed (univ : Finset G) := by simp [closed]

open scoped Classical in
theorem smallD (size : Fintype.card G = 256) (f : G → Bool) (q : cube f)
    (w : wt univ f = 36 ∨ wt univ f = 44 ∨ wt univ f = 52 ∨ wt univ f = 60) :
    ∃ u, wt univ (D f u) = 64 := by
  have h : closed (univ : Finset G) := full
  have sz : ((univ : Finset G).card : ℤ) = 256 := by simp [size]
  obtain ⟨i, j⟩ := perDvd e univ h f
  rw [sz] at i
  have p : ((Per univ f).card : ℤ) ≤ 4 := by
    have m : ((Per univ f).card : ℤ) ∣ 4 := by
      rcases w with l | l | l | l <;> rw [l] at j
      · exact (show (256 : ℤ) - 7 * 36 = 4 by decide) ▸ (dvd_sub i (dvd_mul_of_dvd_right j 7))
      · exact (show 35 * (44 : ℤ) - 6 * 256 = 4 by decide) ▸
          (dvd_sub (dvd_mul_of_dvd_right j 35) (dvd_mul_of_dvd_right i 6))
      · exact (show 5 * (52 : ℤ) - 256 = 4 by decide) ▸ (dvd_sub (dvd_mul_of_dvd_right j 5) i)
      · exact (show 4 * (256 : ℤ) - 17 * 60 = 4 by decide) ▸
          (dvd_sub (dvd_mul_of_dvd_right i 4) (dvd_mul_of_dvd_right j 17))
    exact Int.le_of_dvd (by decide) m
  by_contra! bad
  have t : ∑ u : G, (96 - if u ∈ Per univ f then (96 : ℤ) else 0) ≤
      ∑ u : G, wt univ (D f u) := by
    apply sum_le_sum
    intro u hu
    have pos := positive univ (D f u)
    split
    · omega
    · rename_i o
      have d := mt (per univ f u hu).mpr o
      by_contra! r
      have a := (low e univ h _ (q u) (by omega) (by omega) (by omega)).1
      exact bad u (by omega)
  have a : ∑ u : G, wt univ (D f u) =
      256 * (wt univ f + wt univ f) - 2 * wt univ f * wt univ f := by
    rw [← sz]; exact avg e univ h f f
  rw [a, sum_sub_distrib, sum_ite] at t
  have bound :
      (256 : ℤ) * 96 - (Per univ f).card * (96 : ℤ) ≤
        256 * (wt univ f + wt univ f) - 2 * wt univ f * wt univ f := by
    simpa [size] using t
  rcases w with l | l | l | l <;> rw [l] at bound <;> omega

open scoped Classical in
theorem splitFour (size : Fintype.card G = 256) (f : G → Bool) (q : cube f)
    (u : G) (w : wt univ (D f u) = 64) :
    ∃ (H : Finset G) (a b c : G), closed H ∧ H.card = 64 ∧ u ∈ H ∧ u ≠ 0 ∧
      (∀ r ∈ ({a, b, c} : Finset G), ∀ x ∈ H, tr f r (x + u) = tr f r x) ∧
      wt univ f = 32 + wt H (tr f a) + wt H (tr f b) + wt H (tr f c) := by
  let g := D f u
  let H := Per univ g
  have h : closed H := perClosed _ (full) g
  have sz : ((univ : Finset G).card : ℤ) = 256 := by simp [size]
  change wt univ g = 64 at w
  have n := (low e univ (full) g (q u) (by omega) (by omega) (by omega)).2
  have hn : H.card = 64 := by unfold H; omega
  have hu : u ∈ H := by
    refine (pmem univ g u).mpr ⟨mem_univ _, fun x _ => ?_⟩
    simp [g, D, inv e, Bool.xor_comm]
  have ne : u ≠ 0 := by
    rintro rfl
    simp [g, D, wt, bit] at w
  obtain ⟨R, _, E⟩ := tile e H h univ (by simp)
  have rcard : R.card = 4 := by
    have eq := E (fun _ => 1)
    simp [size, hn] at eq
    omega
  have eg (r) (x) (hx : x ∈ H) : g (r + x) = g r :=
    ((pmem univ g x).mp hx).2 r (mem_univ _)
  have row (r) : ∑ x ∈ H, bit (g (r + x)) = 64 * bit (g r) := by
    rw [sum_congr rfl (g := fun _ => bit (g r)) (fun x hx => by rw [eg r x hx])]
    simp [hn]
  unfold wt at w
  rw [E] at w
  simp_rw [row] at w
  obtain ⟨t, ht, gt⟩ : ∃ t ∈ R, g t = true := by
    by_contra! k
    have r : ∑ t ∈ R, 64 * bit (g t) = 0 := sum_eq_zero fun t ht => by simp [k _ ht, bit]
    omega
  have half : wt H (tr f t) = 32 := by
    have l := shift e H h (fun x => bit (tr f t x)) u hu
    have eq : ∑ x ∈ H, (bit (tr f t x) + bit (tr f t (x + u))) = ∑ _ ∈ H, (1 : ℤ) := by
      apply sum_congr rfl
      intro x hx
      have m := (eg t x hx).trans gt
      simp only [g, D, add_assoc] at m
      exact (by decide : ∀ i j : Bool, xor i j = true → bit i + bit j = 1) _ _ m
    rw [sum_add_distrib, l, sum_const, nsmul_eq_mul, hn] at eq
    unfold wt; omega
  obtain ⟨a, b, c, ab, ac, bc, abc⟩ := card_eq_three.mp
    (show (R.erase t).card = 3 by rw [card_erase_of_mem ht, rcard])
  refine ⟨H, a, b, c, h, hn, hu, ne, ?_, ?_⟩
  · intro r hr x hx
    rw [← abc] at hr
    rw [← add_sum_erase _ _ ht] at w
    have p : 64 * bit (g r) ≤ ∑ z ∈ R.erase t, 64 * bit (g z) :=
      single_le_sum (f := fun z => 64 * bit (g z)) (fun _ _ => by unfold bit; split <;> decide) hr
    simp [gt, bit] at w
    have d : g r = false := by cases o : g r <;> simp [o, bit] at p ⊢; omega
    have l := (eg r x hx).trans d
    simp only [g, D, add_assoc] at l
    exact (by decide : ∀ i j : Bool, xor i j = false → j = i) _ _ l
  · have eq := E (fun x => bit (f x))
    rw [← add_sum_erase _ _ ht, abc, sum_insert (by simp [ab, ac]),
      sum_insert (by simp [bc]), sum_singleton] at eq
    change wt univ f = wt H (tr f t) + (wt H (tr f a) + (wt H (tr f b) + wt H (tr f c))) at eq
    omega

end

end LeanPool.ColumnGeometry.Low
