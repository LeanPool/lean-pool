/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.SmallDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic derivative of weight 32

A weight-28 cubic on 128 points with trivial period group has such a derivative.
Its periods give four equal slices. Only one contains a nonzero derivative value.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low.Cubic28
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

omit e in
open scoped Classical in
private theorem gap (n w p : ℤ) (size : n = 32 ∨ n = 128) (pos : 0 < w)
    (small : 8 * w < 3 * n) (a : p ∣ n) (b : p ∣ w) (eq : (n - 2 * w) ^ 2 = n * p) :
    4 * w = n ∧ 4 * p = n := by
  obtain ⟨k, h⟩ := dvd_sub a (dvd_mul_of_dvd_right b 2)
  have hp : 0 < p := by nlinarith
  have r : (n - 2 * w) * k = n := by
    apply mul_right_cancel₀ (ne_of_gt hp)
    have m := congrArg (fun x => (n - 2 * w) * x) h
    linarith
  have t : k = 2 ∨ k = 3 := by
    have : 1 < k := by by_contra! j; nlinarith
    have : k < 4 := by by_contra! j; nlinarith
    omega
  rcases t with rfl | rfl <;> omega

open scoped Classical in
theorem low28 (H : Finset G) (hc : closed H) (f : G → Bool) (q : quad f)
    (size : (H.card : ℤ) = 32 ∨ (H.card : ℤ) = 128)
    (pos : 0 < wt H f) (small : 8 * wt H f < 3 * (H.card : ℤ)) :
    4 * wt H f = H.card ∧ 4 * ((Per H f).card : ℤ) = H.card := by
  obtain ⟨a, b⟩ := perDvd e H hc f
  exact gap _ _ _ size pos small a b (quadraticEq e H hc f q (by omega))

variable [Fintype G]

open scoped Classical in
theorem small28 (size : Fintype.card G = 128) (f : G → Bool) (q : cube f)
    (w : wt univ f = 28) (ap : ∀ u ∈ Per univ f, u = 0) :
    ∃ u, wt univ (D f u) = 32 := by
  have h : closed (univ : Finset G) := full
  have sz : ((univ : Finset G).card : ℤ) = 128 := by simp [size]
  by_contra! bad
  have t : ∑ u : G, (48 - if u = 0 then (48 : ℤ) else 0) ≤
      ∑ u : G, wt univ (D f u) := by
    apply sum_le_sum
    intro u hu
    have pos := positive univ (D f u)
    split
    · omega
    · rename_i no
      have d := mt (per univ f u hu).mpr (mt (ap u) no)
      by_contra! r
      have a := (low28 e univ h _ (q u) (by omega) (by omega) (by omega)).1
      exact bad u (by omega)
  have a : ∑ u : G, wt univ (D f u) =
      128 * (wt univ f + wt univ f) - 2 * wt univ f * wt univ f := by
    rw [← sz]
    exact avg e univ h f f
  rw [a, sum_sub_distrib, w] at t
  simp [size] at t

open scoped Classical in
theorem split28 (size : Fintype.card G = 128) (f : G → Bool) (q : cube f)
    (u : G) (w : wt univ (D f u) = 32) :
    ∃ (H : Finset G) (t a b c : G), closed H ∧ H.card = 32 ∧ u ∈ H ∧ u ≠ 0 ∧
      (∀ r ∈ ({a, b, c} : Finset G), ∀ x ∈ H, tr f r (x + u) = tr f r x) ∧
      (∀ x ∈ H, D f u (t + x) = true) ∧
      (∀ p : G → ℤ, ∑ y : G, p y = (∑ x ∈ H, p (t + x)) + (∑ x ∈ H, p (a + x)) +
        (∑ x ∈ H, p (b + x)) + (∑ x ∈ H, p (c + x))) ∧
      wt univ f = 16 + wt H (tr f a) + wt H (tr f b) + wt H (tr f c) := by
  let g := D f u
  let H := Per univ g
  have h : closed H := perClosed _ (full) g
  have sz : ((univ : Finset G).card : ℤ) = 128 := by simp [size]
  change wt univ g = 32 at w
  have n := (low28 e univ (full) g (q u) (by omega) (by omega) (by omega)).2
  have hn : H.card = 32 := by unfold H; omega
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
  have row (r) : ∑ x ∈ H, bit (g (r + x)) = 32 * bit (g r) := by
    rw [sum_congr rfl (g := fun _ => bit (g r)) (fun x hx => by rw [eg r x hx])]
    simp [hn]
  unfold wt at w
  rw [E] at w
  simp_rw [row] at w
  obtain ⟨t, ht, gt⟩ : ∃ t ∈ R, g t = true := by
    by_contra! k
    have r : ∑ t ∈ R, 32 * bit (g t) = 0 := sum_eq_zero fun t ht => by simp [k _ ht, bit]
    omega
  have half : wt H (tr f t) = 16 := by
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
  refine ⟨H, t, a, b, c, h, hn, hu, ne, ?_, ?_, ?_, ?_⟩
  · intro r hr x hx
    rw [← abc] at hr
    rw [← add_sum_erase _ _ ht] at w
    have p : 32 * bit (g r) ≤ ∑ z ∈ R.erase t, 32 * bit (g z) :=
      single_le_sum (f := fun z => 32 * bit (g z)) (fun _ _ => by unfold bit; split <;> decide) hr
    simp [gt, bit] at w
    have d : g r = false := by cases o : g r <;> simp [o, bit] at p ⊢; omega
    have l := (eg r x hx).trans d
    simp only [g, D, add_assoc] at l
    exact (by decide : ∀ i j : Bool, xor i j = false → j = i) _ _ l
  · intro x hx
    exact (eg t x hx).trans gt
  · intro p
    have eq := E p
    rw [← add_sum_erase _ _ ht, abc, sum_insert (by simp [ab, ac]),
      sum_insert (by simp [bc]), sum_singleton] at eq
    rw [eq]
    ac_rfl
  · have eq := E (fun x => bit (f x))
    rw [← add_sum_erase _ _ ht, abc, sum_insert (by simp [ab, ac]),
      sum_insert (by simp [bc]), sum_singleton] at eq
    change wt univ f = wt H (tr f t) + (wt H (tr f a) + (wt H (tr f b) + wt H (tr f c))) at eq
    omega

end

end LeanPool.ColumnGeometry.Low.Cubic28
