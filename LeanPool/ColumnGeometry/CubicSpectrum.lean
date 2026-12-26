/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Spectrum
import all LeanPool.ColumnGeometry.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The middle layer has degree at most three

The coefficient of each remaining character doubles at each difference.
After three differences the function is constant modulo the required parity.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Obstruction
open Finset Low

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (c : Fin 43 → G →+ ZMod 2)

open scoped Classical in
/-- Representation modulo sixteen by integral multiples of the given characters. -/
private def represents (c : Fin 43 → G →+ ZMod 2) (f : G → Bool) (d : ℤ) : Prop :=
  ∃ (a : Fin 43 → ℤ) (k : ℤ), ∀ x : G,
    16 ∣ 8 * bit (f x) - (k + d * ∑ i, a i * sign (c i x))

open scoped Classical in
private theorem diff (f : G → Bool) (d : ℤ) (r : represents c f d) (u : G) :
    represents c (D f u) (d * 2) := by
  obtain ⟨a, k, h⟩ := r
  let b := fun i => if c i u = 0 then 0 else a i
  refine ⟨b, 0, fun x => ?_⟩
  have p : ∀ i j : Bool, (16 : ℤ) ∣ 8 * bit (xor i j) - (8 * bit i - 8 * bit j) := by decide
  have g := dvd_add (p (f x) (f (x + u))) (dvd_sub (h x) (h (x + u)))
  have row (i : Fin 43) : a i * sign (c i x) - a i * sign (c i (x + u)) =
      2 * (b i * sign (c i x)) := by
    rw [map_add]
    rw [sign_add]
    unfold b
    by_cases hu : c i u = 0
    · simp [hu, sign]
    · rw [ite_eq_right hu, show sign (c i u) = -1 by simp [sign, hu]]
      ring
  have s := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_sub_distrib, ← mul_sum] at s
  convert g using 1
  unfold D
  have z := congrArg (fun x => d * x) s
  linarith

open scoped Classical in
theorem mid_cube (p : Spectrum c) : cube (mid c) := by
  have h : represents c (mid c) 1 := by
    refine ⟨fun _ => -1, 3, fun x => ?_⟩
    simp only [neg_one_mul, one_mul, sum_neg_distrib]
    change 16 ∣ 8 * bit (mid c x) - (3 + -spec c x)
    have h := (values p x).1
    have z := (parts p x).1
    omega
  intro u v w x y
  let f := D (D (D (mid c) u) v) w
  have h3 : represents c f 8 := diff c _ _ (diff c _ _ (diff c _ _ h u) v) w
  obtain ⟨a, k, r⟩ := h3
  have even (i : Fin 43) : (2 : ℤ) ∣ a i * sign (c i x) - a i * sign (c i y) := by
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    unfold sign; split <;> split <;> decide
  have s := dvd_sum (s := univ) (fun i _ => even i)
  rw [sum_sub_distrib] at s
  obtain ⟨m, hm⟩ := s
  obtain ⟨j, hj⟩ := r x
  obtain ⟨l, hl⟩ := r y
  change f x = f y
  cases X : f x <;> cases Y : f y <;> simp [X, Y, bit] at hj hl ⊢ <;> omega

end

end LeanPool.ColumnGeometry.Obstruction
