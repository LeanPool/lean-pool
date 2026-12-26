/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Exclude
import all LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four equal-column pairs and the central weight

The indicator of zero together with the central weight class is cubic. Its excluded
weights sharpen the bounds on column collisions and words of weight 24.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.PairEnergy
open Finset Low

noncomputable section

variable (C : Code)

open scoped Classical in
/-- Indicator of zero and the weight-24 class together. -/
def center (x : C) : Bool := decide (x = 0 ∨ weight x.val = 24)

open scoped Classical in
/-- A congruence modulo 16 in terms of the coordinate characters. -/
private def represents (f : C → Bool) (d : ℤ) : Prop :=
  ∃ (a : Position → ℤ) (k : ℤ), ∀ x : C,
    16 ∣ 8 * bit (f x) - (k + d * ∑ i, a i * sign (x.val i))

open scoped Classical in
private theorem diff (f : C → Bool) (d : ℤ) (r : represents C f d) (u : C) :
    represents C (D f u) (d * 2) := by
  obtain ⟨a, k, h⟩ := r
  let b := fun i => if u.val i = 0 then 0 else a i
  refine ⟨b, 0, fun x => ?_⟩
  have p : ∀ i j : Bool, (16 : ℤ) ∣ 8 * bit (xor i j) - (8 * bit i - 8 * bit j) := by decide
  have g := dvd_add (p (f x) (f (x + u))) (dvd_sub (h x) (h (x + u)))
  have row (i : Position) : a i * sign (x.val i) - a i * sign ((x + u).val i) =
      2 * (b i * sign (x.val i)) := by
    change a i * sign (x.val i) - a i * sign (x.val i + u.val i) = _
    rw [sign_add]
    unfold b
    by_cases hu : u.val i = 0
    · simp [hu, sign]
    · rw [ite_eq_right hu, show sign (u.val i) = -1 by simp [sign, hu]]
      ring
  have s := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_sub_distrib, ← mul_sum] at s
  convert g using 1
  unfold D
  have z := congrArg (fun x => d * x) s
  linarith

open scoped Classical in
theorem center_cube (hw : AllowedWeights C) : cube (center C) := by
  have h : represents C (center C) 1 := by
    refine ⟨fun _ => 1, 8, fun x => ?_⟩
    simp only [one_mul]
    change 16 ∣ 8 * bit (center C x) - (8 + signedWeight x.val)
    rw [signed_eq]
    by_cases z : x = 0
    · subst x; simp [center, bit, weight]
    rcases hw x z with m | m | m <;> simp [center, bit, z, m]
  intro u v w x y
  let f := D (D (D (center C) u) v) w
  have h3 : represents C f 8 := diff C _ _ (diff C _ _ (diff C _ _ h u) v) w
  obtain ⟨a, k, r⟩ := h3
  have even (i : Position) : (2 : ℤ) ∣ a i * sign (x.val i) - a i * sign (y.val i) := by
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

open scoped Classical in
theorem equal_pairs_le_four (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) : count C 0 ≤ 4 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have e (x : C) : x + x = 0 := by
    apply Subtype.ext
    funext i
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (x.val i)
  have row (x : C) : bit (center C x) =
      (if x = 0 then 1 else 0) + (if weight x.val = 24 then 1 else 0) := by
    by_cases a : x = 0
    · subst x; simp [center, bit, weight]
    · simp [center, bit, a]
  have m : wt univ (center C) + 8 * count C 0 = 100 := by
    unfold wt
    simp_rw [row]
    rw [sum_add_distrib]
    have z := central C size hw
    simp
    omega
  have t := equal_pairs_le_eight C dim hw
  by_contra! bad
  exact Low.exclude e size (center C) (center_cube C hw) (by omega)

open scoped Classical in
theorem pair_and_central [Fintype C] (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    (∑ i : Position, ∑ j : Position, if i < j ∧ (∀ x : C, x.val i = x.val j)
      then (1 : ℤ) else 0) ≤ 4 ∧
    67 ≤ (univ.filter fun x : C => weight x.val = 24).card := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have p := equal_pairs_le_four C dim hw
  have z := central C size hw
  refine ⟨?_, by omega⟩
  have eq (i j) : col C i + col C j = 0 ↔ ∀ x : C, x.val i = x.val j := by
    constructor
    · intro t x
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (DFunLike.congr_fun t x)
    · intro l
      apply AddMonoidHom.ext
      intro x
      change x.val i + x.val j = 0
      rw [l x]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  simpa only [count, eq] using p

end

end LeanPool.ColumnGeometry.PairEnergy
