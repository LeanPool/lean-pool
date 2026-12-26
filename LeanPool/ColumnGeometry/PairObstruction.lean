/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Spectrum
import Mathlib.Tactic.Ring

/-!
# The middle layer cannot lie in a hyperplane

A single point of the upper layer in the hyperplane would force exactly one
ordered pair in a nonzero translate. Translation interchanges the two entries.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Obstruction
open Finset Low

noncomputable section

variable {G : Type} [AddCommGroup G]

variable {c : Fin 43 → G →+ ZMod 2} (p : Spectrum c) (e : ∀ x : G, x + x = 0)

variable [Fintype G] (n : Fintype.card G = 128)

open scoped Classical in
lemma two_hits (f : G → Bool) (x : G)
    (a : ∑ y, bit (f y) * bit (f (y + x)) = 12) :
    ∃ y, f y = true ∧ f (y + x) = true := by
  by_contra! h
  have z : ∑ y, bit (f y) * bit (f (y + x)) = 0 := by
    apply sum_eq_zero
    intro y _
    cases w : f y with
    | false => simp [bit]
    | true => simp [bit, h y w]
  omega

include e in
open scoped Classical in
lemma no_single (x : G) (nx : x ≠ 0) :
    ∑ y, hi c y * hi c (y + x) ≠ 1 := by
  let A := univ.filter (fun y => B c y = 2 ∧ B c (y + x) = 2)
  have d (y) : hi c y * hi c (y + x) =
      if B c y = 2 ∧ B c (y + x) = 2 then 1 else 0 := by
    unfold hi
    split_ifs <;> simp_all
  simp_rw [d]
  rw [sum_boole]
  intro a
  rw [Nat.cast_eq_one] at a
  obtain ⟨y, r⟩ := Finset.card_eq_one.mp (show A.card = 1 from a)
  have h : ∀ z, B c z = 2 ∧ B c (z + x) = 2 ↔ z = y := by
    intro z
    have t : z ∈ A ↔ z = y := by rw [r, mem_singleton]
    simpa [A] using t
  have u := (h y).mpr rfl
  have v := (h (y + x)).mp ⟨u.2, by rw [inv e]; exact u.1⟩
  exact nx (add_left_cancel (v.trans (add_zero y).symm))

include p e n in
open scoped Classical in
theorem no_hyperplane (H : Finset G) (hc : closed H) (hn : H.card = 64)
    (inside : ∀ x, mid c x = true → x ∈ H)
    (corr : ∀ x ∈ H, x ≠ 0 → ∑ y, bit (mid c y) * bit (mid c (y + x)) = 12) :
    False := by
  obtain ⟨l, hl, bl, u⟩ := unique_high p n e H hc hn inside
  have nl : l ≠ 0 := by rintro rfl; simp at bl
  obtain ⟨x, hx, hxl⟩ := two_hits _ _ (corr l hl nl)
  have nx : x ≠ 0 := by rintro rfl; simp [mid, bl] at hxl
  have a := inside x hx
  have b := corr x a nx
  have m : B c x = 1 := by simpa [mid] using hx
  have v := convolution p n e x
  rw [m, show delta x = 0 by simp [delta, nx]] at v
  have cross : ∑ y, hi c y * bit (mid c (y + x)) = 1 := by
    rw [sum_eq_single l]
    · rw [add_comm l x, hxl]
      norm_num [hi, bl, bit]
    · intro y _ ne
      cases r : mid c (y + x) with
      | false => simp [bit]
      | true =>
        have t := inside _ r
        have g := hc.2 _ t _ a
        rw [inv e] at g
        have j : B c y ≠ 2 := fun h => ne (u y g h)
        simp [hi, j]
    · simp
  have cross' : ∑ y, bit (mid c y) * hi c (y + x) = 1 := by
    have t := shift e univ full (fun y => hi c y * bit (mid c (y + x))) x (mem_univ _)
    simp only [inv e] at t
    rw [← cross, ← t]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have factor (y) : B c y * B c (y + x) =
      bit (mid c y) * bit (mid c (y + x)) +
      2 * (hi c y * bit (mid c (y + x))) +
      2 * (bit (mid c y) * hi c (y + x)) +
      4 * (hi c y * hi c (y + x)) := by
    rw [(parts p y).1, (parts p (y + x)).1]
    ring
  simp only [factor, sum_add_distrib, ← mul_sum, b, cross, cross'] at v
  exact no_single (c := c) e x nx (by omega)

end

end LeanPool.ColumnGeometry.Obstruction
