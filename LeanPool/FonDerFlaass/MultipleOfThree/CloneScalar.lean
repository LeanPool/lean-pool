/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Clone Scalar -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

open scoped Classical in
theorem clone_cost_lo (r h : ℤ) (hh : h ≤ r) :
    cost r h = (r - h) * (r - 1 - h) := by
  by_cases h' : h = r
  · subst h
    simp [cost]
  · have h1 : 0 ≤ r - 1 - h := by omega
    simp [cost, max_eq_right (by omega : 0 ≤ r - h), max_eq_right h1]

open scoped Classical in
theorem clone_cost_hi (r h : ℤ) (hh : r ≤ h) : cost r h = 0 := by
  simp [cost, max_eq_left (by omega : r - h ≤ 0)]

open scoped Classical in
theorem clone_cost_support (r h z : ℤ) :
    cost r z ≤ cost r h +
      (if h ≤ r then (1 - 2 * r) + 2 * h else 0) * (z - h) + (z - h) ^ 2 := by
  by_cases hrh : h ≤ r
  · rw [ite_eq_left hrh, clone_cost_lo r h hrh]
    by_cases hrz : z ≤ r
    · rw [clone_cost_lo r z hrz]
      ring_nf
      exact le_rfl
    · rw [clone_cost_hi r z (by omega)]
      have hprod : 0 ≤ (z - r) * (z - r + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
  · rw [ite_eq_right hrh, clone_cost_hi r h (by omega)]
    by_cases hrz : r ≤ z
    · rw [clone_cost_hi r z hrz]
      simpa only [zero_mul, zero_add] using (sq_nonneg (z - h))
    · rw [clone_cost_lo r z (by omega)]
      have hprod : 0 ≤ (r - z) * (2 * (h - r) + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (h - r)]

open scoped Classical in
theorem clone_cost_jensen (r a u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * cost r (a + u + v) + v * cost r a ≤
      (u + v) * cost r (a + u) + (u + v) * u * v := by
  have h₁ := mul_le_mul_of_nonneg_left (clone_cost_support r (a + u) (a + u + v)) hu
  have h₂ := mul_le_mul_of_nonneg_left (clone_cost_support r (a + u) a) hv
  have h := add_le_add h₁ h₂
  ring_nf at h ⊢
  exact h

open scoped Classical in
theorem clone_cost_step (r a : ℤ) (hr : 2 ≤ r) (ha : 0 ≤ a) :
    cost r a - cost r (a + 1) ≤ 2 * (r - 1) := by
  by_cases h : a + 1 ≤ r
  · rw [clone_cost_lo _ _ (by omega), clone_cost_lo _ _ h]
    nlinarith
  · rw [clone_cost_hi _ _ (by omega), clone_cost_hi _ _ (by omega)]
    omega

open scoped Classical in
theorem clone_cost_drop (r a : ℤ) (v : ℕ) (hr : 2 ≤ r) (ha : 0 ≤ a) :
    cost r a - cost r (a + v) ≤ 2 * (r - 1) * v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h := clone_cost_step r (a + v) hr (by positivity)
    rw [Nat.cast_succ]
    have harg : a + ((v : ℤ) + 1) = (a + v) + 1 := by ring
    rw [harg]
    linarith

open scoped Classical in
theorem clone_oriented_pull {V : Type} {G : V → V → Prop} (ho : oriented G) (f : V → V) :
    oriented (fun u v => G (f u) (f v)) :=
  ⟨fun u => ho.1 (f u), fun u v => ho.2 (f u) (f v)⟩

open scoped Classical in
theorem clone_clean_pull {V : Type} {G : V → V → Prop}
    (ho : oriented G) (hc : clean G) (f : V → V) :
    clean (fun u v => G (f u) (f v)) := by
  rintro ⟨a, b, c, d, _, _, _, _, _, _, hab, hbc, hcd, hda, hnac, hnca, hnbd, hndb⟩
  apply hc
  refine ⟨f a, f b, f c, f d, ?_, ?_, ?_, ?_, ?_, ?_, hab, hbc, hcd, hda, hnac, hnca, hnbd, hndb⟩
  · intro h; rw [h] at hab; exact ho.1 _ hab
  · intro h; rw [h] at hab; exact ho.2 _ _ hab hbc
  · intro h; rw [h] at hda; exact ho.1 _ hda
  · intro h; rw [h] at hbc; exact ho.1 _ hbc
  · intro h; rw [h] at hbc; exact ho.2 _ _ hbc hcd
  · intro h; rw [h] at hcd; exact ho.1 _ hcd

end Fdf
