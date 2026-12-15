/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The supporting slope and the small-cost bound -/

public section

open Set

namespace FPPLattice

/-- Two-point cancellation and approximate unit-cost chords give a supporting slope. -/
theorem int_supporting_slope (S : Set (ℝ × ℝ))
    (hclose : ∀ p p' : ℝ × ℝ, p ∈ S → p' ∈ S → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * p.1 + b * p'.1 = 0 → 0 ≤ a * p.2 + b * p'.2)
    (hplus : ∀ ε : ℝ, 0 < ε → ∃ d z : ℝ, (d, z) ∈ S ∧ 0 < d ∧ z ≤ (1 + ε) * d)
    (hminus : ∀ ε : ℝ, 0 < ε → ∃ d z : ℝ, (d, z) ∈ S ∧ d < 0 ∧ z ≤ (1 + ε) * (-d)) :
    ∃ γ : ℝ, |γ| ≤ 1 ∧ ∀ p ∈ S, γ * p.1 ≤ p.2 := by
  have hratio {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
      (hp₁ : p.1 < 0) (hq₁ : 0 < q.1) : p.2 / p.1 ≤ q.2 / q.1 := by
    have hc := hclose p q hp hq q.1 (-p.1) hq₁.le (neg_nonneg.mpr hp₁.le) (by ring)
    apply (le_div_iff₀ hq₁).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff_of_neg hp₁).2
    linarith only [hc]
  have hneg {p : ℝ × ℝ} (hp : p ∈ S) (hp₁ : p.1 < 0) : p.2 / p.1 ≤ 1 := by
    by_contra! h
    obtain ⟨d, z, hdz, hd, hz⟩ := hplus ((p.2 / p.1 - 1) / 2) (by linarith only [h])
    have h₁ : p.2 / p.1 ≤ z / d := hratio hp hdz hp₁ hd
    have h₂ := (div_le_iff₀ hd).2 hz
    linarith only [h, h₁, h₂]
  have hpos {q : ℝ × ℝ} (hq : q ∈ S) (hq₁ : 0 < q.1) : -1 ≤ q.2 / q.1 := by
    by_contra! h
    obtain ⟨d, z, hdz, hd, hz⟩ := hminus ((-1 - q.2 / q.1) / 2) (by linarith only [h])
    have h₁ : z / d ≤ q.2 / q.1 := hratio hdz hq hd hq₁
    have h₂ : -(1 + (-1 - q.2 / q.1) / 2) ≤ z / d :=
      (le_div_iff_of_neg hd).2 (by linarith only [hz])
    linarith only [h, h₁, h₂]
  let L : Set ℝ := {x | ∃ p ∈ S, p.1 < 0 ∧ x = p.2 / p.1}
  have hLone : ∀ x ∈ L, x ≤ 1 := fun _ ⟨p, hp, hp₁, hx⟩ => hx.symm ▸ hneg hp hp₁
  have hL : BddAbove L := ⟨1, hLone⟩
  have hLne : L.Nonempty := by
    obtain ⟨d, z, hdz, hd, _⟩ := hminus 1 zero_lt_one
    exact ⟨z / d, (d, z), hdz, hd, rfl⟩
  refine ⟨max (-1) (sSup L), abs_le.mpr ⟨le_max_left .., max_le (by norm_num) ?_⟩, ?_⟩
  · exact csSup_le hLne hLone
  · intro p hp
    rcases lt_trichotomy p.1 0 with hn | hz | hp₁
    · exact (div_le_iff_of_neg hn).1 ((le_csSup hL ⟨p, hp, hn, rfl⟩).trans (le_max_right ..))
    · have h := hclose p p hp hp 1 0 zero_le_one le_rfl (by simp [hz])
      simpa only [hz, mul_zero, one_mul, zero_mul, add_zero] using h
    · apply (le_div_iff₀ hp₁).1
      exact max_le (hpos hp hp₁) (csSup_le hLne fun _ ⟨q, hq, hq₁, hx⟩ =>
        hx.symm ▸ hratio hq hp hq₁ hp₁)

/-- Repeating short increments bounds their mean cost by a linear function of their length. -/
theorem int_small_cost_of_superadditive_mean (f : ℝ → ℝ)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hsuper : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x + y))
    {d : ℝ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hrd : r ≤ d / 2) :
    f r ≤ (2 * f d / d) * r := by
  have hrepeat (n : ℕ) : (n : ℝ) * f r ≤ f ((n : ℝ) * r) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using hpos 0 le_rfl
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (hsuper _ _ (by positivity) hr.le)
  let n := ⌊d / r⌋₊
  have hpieces : (n : ℝ) * r ≤ d := (le_div_iff₀ hr).1 (Nat.floor_le (by positivity))
  have hbound : (n : ℝ) * f r ≤ f d := calc
    _ ≤ f ((n : ℝ) * r) := hrepeat n
    _ ≤ f ((n : ℝ) * r) + f (d - (n : ℝ) * r) :=
      le_add_of_nonneg_right (hpos _ (sub_nonneg.mpr hpieces))
    _ ≤ f d := by
      simpa only [add_sub_cancel] using hsuper ((n : ℝ) * r) (d - (n : ℝ) * r)
        (by positivity) (sub_nonneg.mpr hpieces)
  have hn : d / (2 * r) ≤ (n : ℝ) := by
    have h₂ : 2 ≤ d / r := (le_div_iff₀ hr).2 (by linarith only [hrd])
    have hfloor : d / r < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [mul_comm, div_mul_eq_div_div]
    linarith only [h₂, hfloor]
  have hmul := (mul_le_mul_of_nonneg_right hn (hpos r hr.le)).trans hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * r)] at hmul
  calc
    f r ≤ f d * (2 * r) / d := (le_div_iff₀ hd).2 ((mul_comm ..).trans_le hmul)
    _ = (2 * f d / d) * r := by ring

end FPPLattice

end
