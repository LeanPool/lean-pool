/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Gradient

/-!
# Equilibrium equations at the endpoints of the parameter interval
-/

@[expose] public section

noncomputable section
namespace Niven
open Finset
variable {m k : ℕ} {a b : ℕ} {ha : 0 < a} {hb : 0 < b} {x : Roots m} {t : ℝ}

theorem swap_frac (x y : ℝ) : -1 / (x - y) = (y - x)⁻¹ := by
  rw [neg_div, ←div_neg, neg_sub, one_div]

theorem first_force (ht : t = 0 ∨ t = 1) (p j : Fin m) (hp : p.val < k) :
    force k t x p j = if j.val < k then 1 / (x p - x j) else t / (x p - 1) := by
  by_cases hj : j.val < k
  · rw [ite_eq_left hj]
    rcases lt_trichotomy p j with h|rfl|h
    · simp [force, dA, dB, sep, h, not_lt.mpr h.le, hj.not_ge, swap_frac]
    · simp [force, dA, dB]
    · simp [force, dA, dB, sep, h, not_lt.mpr h.le, hp.not_ge]
  · have h : p < j := Fin.lt_def.mpr (by omega)
    rw [ite_eq_right hj]
    rcases ht with rfl|rfl
    · simp [force, dA, dB, sep, h, not_lt.mpr h.le, hp, le_of_not_gt hj]
    · simp [force, dA, dB, sep, h, not_lt.mpr h.le, hp, le_of_not_gt hj, swap_frac]

theorem left_stat (ht : t = 0 ∨ t = 1) (h : (system m k a b ha hb).Best t x)
    (p : Fin m) (hp : p.val < k) :
    a * (1 / x p) + (1 + b * t) * (1 / (x p - 1)) + 4 * (∑ j, force k t x p j) = 0 := by
  have hh := stat h p
  simp only [dL, dR, dM, gapLow, gapMid, gapHigh, hp, ite_true] at hh
  rcases ht with rfl|rfl <;> simp [swap_frac] at hh ⊢ <;> linarith

theorem single (ht : t = 0 ∨ t = 1) (h : (system m 1 1 b (by decide) hb).Best t x)
    (i : Fin m) (hi : i.val = 0) :
    1 / x i + (1 + (b + 4 * ((m : ℝ) - 1)) * t) / (x i - 1) = 0 := by
  have hh := left_stat ht h i (by omega)
  have he (j : Fin m) : force 1 t x i j =
      t / (x i - 1) + if j = i then -(t / (x i - 1)) else 0 := by
    rw [first_force ht i j (by omega)]
    by_cases hj : j = i
    · subst j; simp [hi]
    · rw [ite_eq_right hj, ite_eq_right (by omega : ¬ j.val < 1), add_zero]
  simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true, Nat.cast_one] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination hh

theorem double (ht : t = 0 ∨ t = 1) (h : (system m 2 3 b (by decide) hb).Best t x)
    (i j : Fin m) (hi : i.val < 2) (hj : j.val < 2) (hne : i ≠ j) :
    3 / x i + (1 + (b + 4 * ((m : ℝ) - 2)) * t) / (x i - 1) + 4 / (x i - x j) = 0 := by
  have hh := left_stat ht h i hi
  have he (v : Fin m) : force 2 t x i v = t / (x i - 1) +
      (if v = i then -(t / (x i - 1)) else 0) +
      (if v = j then 1 / (x i - x j) - t / (x i - 1) else 0) := by
    rw [first_force ht i v hi]
    by_cases h₁ : v = i
    · subst v; simp [hi, hne]
    by_cases h₂ : v = j
    · subst v; simp [hj, hne.symm]
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (by omega : ¬ v.val < 2), add_zero, add_zero]
  simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true, Nat.cast_ofNat] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination hh
end Niven
end
