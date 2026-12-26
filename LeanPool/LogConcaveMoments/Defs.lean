/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Defs -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real Set

/-- A nonnegative function on the line is log-concave if
`f x ^ a * f y ^ b ≤ f (a x + b y)` for all `a, b ≥ 0` with `a + b = 1`. -/
structure IsLogConcave (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → f x ^ a * f y ^ b ≤ f (a * x + b * y)

lemma rpow_split {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    u ^ a * u ^ b = u := by
  rw [← rpow_add_of_nonneg hu ha hb, h, rpow_one]

lemma IsLogConcave.swap {f : ℝ → ℝ} (hf : IsLogConcave f) {P Q d : ℝ} (hd : 0 ≤ d)
    (h : P + d ≤ Q) (hPQ : P < Q) : f P * f Q ≤ f (P + d) * f (Q - d) := by
  have hq : 0 < Q - P := by linarith
  set t := d / (Q - P) with ht
  have t0 : 0 ≤ t := div_nonneg hd hq.le
  have t1 : 0 ≤ 1 - t := by
    rw [sub_nonneg, ht, div_le_one hq]; linarith
  have td : t * (Q - P) = d := by rw [ht]; field_simp
  have h1 := hf.le P Q (1 - t) t t1 t0 (by ring)
  have h2 := hf.le P Q t (1 - t) t0 t1 (by ring)
  rw [show (1 - t) * P + t * Q = P + d by linarith] at h1
  rw [show t * P + (1 - t) * Q = Q - d by linarith] at h2
  calc f P * f Q = (f P ^ (1 - t) * f P ^ t) * (f Q ^ t * f Q ^ (1 - t)) := by
        rw [rpow_split (hf.nonneg P) t1 t0 (by ring), rpow_split (hf.nonneg Q) t0 t1 (by ring)]
    _ = (f P ^ (1 - t) * f Q ^ t) * (f P ^ t * f Q ^ (1 - t)) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (rpow_nonneg (hf.nonneg _) _)
        (rpow_nonneg (hf.nonneg _) _)) (hf.nonneg _)

lemma IsLogConcave.reflect {f : ℝ → ℝ} (hf : IsLogConcave f) : IsLogConcave fun x => f (-x) where
  nonneg x := hf.nonneg _
  le x y a b ha hb h := by
    have := hf.le (-x) (-y) a b ha hb h
    rwa [show a * -x + b * -y = -(a * x + b * y) by ring] at this

lemma IsLogConcave.shift {f : ℝ → ℝ} (hf : IsLogConcave f) (m : ℝ) :
    IsLogConcave fun x => f (x + m) where
  nonneg x := hf.nonneg _
  le x y a b ha hb h := by
    have := hf.le (x + m) (y + m) a b ha hb h
    rwa [show a * (x + m) + b * (y + m) = a * x + b * y + m by linear_combination m * h] at this

lemma IsLogConcave.trunc {f : ℝ → ℝ} (hf : IsLogConcave f) (c d : ℝ) :
    IsLogConcave ((Icc c d).indicator f) where
  nonneg x := indicator_nonneg (fun x _ => hf.nonneg x) x
  le x y a b ha hb h := by
    have hn : 0 ≤ (Icc c d).indicator f (a * x + b * y)
        := indicator_nonneg (fun x _ => hf.nonneg x) _
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb'
    · have : a = 1 := by linarith
      subst this; simp
    by_cases hx : x ∈ Icc c d
    · by_cases hy : y ∈ Icc c d
      · have hz : a * x + b * y ∈ Icc c d := by
          have := (convex_Icc c d) hx hy ha hb h
          simpa using this
        rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
        exact hf.le x y a b ha hb h
      · rw [indicator_of_notMem hy, zero_rpow hb'.ne', mul_zero]; exact hn
    · rw [indicator_of_notMem hx, zero_rpow ha'.ne', zero_mul]; exact hn

lemma IsLogConcave.scale {f : ℝ → ℝ} (hf : IsLogConcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogConcave fun x => c * f x where
  nonneg x := mul_nonneg hc (hf.nonneg _)
  le x y a b ha hb h := by
    rw [mul_rpow hc (hf.nonneg _), mul_rpow hc (hf.nonneg _)]
    calc _ = (c ^ a * c ^ b) * (f x ^ a * f y ^ b) := by ring
      _ ≤ _ := by
        rw [rpow_split hc ha hb h]
        exact mul_le_mul_of_nonneg_left (hf.le x y a b ha hb h) hc

end LogConcaveMoments
