/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import TauCeti.Analysis.Convex.LogConcave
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

/-- For a nonnegative density, log-concavity agrees with the Tau Ceti predicate. -/
theorem isLogConcave_iff_ofReal {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    IsLogConcave f ↔ TauCeti.LogConcave (ENNReal.ofReal ∘ f) := by
  have convert (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ENNReal.ofReal (f x) ^ a * ENNReal.ofReal (f y) ^ b ≤ ENNReal.ofReal (f (a * x + b * y)) ↔
      f x ^ a * f y ^ b ≤ f (a * x + b * y) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hf x) ha, ENNReal.ofReal_rpow_of_nonneg (hf y) hb,
      ← ENNReal.ofReal_mul (rpow_nonneg (hf x) a), ENNReal.ofReal_le_ofReal_iff (hf _)]
  rw [TauCeti.logConcave_def]
  refine ⟨fun h x y a b ha hb hab => (convert x y a b ha hb).2 (h.le x y a b ha hb hab), ?_⟩
  exact fun h => ⟨hf, fun x y a b ha hb hab => (convert x y a b ha hb).1 (h ha hb hab)⟩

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

lemma IsLogConcave.reflect {f : ℝ → ℝ} (hf : IsLogConcave f) : IsLogConcave fun x => f (-x) := by
  apply (isLogConcave_iff_ofReal fun x => hf.nonneg (-x)).2
  simpa only [Function.comp_def, LinearMap.coe_toAffineMap, LinearMap.neg_apply,
    LinearMap.id_apply] using
    ((isLogConcave_iff_ofReal hf.nonneg).1 hf).comp_affineMap
      (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap

lemma IsLogConcave.shift {f : ℝ → ℝ} (hf : IsLogConcave f) (m : ℝ) :
    IsLogConcave fun x => f (x + m) where
  nonneg x := hf.nonneg _
  le x y a b ha hb h := by
    have := hf.le (x + m) (y + m) a b ha hb h
    rwa [show a * (x + m) + b * (y + m) = a * x + b * y + m by linear_combination m * h] at this

lemma IsLogConcave.trunc {f : ℝ → ℝ} (hf : IsLogConcave f) (c d : ℝ) :
    IsLogConcave ((Icc c d).indicator f) := by
  apply (isLogConcave_iff_ofReal (indicator_nonneg fun x _ => hf.nonneg x)).2
  have h := ((isLogConcave_iff_ofReal hf.nonneg).1 hf).mul ((convex_Icc c d).logConcave_indicator 1)
  convert h using 1
  funext x
  by_cases hx : x ∈ Icc c d <;> simp [hx]

lemma IsLogConcave.scale {f : ℝ → ℝ} (hf : IsLogConcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogConcave fun x => c * f x := by
  apply (isLogConcave_iff_ofReal fun x => mul_nonneg hc (hf.nonneg x)).2
  simpa only [Pi.mul_def, Function.comp_def, ENNReal.ofReal_mul hc] using
    (TauCeti.logConcave_const (E := ℝ) (ENNReal.ofReal c)).mul
      ((isLogConcave_iff_ofReal hf.nonneg).1 hf)

end LogConcaveMoments
