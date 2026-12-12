/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeTupleMomentRawError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq14 Native Tuple Moment Normalized -/

public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace C181Broader

/-- Eq. (13) at one genuine R: strict survival count of the half-threshold
occupation family, divided by the original physical R^d. -/
@[expose] def eq14NativeFiniteProfile {I : Type*} (ell : I → ℝ) (H : Finset I)
    (d : ℕ) (R t : ℝ) : ℝ :=
  (eq14NativeStrictLevelCount (fun i : ↥H => -Real.log (1 - ell i.val) / R) t : ℝ) / R^d

/-- Exact conversion of the raw layer volume to Eq. (47)'s normalized
profile moment. The same R is applied to each Cartesian factor. -/
theorem eq14_native_profile_moment_normalization {I : Type*} (ell : I → ℝ) (H : Finset I)
    (d n : ℕ) (R C : ℝ) (hR : 0 < R) :
    let a (i : ↥H) : ℝ := -Real.log (1 - ell i.val) / R
    (∫ t in Ioc (0 : ℝ) C, (eq14NativeFiniteProfile ell H d R t)^(n + 1)) =
      (R * ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1)) / R^((n + 1) * d +
        1) := by
  intro a
  let U : ℝ := ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1)
  simp_rw [eq14NativeFiniteProfile, div_pow]
  rw [integral_div, ← pow_mul, Nat.mul_comm d (n + 1)]
  change U / R^((n + 1) * d) = (R * U) / R^((n + 1) * d + 1)
  apply (div_eq_div_iff (pow_ne_zero _ hR.ne') (pow_ne_zero _ hR.ne')).2
  rw [pow_succ R ((n + 1) * d)]
  ring

/-- Quantitative normalized finite-moment estimate, with exact original
volume dim scaling and the familiar O(1/R) bound (n fixed). The trace
constant is any genuine upper bound ν for the same factor, not an
assumption about its limiting profile. -/
theorem eq14_native_profile_moment_error {I : Type*} (ell : I → ℝ) (H : Finset I)
    (d n : ℕ) (R C ν : ℝ) (hR : 0 < R)
    (h0 : ∀ i, 0 ≤ ell i) (hg : ∀ i, Real.exp (-C * R) ≤ 1 - ell i) (hs : Summable ell)
    (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i)
    (hCard : (H.card : ℝ) ≤ 2 * ∑' i, ell i)
    (hTrace : (∑' i, ell i) ≤ ν * R ^ d) :
    let hard := ∑' p : Fin (n + 1) → I, -Real.log (1 - ∏ j, ell (p j))
    |hard / R^((n + 1) * d + 1) - ∫ t in Ioc (0 : ℝ) C, (eq14NativeFiniteProfile ell H d R t)^(n
      + 1)| ≤
      ((2 * ν)^(n + 1) * Real.log (n + 1) + 2 * ν^(n + 1)) / R := by
  intro hard
  let a (i : ↥H) : ℝ := -Real.log (1 - ell i.val) / R
  let Z : ℝ := R * ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1)
  let B : ℝ := (2 * ν)^(n + 1) * Real.log (n + 1) + 2 * ν^(n + 1)
  have hLog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left
    (Nat.cast_nonneg
    n))
  have hTracePow : (∑' i, ell i)^(n + 1) ≤ ν^(n + 1) * R^((n + 1) * d) := by
    calc
      _ ≤ (ν * R^d)^(n + 1) := pow_le_pow_left₀ (tsum_nonneg h0) hTrace _
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d (n + 1)]
  have hCardPow : (H.card : ℝ)^(n + 1) ≤ (2 * ν)^(n + 1) * R^((n + 1) * d) := by
    have hb : (H.card : ℝ) ≤ (2 * ν) * R^d :=
      hCard.trans ((mul_le_mul_of_nonneg_left hTrace (by positivity : (0 : ℝ) ≤ 2)).trans_eq
        (mul_assoc 2 ν (R^d)).symm)
    calc
      _ ≤ ((2 * ν) * R^d)^(n + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hb _
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d (n + 1)]
  have hν : 0 ≤ ν := nonneg_of_mul_nonneg_left
    ((tsum_nonneg h0).trans hTrace) (pow_pos hR _)
  have hB₁ : (H.card : ℝ)^(n + 1) * Real.log (n + 1) ≤ B * R^((n + 1) * d) := by
    have hp := mul_le_mul_of_nonneg_right hCardPow hLog0
    have haux : 0 ≤ (2 * ν^(n + 1)) * R^((n + 1) * d) := by positivity
    dsimp only [B]
    nlinarith only [hp, haux]
  have hB₂ : 2 * (∑' i, ell i)^(n + 1) ≤ B * R^((n + 1) * d) := by
    have hp := mul_le_mul_of_nonneg_left hTracePow (by positivity : (0 : ℝ) ≤ 2)
    have haux : 0 ≤ ((2 * ν)^(n + 1) * Real.log (n + 1)) * R^((n + 1) * d) := by positivity
    dsimp only [B]
    nlinarith only [hp, haux]
  have hRaw : -((H.card : ℝ)^(n + 1) * Real.log (n + 1)) ≤ hard - Z ∧
      hard - Z ≤ 2 * (∑' i, ell i)^(n + 1) :=
    eq14_native_tuple_moment_raw_bounds ell H n R C hR h0 hg hs hH
  have hb : |hard-Z| ≤ B * R^((n + 1) * d) :=
    abs_le.2 ⟨(neg_le_neg hB₁).trans hRaw.1, hRaw.2.trans hB₂⟩
  have hN : (∫ t in Ioc (0 : ℝ) C, (eq14NativeFiniteProfile ell H d R t)^(n + 1)) =
      Z / R^((n + 1) * d + 1) :=
    eq14_native_profile_moment_normalization ell H d n R C hR
  have hS : (B / R) * R^((n + 1) * d + 1) = B * R^((n + 1) * d) := by
    rw [pow_succ R ((n + 1) * d), mul_left_comm, div_mul_cancel₀ _ hR.ne']
    exact mul_comm _ _
  change |hard / R^((n + 1) * d + 1) - _| ≤ B / R
  rw [hN, ← sub_div, abs_div, abs_of_pos (pow_pos hR _)]
  apply (div_le_iff₀ (pow_pos hR _)).2
  rwa [hS]

end C181Broader
