/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeSpatialSoftProduct
import all LeanPool.FermiWindowDepletion.C181Broader.Eq15ChosenAtomLogPayment
import Mathlib.Tactic.Linarith

/-! # Eq15 Finite Native Soft Action -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- At original negative-field value w, use the true Bernoulli defect:
the scalar cost differs from min(w,-log(1-l)) by at most log 2, in the
direction needed for both exact count probabilities and pressure. -/
theorem eq15_soft_mode_clip {w l : ℝ} (hw : 0 ≤ w) (hl₀ : 0 ≤ l) (hl₁ : l < 1) :
    let f := -Real.log (1-(1-Real.exp (-w)) * l)
    let a := -Real.log (1-l)
    0 ≤ f ∧ f ≤ min w a ∧ min w a - Real.log 2 ≤ f := by
  intro f a
  let z := Real.exp (-w)
  let q := 1-l
  let v := 1-(1-z) * l
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hq : 0 < q := sub_pos.mpr hl₁
  have hvq : q ≤ v := by dsimp [q, v]; linarith only [mul_nonneg hz.le hl₀]
  have hvz : z ≤ v := by
    have h := mul_nonneg (sub_nonneg.mpr hz₁) hq.le
    dsimp [v, q] at *
    nlinarith only [h]
  have hv : 0 < v := hq.trans_le hvq
  have hv₁ : v ≤ 1 := by dsimp [v]; exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hz₁) hl₀)
  have hMax : max z q ≤ v := max_le hvz hvq
  have hMax₂ : v ≤ 2 * max z q := by
    have hSum : v ≤ q + z := by
      dsimp only [v, q]
      have hlz := mul_le_mul_of_nonneg_left hl₁.le hz.le
      nlinarith only [hlz]
    linarith only [hSum, le_max_left z q, le_max_right z q]
  have hEq : Real.exp (-min w a) = max z q := by
    have hqa : Real.exp (-a) = q := by
      change Real.exp (-(-Real.log q)) = q
      rw [neg_neg, Real.exp_log hq]
    by_cases h : w ≤ a
    · have hh := Real.exp_le_exp.mpr (neg_le_neg h)
      rw [hqa] at hh
      rw [min_eq_left h, max_eq_left hh]
    · have h' := le_of_not_ge h
      have hh := Real.exp_le_exp.mpr (neg_le_neg h')
      rw [hqa] at hh
      rw [min_eq_right h', max_eq_right hh, hqa]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hv.le hv₁), ?_, ?_⟩
  · rw [← hEq] at hMax
    have hh := Real.log_le_log (Real.exp_pos _) hMax
    rw [Real.log_exp] at hh
    linarith only [hh]
  · rw [← hEq] at hMax₂
    have hh := Real.log_le_log hv hMax₂
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hh
    change _ ≤ -Real.log v
    linarith only [hh]

/-- Summing true soft mode actions costs at most log 2 per retained high
mode below the minimum-depth sum and at most twice the original trace
above it. The low-mode summability is from the same native occupations. -/
theorem eq15_finite_native_soft_action {I : Type*} (ell : I → ℝ)
    (hSum : Summable ell) (h₀ : ∀ i, 0 ≤ ell i) (h₁ : ∀ i, ell i < 1)
    (H : Finset I) (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) {w : ℝ} (hw : 0 ≤ w)
    (hAction : Summable (fun i => -Real.log (1 - (1 - Real.exp (-w)) * ell i))) :
    let f := fun i => -Real.log (1-(1-Real.exp (-w)) * ell i)
    let a := fun i => -Real.log (1-ell i)
    (∑ i ∈ H, min w (a i)) - (H.card : ℝ) * Real.log 2 ≤ ∑' i, f i ∧
      (∑' i, f i) ≤ (∑ i ∈ H, min w (a i)) + 2 * (∑' i, ell i) := by
  classical
  intro f a
  have hEach (i : I) := eq15_soft_mode_clip hw (h₀ i) (h₁ i)
  have hLo : (∑ i ∈ H, (min w (a i) - Real.log 2)) ≤ ∑ i ∈ H, f i :=
    Finset.sum_le_sum (fun i _ => (hEach i).2.2)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hLo
  refine ⟨hLo.trans (hAction.sum_le_tsum H (fun i _ => (hEach i).1)), ?_⟩
  let g (i : I) := if i ∈ H then min w (a i) else 0
  have hg : Summable g := summable_of_ne_finset_zero (s:=H) (fun i h => ite_eq_right h)
  have hBoth (i : I) : f i ≤ g i + 2 * ell i := by
    by_cases hi : i ∈ H
    · rw [show g i = min w (a i) from ite_eq_left hi]
      exact (hEach i).2.1.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (h₀ i)))
    · rw [show g i = 0 from ite_eq_right hi, zero_add]
      exact ((hEach i).2.1.trans (min_le_right _ _)).trans
        (low_failure_payment (h₀ i) (le_of_not_ge (fun h => hi ((hH i).2 h))))
  have hG : (∑' i, g i) = ∑ i ∈ H, min w (a i) :=
    (tsum_eq_sum (s:=H) (fun i h => ite_eq_right h)).trans
      (Finset.sum_congr rfl (fun i hi => ite_eq_left hi))
  calc
    _ ≤ ∑' i, (g i + 2 * ell i) := hAction.tsum_le_tsum hBoth (hg.add (hSum.mul_left 2))
    _ = _ := by rw [hg.tsum_add (hSum.mul_left 2), hG, tsum_mul_left]

end C181Broader
