/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalHardAperture
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalSpectrumSoftPressure

/-! The hard endpoint for the true bounded aperture-window Gram. Its finite R
nonnegative action is summable, and grows no faster than const * R^(d+1).
Not a large-R limit or a physical count-process identity. -/
public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise
namespace C181Broader

private theorem hard_charge_le {T x : ℝ} (t0 : 0 ≤ T) (x0 : 0 ≤ x)
    (gap : Real.exp (-T) ≤ 1 - x) :
    0 ≤ -Real.log (1-x) ∧ -Real.log (1-x) ≤ 2 * (1 + T) * x := by
  have g : 0 < 1-x := (Real.exp_pos _).trans_le gap
  refine ⟨neg_nonneg.mpr (Real.log_nonpos g.le (sub_le_self _ x0)), ?_⟩
  by_cases sm : x ≤ 1 / 2
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr g)
    rw [Real.log_inv] at hi
    have h : (1-x)⁻¹ - 1 = x / (1-x) := by field_simp; ring
    have q : x / (1-x) ≤ 2 * x := by
      rw [div_le_iff₀ g]
      nlinarith only [mul_nonneg x0 (sub_nonneg.mpr sm)]
    nlinarith only [hi, h, q, mul_nonneg t0 x0]
  · have h := Real.log_le_log (Real.exp_pos _) gap
    rw [Real.log_exp] at h
    have w : 0 ≤ T * (2 * x-1) := mul_nonneg t0 (by linarith only [lt_of_not_ge sm])
    nlinarith only [w, h, x0]

/-- Construct the actual eigenbasis, with explicit distance of every eigenvalue
from 1, summability of the **undiscounted** log charges, and an R^(d+1) upper
action bound with the true angular-frequency phase-volume factor. -/
theorem eq10Synthesis_dilated_spectrum_hard {d : ℕ} (hd : 0 < d)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let beta := volume.real A * volume.real F / (2 * Real.pi)^d
    let C := eq10EscapeRate M L
    ∃ (I : Type) (b : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (eq10CycleBand F)))) (x : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (x i : ℂ) • b i) ∧
      (∀ i, 0 ≤ x i ∧ Real.exp (-C * R) ≤ 1-x i) ∧
      Summable x ∧ (∑' i, x i) ≤ beta * R^d ∧
      Summable (fun i => -Real.log (1-x i)) ∧
      0 ≤ (∑' i, -Real.log (1-x i)) ∧
      (∑' i, -Real.log (1-x i)) ≤ (2 * (1 + C) * beta) * R^(d + 1) := by
  classical
  let C := eq10EscapeRate M L
  have C0 : 0 ≤ C := by
    dsimp [C, eq10EscapeRate]
    exact mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have R0 := zero_le_one.trans hR
  have T0 := mul_nonneg C0 R0
  have bounds (y : PhysicalSpace d) (hy : y ∈ R • A) : ‖y‖ ≤ L * R := by
    rcases hy with ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg R0, mul_comm L R]
    exact mul_le_mul_of_nonneg_left (hA x hx) R0
  obtain ⟨I, b, x, he, hn, hx, hs, htr, -⟩ := eq10Synthesis_dilated_spectrum_soft R0 hF hH
  have gap (i : I) : Real.exp (-C * R) ≤ 1-x i := by
    have q := eq10Synthesis_exponential_defect hd hM hL hR hF hH hP bounds (b i)
    simpa only [b.orthonormal.norm_eq_one, one_pow, mul_one, hn] using q
  have scalar (i : I) : 0 ≤ -Real.log (1-x i) ∧ -Real.log (1-x i) ≤ (2 * (1 + C * R)) * x i :=
    hard_charge_le T0 (hx i).1 (by simpa only [neg_mul] using gap i)
  have hc := hs.mul_left (2 * (1 + C * R))
  have hsum : Summable (fun i => -Real.log (1-x i)) := hc.of_norm_bounded
    (fun i => by rw [Real.norm_of_nonneg (scalar i).1]; exact (scalar i).2)
  refine ⟨I, b, x, he, fun i => ⟨(hx i).1, gap i⟩, hs, htr, hsum, tsum_nonneg (fun i => (scalar
    i).1), ?_⟩
  let beta := volume.real A * volume.real F / (2 * Real.pi)^d
  have beta0 : 0 ≤ beta := by dsimp [beta]; positivity
  have cost : (2 * (1 + C * R)) ≤ 2 * (1 + C) * R := by linarith only [hR]
  calc
    _ ≤ ∑' i, (2 * (1 + C * R)) * x i := hsum.tsum_le_tsum (fun i => (scalar i).2) hc
    _ = (2 * (1 + C * R)) * ∑' i, x i := tsum_mul_left
    _ ≤ (2 * (1 + C * R)) * (beta * R^d) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ ≤ (2 * (1 + C) * R) * (beta * R^d) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = _ := by rw [pow_succ]; ring

end C181Broader
