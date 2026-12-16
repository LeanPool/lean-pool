/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval

/-!
# Helpers for `metric_lowerDeficit_prob`: the elementary parts

* `seminorm_toPlane_le`: a norm on the plane is at most `μ_max` times the `ℓ¹` length of a lattice
point;
* `measure_passageTime_lt_translate`: translation invariance of the law of `T(x, y)`;
* `latticeBox`: the lattice points of a box, with the count `(2 r + 1)²` (`card_latticeBox_le`);
* `tendsto_pow_mul_exp_rpow`: a polynomial times `exp (-c n^α)` tends to `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MetricLowerDeficitProbAux

/-- The difference of two lattice points in the plane. -/
theorem toPlane_sub (x y : ℤ × ℤ) : toPlane y - toPlane x = toPlane (y - x) := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A seminorm on the plane is at most `(μ e₁ + μ e₂)` times the `ℓ¹` length of a lattice point. -/
theorem seminorm_toPlane_le (μ : Seminorm ℝ Plane) (z : ℤ × ℤ) :
    μ (toPlane z) ≤
      (μ (toPlane (1, 0)) + μ (toPlane (0, 1))) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
  have hz : toPlane z = (z.1 : ℝ) • toPlane (1, 0) + (z.2 : ℝ) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have h0 : 0 ≤ μ (toPlane (1, 0)) := apply_nonneg μ _
  have h1 : 0 ≤ μ (toPlane (0, 1)) := apply_nonneg μ _
  have habs1 : ((z.1.natAbs : ℕ) : ℝ) = |(z.1 : ℝ)| := by simp [Nat.cast_natAbs]
  have habs2 : ((z.2.natAbs : ℕ) : ℝ) = |(z.2 : ℝ)| := by simp [Nat.cast_natAbs]
  calc μ (toPlane z)
      ≤ μ ((z.1 : ℝ) • toPlane (1, 0)) + μ ((z.2 : ℝ) • toPlane (0, 1)) := by
        rw [hz]; exact map_add_le_add μ _ _
    _ = |(z.1 : ℝ)| * μ (toPlane (1, 0)) + |(z.2 : ℝ)| * μ (toPlane (0, 1)) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by
        push_cast
        rw [habs1, habs2]
        nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]

/-- Translation invariance: the lower tail of `T(x, y)` is that of `T(0, y - x)`. -/
theorem measure_passageTime_lt_translate {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (x y : ℤ × ℤ) (c : ℝ) :
    P {ω | (passageTime ω x y : ℝ) < c} = P {ω | (passageTime ω 0 (y - x) : ℝ) < c} := by
  have h := (Bridge.measurePreserving_edgeShift x hPF).measure_preimage_equiv
    {ω : Config | (passageTime ω 0 (y - x) : ℝ) < c}
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_preimage, Bridge.compEquiv_edgeShift_apply,
    Bridge.passageTime_comp_edgeShift, zero_add, sub_add_cancel]

/-- The lattice points `x` with `|x_i - a_i| ≤ r` for `i = 0, 1`. -/
noncomputable def latticeBox (a : Plane) (r : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌈a 0 - r⌉ ⌊a 0 + r⌋ ×ˢ Finset.Icc ⌈a 1 - r⌉ ⌊a 1 + r⌋

theorem mem_latticeBox {a : Plane} {r : ℝ} {x : ℤ × ℤ} :
    x ∈ latticeBox a r ↔ ∀ i : Fin 2, |toPlane x i - a i| ≤ r := by
  have h : ∀ (u : ℤ) (b : ℝ), (⌈b - r⌉ ≤ u ∧ u ≤ ⌊b + r⌋) ↔ |(u : ℝ) - b| ≤ r := by
    intro u b
    rw [Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold latticeBox
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, h, h, Fin.forall_fin_two]
  simp [toPlane]

theorem card_latticeBox_le (a : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (((latticeBox a r).card : ℕ) : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ b : ℝ, (((Finset.Icc ⌈b - r⌉ ⌊b + r⌋).card : ℕ) : ℝ) ≤ 2 * r + 1 := by
    intro b
    rw [Int.card_Icc]
    have hc := Int.ceil_lt_add_one (b - r)
    have hf := Int.floor_le (b + r)
    rcases le_or_gt 0 (⌊b + r⌋ + 1 - ⌈b - r⌉) with h | h
    · have : (((⌊b + r⌋ + 1 - ⌈b - r⌉).toNat : ℕ) : ℝ) = ((⌊b + r⌋ + 1 - ⌈b - r⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
      rw [this]
      push_cast
      have := Int.le_ceil (b - r)
      linarith
    · rw [Int.toNat_of_nonpos h.le]
      simp
      linarith
  unfold latticeBox
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (h1 _) (h1 _) (Nat.cast_nonneg _) (by linarith)

/-- A power of `n` times `exp (-(c n^α))` tends to `0`. -/
theorem tendsto_pow_mul_exp_rpow (N : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ N * Real.exp (-(c * (n : ℝ) ^ α))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N : ℝ) / α) c hc).comp
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hα.ne', Real.rpow_natCast]
  congr 2
  ring

end AhlbergHoffman.Strict.Improvement.MetricLowerDeficitProbAux
