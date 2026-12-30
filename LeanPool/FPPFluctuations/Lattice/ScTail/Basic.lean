/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# An initial admissible tail parameter

Classical concentration and the nonrandom error in `scales.tex`, equation
`basic`, give a threshold dominated by the length-one term of the envelope.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem scTailAt_mono (P : Measure (Config 1)) (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) {s : ℕ}
    (hs : 1 ≤ s) {a a' : ℝ} (ha : 0 < a) (haa' : a ≤ a') (h : ScTailAt P μ ρ s a) :
    ScTailAt P μ ρ s a' := by
  intro y hy x hx
  have hx₀ := zero_lt_one.trans_le hx
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hB := envelopeB_mono_amplitude μ hρ (mul_pos ha hx₀)
    (mul_le_mul_of_nonneg_right haa' hx₀.le) hs' ((y : ℝ) / s)
  exact (measure_mono fun _ hω => hB.trans_lt hω).trans (h y hy x hx)

open CurvatureVariance.Infra.FPP

private theorem scTail_norm_point_vtx_le (s : ℕ) (y : ℤ)
    (hy : |(y : ℝ)| ≤ 2 * s) : ‖point (vtx s y)‖ ≤ 3 * s := by
  have hsq : ‖point (vtx s y)‖ ^ 2 = (s : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [vtx, transversePoint, Real.norm_eq_abs, sq_abs]
  have hysq : (y : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by
    rw [← sq_abs (y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  nlinarith only [hsq, hysq, hs, norm_nonneg (point (vtx s y))]

private theorem scTail_log_one_le {s : ℝ} (hs : 1 ≤ s) : 1 ≤ Real.log (2 + s) := by
  have hratio : 1 ≤ 2 * (1 + s) / (1 + s + 2) :=
    (le_div_iff₀ (by linarith)).2 (by linarith)
  simpa only [show 1 + (1 + s) = 2 + s by ring] using
    hratio.trans (Real.le_log_one_add_of_nonneg (show 0 ≤ 1 + s by linarith))

private theorem scTail_amplitude_sq (C ρ s x : ℝ) (hs : 0 < s) (hlog : 0 ≤ Real.log (2 + s)) :
    (C * s ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s)) * x) ^ 2 * s ^ ρ =
      C ^ 2 * (Real.sqrt s * Real.log (2 + s) * x ^ 2) := by
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog]
  have hp : (s ^ ((1 : ℝ) / 4 - ρ / 2)) ^ 2 * s ^ ρ = Real.sqrt s := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs, Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [← hp]
  ring

private theorem scTail_basic_threshold {s r x A D : ℝ}
    (hs : 1 ≤ s) (hr₀ : 0 ≤ r) (hr : r ≤ 3 * s) (hx : 1 ≤ x)
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    A * (Real.sqrt (r * x) + x) + D * Real.sqrt r * Real.log (2 + r) ≤
      (3 * A + 4 * D) * (Real.sqrt s * Real.log (2 + s) * x ^ 2) := by
  have hs₀ := zero_le_one.trans hs
  have hx₀ := zero_le_one.trans hx
  have hl := scTail_log_one_le hs
  have hroot : 1 ≤ Real.sqrt s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
  have hlog : Real.log (2 + r) ≤ 2 * Real.log (2 + s) := by
    calc
      _ ≤ Real.log ((2 + s) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith only [hr, hs, sq_nonneg s])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hrroot : Real.sqrt r ≤ 2 * Real.sqrt s := by
    calc
      _ ≤ Real.sqrt (4 * s) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  let b := Real.sqrt s * Real.log (2 + s) * x ^ 2
  have hxx : x ≤ x ^ 2 := by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]
  have hsxb : Real.sqrt s * x ≤ b := by
    dsimp [b]
    exact mul_le_mul (le_mul_of_one_le_right (Real.sqrt_nonneg _) hl) hxx hx₀ (by positivity)
  have hxb : x ≤ b := (le_mul_of_one_le_left hx₀ hroot).trans hsxb
  have hconc : Real.sqrt (r * x) ≤ 2 * b := by
    rw [Real.sqrt_mul hr₀]
    have hrootx : Real.sqrt x ≤ x :=
      Real.sqrt_le_iff.mpr ⟨hx₀, hxx⟩
    calc
      _ ≤ (2 * Real.sqrt s) * x :=
        mul_le_mul hrroot hrootx (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (Real.sqrt s * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsxb (by norm_num)
  have hmean : Real.sqrt r * Real.log (2 + r) ≤ 4 * b := by
    calc
      _ ≤ (2 * Real.sqrt s) * (2 * Real.log (2 + s)) :=
        mul_le_mul hrroot hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = 4 * (Real.sqrt s * Real.log (2 + s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) (hx.trans hxx)) (by norm_num)
  calc
    _ ≤ A * (2 * b + b) + D * (4 * b) := by
      rw [mul_assoc D]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hconc hxb) hA)
        (mul_le_mul_of_nonneg_left hmean hD)
    _ = _ := by ring

/-- The trial holds with the classical upper bound on the amplitude (`scales.tex`, line 201). -/
theorem exists_scTailAt_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s →
      ScTailAt P μ ρ s (C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s))) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨D, hD, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨c, _, hc, _, hB⟩ := envelopeB_bounds μ hρ hρ'.le
  let C := max 1 ((3 * A + 4 * D) / c)
  have hC : 1 ≤ C := le_max_left _ _
  have hcoeff : 3 * A + 4 * D ≤ c * C ^ 2 := by
    have h := (div_le_iff₀ hc).1 (le_max_right 1 ((3 * A + 4 * D) / c))
    have hsq : C ≤ C ^ 2 := by nlinarith only [hC, sq_nonneg (C - 1)]
    change 3 * A + 4 * D ≤ C * c at h
    exact h.trans ((mul_comm C c).le.trans (mul_le_mul_of_nonneg_left hsq hc.le))
  refine ⟨C, hC, fun s hs y hy x hx => ?_⟩
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs'
  have hv : (0 : Vertex 1) ≠ vtx s y := by
    intro he
    have hz : (0 : ℤ) = s := congrArg Prod.fst he
    have hz' : s = 0 := by exact_mod_cast hz.symm
    omega
  let r := ‖point (vtx s y) - point (0 : Vertex 1)‖
  let m := ∫ ω, (passageTime ω 0 (vtx s y) : ℝ) ∂P
  let t := (y : ℝ) / s
  let g := (s : ℝ) * slopeCost μ t
  let z := C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s)) * x
  have hlog := scTail_log_one_le hs'
  have hz : 1 ≤ z := by
    have hroot : 1 ≤ Real.sqrt (Real.log (2 + s)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hs' (by linarith))) hroot) hx
  have ht : |t| ≤ 4 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hs₀]
    exact (div_le_iff₀ hs₀).2 (by linarith only [hy, hs'])
  have hscale := (hB t ht z s hz hs').1
  have hthreshold : A * (Real.sqrt (r * x) + x) + D * Real.sqrt r * Real.log (2 + r) ≤
      envelopeB μ ρ z s t := by
    have hr : r ≤ 3 * s := by
      simpa only [r, point_zero, sub_zero] using scTail_norm_point_vtx_le s y hy
    refine (scTail_basic_threshold hs' (norm_nonneg _) hr hx hA.le hD.le).trans ?_
    have hlog₀ := zero_le_one.trans hlog
    have hzsq : z ^ 2 * (s : ℝ) ^ ρ =
        C ^ 2 * (Real.sqrt s * Real.log (2 + s) * x ^ 2) :=
      scTail_amplitude_sq C ρ s x hs₀ hlog₀
    rw [mul_assoc, hzsq, ← mul_assoc] at hscale
    exact (mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlog₀) (sq_nonneg _))).trans hscale
  have hcenter : μ.val (point (vtx s y) - point 0) = g := by
    rw [point_zero, sub_zero, norm_point_vtx_eq_mul_slopeCost μ s hs y]
  obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ 0 (vtx s y) hv
  change μ.val (point (vtx s y) - point 0) ≤ m at hlo
  change m ≤ μ.val (point (vtx s y) - point 0) + D * Real.sqrt r * Real.log (2 + r) at hhi
  rw [hcenter] at hlo hhi
  have hbias : |m - g| ≤ D * Real.sqrt r * Real.log (2 + r) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact sub_le_iff_le_add'.2 hhi
  refine (measure_mono ?_).trans (hconc P hP 0 (vtx s y) hv x hx)
  intro ω hω
  change envelopeB μ ρ z s t < |(passageTime ω 0 (vtx s y) : ℝ) - g| at hω
  change A * (Real.sqrt (r * x) + x) < |(passageTime ω 0 (vtx s y) : ℝ) - m|
  have htri := abs_sub_le (passageTime ω 0 (vtx s y) : ℝ) m g
  linarith only [hthreshold.trans_lt hω, hbias, htri]

end FPPLattice
