/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.CommonPhysicalZeros
public import LeanPool.FixedTargetFourierLimits.IdentityAccumulation
public import LeanPool.FixedTargetFourierLimits.AnalyticComposition
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Tactic

/-! Local Analytic Identity for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Filter Set Polynomial
open scoped Topology LaurentPolynomial

namespace C153.LocalAnalyticIdentity
open C153.CommonPhysicalZeros C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH

private def angle (n : ℕ) : ℝ := 2 * Real.pi / ((n : ℝ) + 3)

private theorem angle_pos (n : ℕ) : 0 < angle n := by
  unfold angle
  positivity

private theorem angle_lt_pi (n : ℕ) : angle n < Real.pi := by
  have hp := Real.pi_pos
  have hn : 3 ≤ (n : ℝ) + 3 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  unfold angle
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 3)).2
  nlinarith

theorem rootZ_tendsto_one : Tendsto rootZ atTop (𝓝 (1 : ℂ)) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have ha : Tendsto angle atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun n : ℕ => (2 * Real.pi) / ((n : ℝ) + 3)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop hd
  have hc : Tendsto (fun n => ((angle n : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    exact (Complex.continuous_ofReal.tendsto 0).comp ha
  have hm : Tendsto (fun n => ((angle n : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (0 : ℂ)) := by
    simpa using hc.mul (tendsto_const_nhds (x := Complex.I))
  have he := Complex.continuous_exp.continuousAt.tendsto.comp hm
  change Tendsto (fun n : ℕ =>
    Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))
    atTop (𝓝 (1 : ℂ))
  simpa only [Function.comp_def, angle, Complex.exp_zero] using he

theorem rootZ_ne_one (n : ℕ) : rootZ n ≠ 1 := by
  have hs : 0 < Real.sin (angle n) :=
    Real.sin_pos_of_pos_of_lt_pi (angle_pos n) (angle_lt_pi n)
  have him0 : (rootZ n).im = Real.sin (angle n) := by
    simpa only [rootZ, angle] using Complex.exp_ofReal_mul_I_im (angle n)
  intro h
  have him := congrArg Complex.im h
  have him' : Real.sin (angle n) = 0 := by
    simpa only [him0, Complex.one_im] using him
  exact (ne_of_gt hs) him'

/-- The same physical nonzero Laurent limit polynomial from one normalized
subsequence vanishes identically after substitution of the exact noisy-shift
local logarithm on the right half-plane. This does not assert annular
continuation or the winding contradiction. -/
theorem noisyShift_local_analytic_identity {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (hD : 0 < D) (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(C153.LocalTargetLog.noisyShiftTarget D z)^k -
          (m j).endpoint z k‖ ≤ e j) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ φ : ℕ → ℕ,
        ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧ StrictMono φ ∧
        Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
          coeffVector (m (φ j))) atTop (𝓝 a) ∧
        EqOn (fun z : ℂ => C153.AnalyticComposition.finiteEvalComplex a z
          (C153.LocalTargetLog.noisyShiftBranch D z)) 0
          {z : ℂ | 0 < z.re} := by
  obtain ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, hzero⟩ :=
    noisyShift_common_physical_zeros hq D hD m e he he0 happrox
  refine ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, ?_⟩
  let U : Set ℂ := {z | 0 < z.re}
  let f : ℂ → ℂ := fun z => C153.AnalyticComposition.finiteEvalComplex a z
    (C153.LocalTargetLog.noisyShiftBranch D z)
  have hUnz : ∀ z ∈ U, z ≠ 0 := by
    intro z hz h0
    simp [U, h0] at hz
  have hbranch : AnalyticOnNhd ℂ (C153.LocalTargetLog.noisyShiftBranch D) U := by
    intro z hz
    exact (C153.LocalTargetLog.noisyShiftBranch_analyticOnNhd D) z
      (Or.inl hz)
  have hf : AnalyticOnNhd ℂ f U :=
    C153.AnalyticComposition.analyticOnNhd_finiteEvalComplex_comp a hUnz hbranch
  have hpre : IsPreconnected U := by
    exact (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hzero
  have hzseq : ∀ n, f (rootZ (n + N)) = 0 := by
    intro n
    have hz := hN (n + N) (Nat.le_add_left N n)
    rw [hF] at hz
    have hEval := C153.AnalyticComposition.polyOfCoords_eval_finiteEvalComplex_units
      a (rootUnit (n + N)) (rootEll D (n + N))
    rw [hEval] at hz
    exact hz
  have ht : Tendsto (fun n => rootZ (n + N)) atTop (𝓝 (1 : ℂ)) :=
    rootZ_tendsto_one.comp (tendsto_add_atTop_nat N)
  have hn : ∀ n, rootZ (n + N) ≠ 1 := fun n => rootZ_ne_one (n + N)
  exact C153.IdentityAccumulation.analytic_eq_zero_of_sequence hf hpre h1
    (fun n => rootZ (n + N)) ht hn hzseq


end C153.LocalAnalyticIdentity
