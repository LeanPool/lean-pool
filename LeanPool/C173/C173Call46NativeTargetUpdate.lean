/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeTargetGrid
public import LeanPool.C173.C173Call37NativeJoinCandidate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The native grid update is target Euler plus the actual reference-force defect -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Finset
open scoped NNReal BigOperators

namespace C173.Call46
open Call33 (deltaForce mixedStoppedHeight)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The exact local error of freezing only the original harmonic force.
The integral comes from the same native path, including after a stop. -/
def referenceEulerDefect (path : GibbsQuarticPath P K₀ 0 0 T)
    (t : ℕ → ℝ≥0) (j : ℕ) (w : Ω) (i : ι) : ℝ :=
  ((t (j+1)-t j : ℝ≥0) : ℝ) * quarticForce K₀ 0 0 (path.state (t j) w) i -
    (nativeHarmonicCell path t w i j).forceIntegral

private theorem target_force_split (K : ι → ι → ℝ) (u : ℝ) (x : ι → ℝ) (i : ι) :
    quarticForce K (fun _ ↦ u) 0 x i =
      quarticForce K₀ 0 0 x i + (deltaForce K₀ K x i + u*(x i)^3) := by
  simp only [quarticForce, deltaForce, Pi.zero_apply, zero_mul, add_zero,
    sub_mul, sum_sub_distrib]
  ring

private theorem corrected_scale_live (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R τ : ℝ) (t : ℕ → ℝ≥0) (j : ℕ) (w : Ω)
    (hw : w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg) (i : ι) :
    Real.sqrt (2*T) * mixedCorrectedIncrement path K u R τ t j w i =
      Real.sqrt (2*T) * Call01.rawIncrement path (t j) (t (j+1)) w i +
        ((t (j+1)-t j : ℝ≥0) : ℝ) *
          (deltaForce K₀ K (path.state (t j) w) i + u*(path.state (t j) w i)^3) := by
  have hσ : Real.sqrt (2*T) ≠ 0 := by positivity
  simp only [mixedCorrectedIncrement, Call01.correct, mixedStoppedHeight, ite_eq_left hw]
  field_simp [hσ]
  ring

private theorem corrected_dead (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (j : ℕ) (w : Ω)
    (hw : w ∉ Call11.alive path R τ (t j) (t j).coe_nonneg) (i : ι) :
    mixedCorrectedIncrement path K u R τ t j w i =
      Call01.rawIncrement path (t j) (t (j+1)) w i := by
  simp only [mixedCorrectedIncrement, Call01.correct, mixedStoppedHeight, ite_eq_right hw,
    Pi.zero_apply, mul_zero, sub_zero]

/-- The exact native update uses the target step on the strict active
prefix, and the baseline step on every subsequent cell. The actual
integrated harmonic drift supplies the defect; no Euler equality of
the original sampled reference states is asserted without this term. -/
theorem native_update_on_actual_prefix_ae (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (hend : (t n : ℝ) = τ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    ∀ᵐ w ∂P, ∀ j<n, ∀ i,
      path.state (t (j+1)) w i =
        (if j < nativeStopPrefix path R τ t n w then
          targetEulerStep K u T (t (j+1)-t j) (path.state (t j) w)
            (mixedCorrectedIncrement path K u R τ t j w) i
        else
          targetEulerStep K₀ 0 T (t (j+1)-t j) (path.state (t j) w)
            (mixedCorrectedIncrement path K u R τ t j w) i) +
        referenceEulerDefect path t j w i := by
  filter_upwards [path.pathwise τ hτ, ae_native_grid_displacement path hτ] with w hw hd
  have hshift : ContinuousOn (path.shifted w) (Set.Icc 0 τ) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Set.Icc 0 τ) := hshift.add hw.1
  obtain ⟨m, hmn, halive, _, _⟩ := radius_stop_grid_prefix path hτ.le hδ w hc ht h0 hend hm
  intro j hj i
  have htime : (t (j+1) : ℝ) ≤ τ := by
    rw [← hend]
    exact_mod_cast ht hj
  have hdx := hd (ht (Nat.le_succ j)) htime i
  change Real.sqrt (2*T) * Call01.rawIncrement path (t j) (t (j+1)) w i -
    (nativeHarmonicCell path t w i j).forceIntegral =
    path.state (t (j+1)) w i - path.state (t j) w i at hdx
  rw [nativeStopPrefix_eq path hmn halive]
  by_cases h : j < m
  · rw [ite_eq_left h]
    simp only [targetEulerStep, referenceEulerDefect]
    rw [corrected_scale_live path K hT u R τ t j w ((halive j hj.le).2 h) i,
      target_force_split (K₀ := K₀) K u]
    simp only [NNReal.coe_sub (ht (Nat.le_succ j))]
    rw [show path.state (t (j+1)) w i = path.state (t j) w i +
      Real.sqrt (2*T) * Call01.rawIncrement path (t j) (t (j+1)) w i -
      (nativeHarmonicCell path t w i j).forceIntegral by linarith only [hdx]]
    ring
  · rw [ite_eq_right h]
    simp only [targetEulerStep, referenceEulerDefect]
    have hdead : w ∉ Call11.alive path R τ (t j) (t j).coe_nonneg :=
      fun ha ↦ h ((halive j hj.le).1 ha)
    rw [corrected_dead path K u R τ t j w hdead i]
    simp only [quarticForce, Pi.zero_apply, zero_mul, add_zero,
      NNReal.coe_sub (ht (Nat.le_succ j))]
    linarith only [hdx]

end C173.Call46
