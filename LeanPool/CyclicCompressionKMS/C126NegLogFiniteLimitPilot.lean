/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126LogFiniteCutoffDraft
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! C126 Neg Log Finite Limit Pilot for the selected C126 scope. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace C126NegLogFiniteLimitPilot
open C126LogFiniteCutoffDraft C126LogCutoffDraft

private lemma scalar_cutoff_eq (x T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    cutoff T x = -Real.log x +
      (Real.log ((T + 1) + (x - 1)) - Real.log (T + 1)) := by
  have hfi : IntervalIntegrable (fun t : ℝ => (x + t)⁻¹) volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    apply (continuousOn_const.add continuousOn_id).inv₀
    intro t ht
    exact ne_of_gt (add_pos_of_pos_of_nonneg hx ht.1)
  have hgi : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    apply (continuousOn_const.add continuousOn_id).inv₀
    intro t ht
    exact ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) ht.1)
  rw [cutoff, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT]
  change (∫ t in (0 : ℝ)..T, (x + t)⁻¹ - (1 + t)⁻¹) = _
  rw [intervalIntegral.integral_sub hfi hgi,
    intervalIntegral.integral_comp_add_left (f := fun t : ℝ => t⁻¹) x,
    intervalIntegral.integral_comp_add_left (f := fun t : ℝ => t⁻¹) 1]
  simp only [add_zero] at *
  rw [integral_inv_of_pos hx (by linarith : 0 < x + T),
    integral_inv_of_pos (by norm_num : (0 : ℝ) < 1)
      (by linarith : 0 < 1 + T)]
  rw [Real.log_div (ne_of_gt (by linarith : 0 < x + T)) (ne_of_gt hx),
    Real.log_div (ne_of_gt (by linarith : 0 < 1 + T)) (by norm_num : (1 : ℝ) ≠ 0)]
  norm_num
  ring_nf

private lemma scalar_cutoff_tendsto (x : ℝ) (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ => cutoff (n : ℝ) x)
      Filter.atTop (nhds (-Real.log x)) := by
  have hshift : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1)
      Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_comp_add_sub_log (x - 1)).comp hshift
  have heq : (fun n : ℕ => cutoff (n : ℝ) x) =
      (fun n : ℕ => -Real.log x +
        (Real.log (((n : ℝ) + 1) + (x - 1)) - Real.log ((n : ℝ) + 1))) := by
    funext n
    exact scalar_cutoff_eq x (n : ℝ) hx (Nat.cast_nonneg n)
  rw [heq]
  simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds.add hlog)

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma cfc_cutoff_tendsto_neg_log (X : Matrix I I ℂ)
    (hX : X.PosDef) :
    Filter.Tendsto (fun n : ℕ => cfc (cutoff (n : ℝ)) X)
      Filter.atTop (nhds (-(CFC.log X))) := by
  have hfinite : (spectrum ℝ X).Finite := by
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hpoint (x : ℝ) (hx : x ∈ spectrum ℝ X) : 0 < x := by
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hX.eigenvalues_pos i
  have huniform : TendstoUniformlyOn (fun n : ℕ => cutoff (n : ℝ))
      (fun x : ℝ => -Real.log x) Filter.atTop (spectrum ℝ X) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [hfinite.eventually_all]
    intro x hx
    have h := scalar_cutoff_tendsto x (hpoint x hx)
    simpa only [dist_comm] using (Metric.tendsto_nhds.mp h ε hε)
  have hcont : ∀ᶠ n : ℕ in Filter.atTop,
      ContinuousOn (cutoff (n : ℝ)) (spectrum ℝ X) :=
    Filter.Eventually.of_forall (fun n => hfinite.continuousOn _)
  have hlimit := tendsto_cfc_fun (a := X) huniform hcont
  change Filter.Tendsto (fun n : ℕ => cfc (cutoff (n : ℝ)) X)
    Filter.atTop (nhds (-(cfc Real.log X)))
  simpa only [cfc_neg] using hlimit

variable {J K : Type*} [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K]

/-- Strict-PD rectangular compression for the negative CFC logarithm. -/
theorem neg_log_compression_le (M : Matrix K K ℂ) (V : Matrix K J ℂ)
    (hM : M.PosDef) (hV : Vᴴ * V = 1) :
    -(CFC.log (Vᴴ * M * V)) ≤ Vᴴ * (-(CFC.log M)) * V := by
  have hA := compression_posDef M V hM hV
  have hleft := cfc_cutoff_tendsto_neg_log (Vᴴ * M * V) hA
  have hright0 := cfc_cutoff_tendsto_neg_log M hM
  have hright : Filter.Tendsto
      (fun n : ℕ => Vᴴ * cfc (cutoff (n : ℝ)) M * V)
      Filter.atTop (nhds (Vᴴ * (-(CFC.log M)) * V)) := by
    simpa only [Function.comp_def, compressionCLM_apply] using
      ((compressionCLM V).continuous.tendsto (-(CFC.log M))).comp hright0
  exact le_of_tendsto_of_tendsto' hleft hright
    (fun n => cutoff_compression_le M V hM hV (n : ℝ) (Nat.cast_nonneg n))


end C126NegLogFiniteLimitPilot
