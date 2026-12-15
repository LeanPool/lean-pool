/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.AnnularLogLift
public import Mathlib.Topology.MetricSpace.Thickening

/-! Annular Zero Free for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology

namespace C153.AnnularZeroFree
open C153.AnnularLogLift

/-- Analyticity on an annulus and nonvanishing only on its central circle
already give a smaller centered annulus where the target is zero-free. -/
theorem exists_zeroFree_subannulus {σ : ℝ} (hσ : 0 < σ)
    (T : ℂ → ℂ) (hT : AnalyticOnNhd ℂ T (annulus σ))
    (hTcircle : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ σ ∧ annulus ρ ⊆ annulus σ ∧
      AnalyticOnNhd ℂ T (annulus ρ) ∧ ∀ z ∈ annulus ρ, T z ≠ 0 := by
  have hopen : IsOpen (annulus σ) :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let U : Set ℂ := annulus σ ∩ T ⁻¹' ({0}ᶜ)
  have hUopen : IsOpen U :=
    hT.continuousOn.isOpen_inter_preimage hopen isOpen_compl_singleton
  have hcircle : Metric.sphere (0 : ℂ) 1 ⊆ U := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    refine ⟨?_, hTcircle z hn⟩
    simpa only [annulus, mem_ofPred_eq, norm_one, hn] using one_mem_annulus hσ
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    hUopen hcircle
  let r : ℝ := Real.log (1 + δ)
  have hr : 0 < r := Real.log_pos (by linarith)
  have her : Real.exp r = 1 + δ := Real.exp_log (by linarith)
  have hneg : 1 - δ < Real.exp (-r) := by
    rw [Real.exp_neg, her]
    have hp : 0 < 1 + δ := by linarith
    rw [← one_div]
    apply (lt_div_iff₀ hp).2
    nlinarith [sq_pos_of_pos hδ]
  have hthick : annulus r ⊆ Metric.thickening δ (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    have hn : 0 < ‖z‖ := (Real.exp_pos (-r)).trans hz.1
    let w : ℂ := ‖z‖⁻¹ • z
    have hw : ‖w‖ = 1 := by
      simp [w, norm_inv, hn.ne']
    have hzw : z = ‖z‖ • w := by
      simp [w, hn.ne']
    apply Metric.mem_thickening_iff.mpr
    refine ⟨w, by simpa using hw, ?_⟩
    have hdist : dist z w = |‖z‖ - 1| := by
      calc
        dist z w = ‖(‖z‖ - 1) • w‖ := by
          rw [dist_eq_norm, sub_smul, one_smul, ← hzw]
        _ = |‖z‖ - 1| := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
    rw [hdist, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let ρ : ℝ := min r σ
  have hρ : 0 < ρ := lt_min hr hσ
  have hρr : ρ ≤ r := min_le_left _ _
  have hρσ : ρ ≤ σ := min_le_right _ _
  have hsub : annulus ρ ⊆ annulus r := by
    intro z hz
    exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hρr)) hz.1,
      lt_of_lt_of_le hz.2 (Real.exp_le_exp.mpr hρr)⟩
  have hsmall : annulus ρ ⊆ U := hsub.trans (hthick.trans hδU)
  have hsrc : annulus ρ ⊆ annulus σ := fun z hz => (hsmall hz).1
  exact ⟨ρ, hρ, hρσ, hsrc, hT.mono hsrc, fun z hz => (hsmall hz).2⟩

end C153.AnnularZeroFree
