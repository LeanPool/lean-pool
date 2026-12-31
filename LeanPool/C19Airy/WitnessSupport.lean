/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.WitnessInterior

/-! # Support and normalization of the aperture -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus Set

theorem inner_nonnegative (a : Fin 3) : 0 ≤ witnessInner a :=
  div_nonneg (by fin_cases a <;> norm_num [witnessRadius, witnessScale]) (by positivity)

private theorem edge_nonnegative (a : Fin 3) : 0 ≤ witnessEdge a := by
  fin_cases a <;> norm_num [witnessEdge, witnessScale]

private theorem outer_nonnegative (a : Fin 3) : 0 ≤ witnessOuter a := by
  unfold witnessOuter
  have he := edge_nonnegative a
  exact div_nonneg (by positivity) (by positivity)

theorem box_inclusion_width (a : Fin 3) : witnessInner a ≤ witnessOuter a := by
  unfold witnessInner witnessOuter
  apply div_le_div_of_nonneg_right _ (by positivity)
  fin_cases a <;> norm_num [witnessRadius, witnessEdge, witnessScale]

theorem outer_below_half (a : Fin 3) : witnessOuter a ≤ 1 / 2 := by
  unfold witnessOuter
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
  have h : witnessEdge a + 2 * witnessEdge a ^ 3 ≤ 1 := by
    fin_cases a <;> norm_num [witnessEdge, witnessScale]
  linarith [Real.pi_gt_three]

private theorem chart_ae_fundamental :
    ∀ᵐ u ∂chartMeasure, u ∈ turnBox (fun _ => 1 / 2) := by
  have h := chart_restricted_box (r := fun _ => 1 / 2) (fun _ => le_rfl)
  change chartMeasure.restrict (turnBox (fun _ => 1 / 2)) = chartMeasure at h
  rw [← h]
  exact ae_restrict_mem (measurable_turnBox _)

theorem witness_outside (j : Fin 3) (i : CubicSite) :
    ∀ᵐ u ∂chartMeasure, u ∉ turnBox witnessOuter → nativeIntegrand j i u = 0 := by
  filter_upwards [chart_ae_fundamental] with u hu hout
  have hz : chartAperture witnessRadius witnessEdge (toTorus u) = 0 := by
    by_contra! hn
    apply hout
    intro a _
    have ha : u a ∈ Ioc (-(1 / 2)) (1 / 2) := hu a (mem_univ _)
    have hr : |radians u a| ≤ Real.pi := by
      rw [radians, abs_mul, abs_of_pos (by positivity)]
      have hh := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ha.1.le, ha.2⟩) (by positivity :
        (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    have nonzero (a : Fin 3) : chartGate (witnessRadius a) (witnessEdge a)
        (phase (radians u a)) ≠ 0 := by
      change (∏ b : Fin 3, (chartGate (witnessRadius b) (witnessEdge b)
        (axisCharacter b (toTorus u)) : ℂ)) ≠ 0 at hn
      have hp := Finset.prod_ne_zero_iff.mp hn a (Finset.mem_univ a)
      rw [axisCharacter_on_lift] at hp
      exact fun hz => hp (by exact_mod_cast hz)
    have hθ := chartGate_angle_support _ _ _ (witness_aperture_margin a)
      (edge_nonnegative a) hr (nonzero a)
    rw [radians, abs_mul, abs_of_pos (by positivity)] at hθ
    have hb : |u a| < witnessOuter a := by
      unfold witnessOuter
      apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
      simpa [mul_comm] using hθ
    exact ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2.le⟩
  have hz' : witnessPacket (toTorus u) = 0 := by
    change chartAperture witnessRadius witnessEdge (toTorus u) * _ = 0
    rw [hz, zero_mul]
  simp [nativeIntegrand, hz']

private theorem gate_le_one (radius edge : ℝ) (z : ℂ) : |chartGate radius edge z| ≤ 1 := by
  unfold chartGate
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one _)

theorem nativeIntegrand_size (j : Fin 3) (i : CubicSite) (u : Fin 3 → ℝ) :
    ‖nativeIntegrand j i u‖ ≤ 1 := by
  unfold nativeIntegrand
  rw [norm_mul, norm_mul, norm_phase, norm_pow, root_norm _ witness_stable, one_pow,
      one_mul, one_mul]
  change ‖chartAperture witnessRadius witnessEdge (toTorus u) *
    phase _‖ ≤ 1
  rw [norm_mul, norm_phase, mul_one]
  change ‖∏ a : Fin 3, (chartGate (witnessRadius a) (witnessEdge a)
    (axisCharacter a (toTorus u)) : ℂ)‖ ≤ 1
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact gate_le_one _ _ _)

theorem gain_positive : 0 < witnessGain := by
  unfold witnessGain witnessInner witnessRadius witnessScale
  norm_num
  positivity

theorem gain_inner_size :
    witnessGain * chartMeasure.real (turnBox witnessInner) = 131072 := by
  rw [chartMeasure_turnBox inner_nonnegative (fun a => (box_inclusion_width a).trans
      (outer_below_half a)),
    Fin.prod_univ_three]
  unfold witnessGain witnessInner witnessRadius witnessScale
  norm_num
  field_simp [Real.pi_pos.ne']
  ring

theorem gain_shell_size :
    witnessGain * chartMeasure.real (turnBox witnessOuter \ turnBox witnessInner) ≤ 1 / 128 := by
  have : IsFiniteMeasure chartMeasure := by unfold chartMeasure; infer_instance
  have hs := measure_sdiff (μ := chartMeasure)
    (turnBox_subset box_inclusion_width) (measurable_turnBox _).nullMeasurableSet (by finiteness)
  have hle : chartMeasure (turnBox witnessInner) ≤ chartMeasure (turnBox witnessOuter) :=
    measure_mono (turnBox_subset box_inclusion_width)
  have hs' : chartMeasure.real (turnBox witnessOuter \ turnBox witnessInner) =
      chartMeasure.real (turnBox witnessOuter) - chartMeasure.real (turnBox witnessInner) := by
    unfold Measure.real
    rw [hs, ENNReal.toReal_sub_of_le hle (by finiteness)]
  rw [hs', mul_sub, gain_inner_size, chartMeasure_turnBox outer_nonnegative outer_below_half,
    Fin.prod_univ_three]
  unfold witnessGain witnessOuter witnessInner witnessEdge witnessRadius witnessScale
  norm_num
  field_simp [Real.pi_pos.ne']
  nlinarith only [Real.pi_pos]

end
end C19Airy
