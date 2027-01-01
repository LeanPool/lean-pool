/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.PhaseSpeed
public import LeanPool.C19Bogoliubov.CriticalBackground

/-! # Actual periodic roots at a fixed resolved wave number -/

@[expose] public section
namespace C19Bogoliubov

open Complex LeanDirac C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Approach the restoring threshold while keeping the resolved wave number fixed. -/
def resolution (ξ : ℝ) (n : ℕ) : ℝ := (pitch n/ξ)^2

/-- The native symbol per unit of the simultaneous resolution and detuning. -/
def resolvedSymbol (ξ : ℝ) (n : ℕ) : ℝ := 6*ξ^2*Real.sinc (pitch n/2)^2

/-- The resolved symbol at zero pitch. -/
def limitingSymbol (ξ : ℝ) : ℝ := 6*ξ^2

/-- Density branch selected by the critical determinant in slow native time. -/
def limitingSlope (ξ : ℝ) : ℝ := soundCoefficient+quantumCoefficient*limitingSymbol ξ

theorem resolution_positive {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    0 < resolution ξ n := by
  unfold resolution
  positivity [pitch_pos n]

theorem resolution_tendsto_zero (ξ : ℝ) : Tendsto (resolution ξ) atTop (𝓝 0) := by
  unfold resolution
  simpa using (pitch_tendsto_zero.div_const ξ).pow 2

theorem resolved_symbol_identity {ξ : ℝ} (hξ : ξ ≠ 0) (n : ℕ) :
    periodicSymbol n = resolution ξ n*resolvedSymbol ξ n := by
  rw [periodic_symbol_identity]
  unfold resolution resolvedSymbol
  field_simp [hξ]

theorem resolved_symbol_positive {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    0 < resolvedSymbol ξ n := by
  have hs := periodic_symbol_positive n
  rw [resolved_symbol_identity hξ.ne'] at hs
  exact pos_of_mul_pos_right hs (resolution_positive hξ n).le

theorem resolved_symbol_limit (ξ : ℝ) :
    Tendsto (resolvedSymbol ξ) atTop (𝓝 (limitingSymbol ξ)) := by
  have hp := pitch_tendsto_zero.div_const (2:ℝ)
  have hh : Tendsto (fun n => Real.sinc (pitch n/2)) atTop (𝓝 1) := by
    have h := Real.continuous_sinc.continuousAt.tendsto.comp hp
    change Tendsto (fun n => Real.sinc (pitch n/2)) atTop (𝓝 (Real.sinc (0/2))) at h
    simpa using h
  unfold resolvedSymbol limitingSymbol
  simpa using (tendsto_const_nhds.mul (hh.pow 2))

theorem limiting_slope_positive (ξ : ℝ) : 0 < limitingSlope ξ := by
  unfold limitingSlope limitingSymbol
  positivity [slow_coefficients_positive.1, slow_coefficients_positive.2]

theorem critical_determinant_limit (ξ s : ℝ) :
    Tendsto (fun n => criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n) s) atTop
      (𝓝 (slowTimeWeight*(limitingSlope ξ-s))) := by
  have hpair := (resolution_tendsto_zero ξ).prodMk_nhds (resolved_symbol_limit ξ)
  have h := (critical_parameter_continuous s).continuousAt.tendsto.comp hpair
  change Tendsto (fun n => criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n) s)
    atTop (𝓝 (criticalAcoustic 0 (limitingSymbol ξ) s)) at h
  rw [critical_acoustic_zero, ← limitingSlope] at h
  exact h

/-- For every tolerance, actual centered roots enter it at all sufficiently fine boxes. -/
theorem critical_roots_inside (ξ : ℝ) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ n in atTop, ∃ s, s ∈ Ioo (limitingSlope ξ/2) (limitingSlope ξ+1) ∧
      |s-limitingSlope ξ| < eps ∧ criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n) s=0 := by
  let v := limitingSlope ξ
  let δ := min (eps/2) (min (v/4) (1/2))
  let a := v-δ
  let b := v+δ
  have hv : 0 < v := limiting_slope_positive ξ
  have hd : 0 < δ := by
    unfold δ
    simp only [lt_min_iff]
    exact ⟨by linarith,by linarith,by norm_num⟩
  have h₁ : δ ≤ eps/2 := min_le_left _ _
  have h₂ : δ ≤ v/4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₃ : δ ≤ 1/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hleft : 0 < slowTimeWeight*(limitingSlope ξ-a) :=
    mul_pos slow_time_weight_positive (by change 0 < v-(v-δ); linarith)
  have hright : slowTimeWeight*(limitingSlope ξ-b) < 0 :=
    mul_neg_of_pos_of_neg slow_time_weight_positive (by change v-(v+δ)<0; linarith)
  have hab : a<b := by dsimp [a,b]; linarith
  filter_upwards [(critical_determinant_limit ξ a).eventually (lt_mem_nhds hleft),
    (critical_determinant_limit ξ b).eventually (gt_mem_nhds hright)]
    with n hna hnb
  obtain ⟨s,hs,hz⟩ := open_root_of_signs ((critical_rate_continuous _ _).neg) hab
    (neg_lt_zero.mpr hna) (neg_pos.mpr hnb)
  have hsa : v-δ<s := hs.1
  have hsb : s<v+δ := hs.2
  exact ⟨s, ⟨by linarith,by linarith⟩, abs_lt.mpr ⟨by linarith,by linarith⟩, neg_eq_zero.mp hz⟩

/-- Choose a native real root by distance to the isolated limiting value. -/
def criticalRate (ξ : ℝ) (n : ℕ) : ℝ :=
  nearestRoot (limitingSlope ξ/2) (limitingSlope ξ+1) (limitingSlope ξ)
    (criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n)) (critical_rate_continuous _ _)

theorem critical_rate_tendsto (ξ : ℝ) : Tendsto (criticalRate ξ) atTop (𝓝 (limitingSlope ξ)) := by
  refine Metric.tendsto_nhds.mpr fun eps he => ?_
  filter_upwards [critical_roots_inside ξ he] with n hn
  obtain ⟨s,hs,hd,hz⟩ := hn
  have hmem : s ∈ rootsIn (limitingSlope ξ/2) (limitingSlope ξ+1)
      (criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n)) :=
    ⟨⟨hs.1.le,hs.2.le⟩,hz⟩
  have h := (nearest_root_spec (target := limitingSlope ξ)
      (critical_rate_continuous (resolution ξ n) (resolvedSymbol ξ n)) ⟨s,hmem⟩).2 hmem
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h hd

theorem critical_rate_eventual (ξ : ℝ) :
    ∀ᶠ n in atTop, 0 < criticalRate ξ n ∧
      criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n) (criticalRate ξ n)=0 := by
  have hpos := (critical_rate_tendsto ξ).eventually (lt_mem_nhds (limiting_slope_positive ξ))
  filter_upwards [hpos,critical_roots_inside ξ (by norm_num : (0:ℝ)<1)] with n hn h
  obtain ⟨s,hs,_,hz⟩ := h
  have hmem : s ∈ rootsIn (limitingSlope ξ/2) (limitingSlope ξ+1)
      (criticalAcoustic (resolution ξ n) (resolvedSymbol ξ n)) :=
    ⟨⟨hs.1.le,hs.2.le⟩,hz⟩
  exact ⟨hn,(nearest_root_spec (target := limitingSlope ξ)
    (critical_rate_continuous (resolution ξ n) (resolvedSymbol ξ n)) ⟨s,hmem⟩).1.2⟩

/-- Native spatially uniform density of χ on each member of the resolved family. -/
def waveDensity (ξ : ℝ) (n : ℕ) : ℝ := criticalDensity (resolution ξ n)

/-- Unscaled restoring parameter used with the native spatial symbol. -/
def waveSlope (ξ : ℝ) (n : ℕ) : ℝ := resolution ξ n*criticalRate ξ n

theorem wave_density_tendsto (ξ : ℝ) :
    Tendsto (waveDensity ξ) atTop (𝓝 (criticalDensity 0)) :=
  critical_density_continuous.continuousAt.tendsto.comp (resolution_tendsto_zero ξ)

theorem wave_slope_tendsto_zero (ξ : ℝ) : Tendsto (waveSlope ξ) atTop (𝓝 0) := by
  unfold waveSlope
  simpa using (resolution_tendsto_zero ξ).mul (critical_rate_tendsto ξ)

theorem wave_slope_eventual {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ n in atTop, 0 < waveSlope ξ n := by
  filter_upwards [critical_rate_eventual ξ] with n hn
  exact mul_pos (resolution_positive hξ n) hn.1

theorem native_rate_eventual {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, 0 < periodicSymbol n*waveSlope ξ n ∧ periodicSymbol n*waveSlope ξ n < 1/2 := by
  have h : Tendsto (fun n => periodicSymbol n*waveSlope ξ n) atTop (𝓝 (0:ℝ)) := by
    simpa using periodic_symbol_tendsto_zero.mul (wave_slope_tendsto_zero ξ)
  filter_upwards [wave_slope_eventual hξ,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn hs
  exact ⟨mul_pos (periodic_symbol_positive n) hn,hs⟩

theorem wave_determinant_zero {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, determinant (waveDensity ξ n) (periodicSymbol n)
      (-periodicSymbol n*waveSlope ξ n) = 0 := by
  filter_upwards [critical_rate_eventual ξ] with n hn
  rw [resolved_symbol_identity hξ.ne']
  unfold waveDensity waveSlope
  rw [critical_acoustic_exact,hn.2,mul_zero]

end
end C19Bogoliubov
