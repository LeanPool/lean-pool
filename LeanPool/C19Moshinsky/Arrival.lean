/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.NativeBins
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # An actual-tick approximation theorem for the finite Fresnel profile -/

@[expose] public section

open Complex MeasureTheory Filter Set C19Talbot C19Wigner C19SpeedLimit
open scoped Topology Interval

namespace Moshinsky
noncomputable section

/-- Select a detector lattice coordinate by rounding down in the physical
chart of the chosen Fourier preparation. -/
def detectorSite (L : ℕ) (step x : ℝ) : ℤ := ⌊step * x / gridSpacing L⌋

theorem detectorSite_error {step : ℝ} (hp : 0 < step) (L : ℕ) [NeZero L] (x : ℝ) :
    |physicalLocation L step (detectorSite L step x) - x| ≤ gridSpacing L / step := by
  have hl := gridSpacing_pos L
  have ha := Int.floor_le (step*x/gridSpacing L)
  have hb := Int.lt_floor_add_one (step*x/gridSpacing L)
  have hu := (le_div_iff₀ hl).1 ha
  have hd := (div_lt_iff₀ hl).1 hb
  change |gridSpacing L * ((⌊step*x/gridSpacing L⌋ : ℤ) : ℝ) / step - x| ≤ _
  have hm : gridSpacing L * ((⌊step*x/gridSpacing L⌋ : ℤ) : ℝ) / step ≤ x := by
    apply (div_le_iff₀ hp).2
    linarith only [hu, mul_comm step x,
      mul_comm (gridSpacing L) (((⌊step*x/gridSpacing L⌋ : ℤ) : ℝ))]
  rw [abs_of_nonpos (sub_nonpos.mpr hm), le_div_iff₀ hp]
  field_simp [hp.ne']
  nlinarith only [hd]

theorem detectorSite_tendsto {step : ℝ} (hp : 0 < step) (x : ℝ) :
    Tendsto (fun L : ℕ => physicalLocation L step (detectorSite L step x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto gridSpacing atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun L => gridSpacing L / step)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have : NeZero L := ⟨by omega⟩
    simpa only [Real.norm_eq_abs] using detectorSite_error hp L x
  · simpa using hg.div_const step

theorem continuous_quadrature_position (A : ℝ → ℂ) (step : ℝ) (origin : ℤ) (n : ℕ) (t : ℝ) :
    Continuous (spectralQuadrature A step origin n t) := by
  unfold spectralQuadrature
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (by unfold oscillator unitPhase; fun_prop)

/-- For fixed preparation cells, the exact native time update converges
to their Fourier sum at a detector with a specified physical position. -/
theorem native_packet_approaches_quadrature {h step t : ℝ} (hs : StableBand h) (hp : 0 < step)
    (ht : 0 ≤ t) (A : ℝ → ℂ) (origin : ℤ) (n : ℕ) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ j : Fin 2,
      ‖nativeEnvelope L h (fun i : Fin n => origin + i.val) (cellWeight A step origin)
          (atTick h (gridSpacing L) (observedSlowTime h step t)) j (detectorSite L step x) -
        spectralQuadrature A step origin n t x‖ < η := by
  let τ := observedSlowTime h step t
  have hτ : 0 ≤ τ := div_nonneg (mul_nonneg ht (sq_nonneg _)) (kinetic_pos hs).le
  obtain ⟨N, hN⟩ := nativeEnvelope_converges hs (fun i : Fin n => origin + i.val)
    (cellWeight A step origin) τ (show 0 < η / 2 by positivity)
  have hc := ((continuous_quadrature_position A step origin n t).continuousAt (x := x)).tendsto.comp
    (detectorSite_tendsto hp x)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hc) (η / 2) (by positivity))
  refine ⟨max N M, fun L _ hL j => ?_⟩
  have hb := hN L ((le_max_left _ _).trans hL) j (detectorSite L step x) τ hτ le_rfl
  rw [← quadrature_eq_quadraticPacket hs hp.ne'] at hb
  have hpdist := hM L ((le_max_right _ _).trans hL)
  rw [dist_eq_norm] at hpdist
  change ‖spectralQuadrature A step origin n t
    (physicalLocation L step (detectorSite L step x)) - spectralQuadrature A step origin n t x‖
      < η / 2 at hpdist
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (spectralQuadrature A step origin n t
      (physicalLocation L step (detectorSite L step x))) _).trans_lt ?_
  linarith only [hb, hpdist]

/-- Spectral tails are removed by ordinary integrability at fixed positive
damping. The sharp spectral regulator is removed only after this step. -/
theorem fourier_window_tendsto_damped {d width : ℝ} (hd : 0 < d) (hw : 0 ≤ width)
    (t x : ℝ) :
    Tendsto (fun R : ℝ => ∫ k in (-R)..R, spectralDensity d width k * oscillator t x k)
      atTop (𝓝 (dampedAperture d t width x)) := by
  rw [dampedAperture_eq_density]
  have hf : Integrable (fun k => spectralDensity d width k * oscillator t x k) := by
    refine (spectralDensity_integrable hw hd).norm.mono'
      ((continuous_spectralDensity d width).mul (continuous_oscillator t x)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun k => by rw [norm_mul, oscillator_norm, mul_one]
  exact intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id

theorem symmetric_nodes {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    let step := R / M
    let origin := -(M : ℤ)
    node step origin 0 = -R ∧ node step origin (2 * M) = R ∧
    ∀ i : Fin (2 * M), ∀ k ∈ Icc (node step origin i.val) (node step origin (i.val+1)),
      |k| ≤ R := by
  dsimp only
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hz : node (R/M) (-(M : ℤ)) 0 = -R := by
    unfold node
    push_cast
    field_simp
    ring
  have hn : node (R/M) (-(M : ℤ)) (2 * M) = R := by
    unfold node
    push_cast
    field_simp
    ring
  refine ⟨hz, hn, ?_⟩
  have hmono : Monotone (node (R/M) (-(M : ℤ))) := by
    intro a b hab
    unfold node
    gcongr
  intro i k hk
  apply abs_le.mpr
  refine ⟨?_, ?_⟩
  · rw [← hz]
    exact (hmono (Nat.zero_le i.val)).trans hk.1
  · rw [← hn]
    exact hk.2.trans (hmono i.isLt)

/-- For every positive time and detector position, and every tolerance,
there is a finite Fourier preparation whose true centered C19 tick
approximates the finite-aperture Fresnel field on all sufficiently fine
grids. The four errors controlled here are damping, spectral tail,
frequency cell approximation, and the native observation. -/
theorem native_finite_shutter_fresnel {h t width : ℝ} (hs : StableBand h) (ht : 0 < t)
    (hw : 0 ≤ width) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ j : Fin 2,
        let step := R / M
        ‖nativeEnvelope L h (fun i : Fin (2 * M) => -(M : ℤ) + i.val)
          (cellWeight (spectralDensity d width) step (-(M : ℤ)))
          (atTick h (gridSpacing L) (observedSlowTime h step t)) j (detectorSite L step x) -
          apertureProfile t width x‖ < η := by
  have hη4 : 0 < η / 4 := by positivity
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hD⟩ := (hpos.and
    (Metric.tendsto_nhds.mp (dampedAperture_tendsto_profile ht hw x) _ hη4)).exists
  rw [dist_eq_norm] at hD
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (fourier_window_tendsto_damped hd hw t x) _ hη4)
  let R := max 1 R0
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hW := hR0 R (le_max_right _ _)
  rw [dist_eq_norm] at hW
  let A := spectralDensity d width
  have hA : Continuous A := continuous_spectralDensity d width
  let C := (|x| + 2 * |t| * R) * ∫ k in (-R)..R, ‖A k‖
  have hC : Tendsto (fun M : ℕ => R / (M : ℝ) * C) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) R).mul_const C
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (hC.eventually (Iio_mem_nhds hη4))
  let M := max 1 M0
  have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMC : R / (M : ℝ) * C < η / 4 := hM0 M (le_max_right _ _)
  let step := R / (M : ℝ)
  have hstep : 0 < step := div_pos hR (by exact_mod_cast hM)
  obtain ⟨hlo, hhi, hband⟩ := symmetric_nodes hR hM
  have hQ := spectralQuadrature_error hA hstep.le (-(M : ℤ)) (2 * M) t x _
    (oscillator_cell_error hstep.le (-(M : ℤ)) (2 * M) t x R hband)
  rw [hlo, hhi, mul_assoc] at hQ
  obtain ⟨N, hN⟩ := native_packet_approaches_quadrature hs hstep ht.le A (-(M : ℤ)) (2 * M) x hη4
  refine ⟨d, R, M, N, hd, hR, hM, fun L _ hL j => ?_⟩
  have hNative := hN L hL j
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (spectralQuadrature A step (-(M : ℤ)) (2 * M) t x) _).trans_lt ?_
  have hb := norm_sub_le_norm_sub_add_norm_sub (spectralQuadrature A step (-(M : ℤ)) (2 * M) t x)
    (∫ k in (-R)..R, A k * oscillator t x k) (apertureProfile t width x)
  have hc := norm_sub_le_norm_sub_add_norm_sub (∫ k in (-R)..R, A k * oscillator t x k)
    (dampedAperture d t width x) (apertureProfile t width x)
  change ‖(∫ k in (-R)..R, A k * oscillator t x k) - dampedAperture d t width x‖ < η / 4 at hW
  change ‖spectralQuadrature A step (-(M : ℤ)) (2 * M) t x -
    (∫ k in (-R)..R, A k * oscillator t x k)‖ ≤ R / (M : ℝ) * C at hQ
  linarith only [hNative, hb, hc, hW, hD, hQ, hMC]

end
end Moshinsky
