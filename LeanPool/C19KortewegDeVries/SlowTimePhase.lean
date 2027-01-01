/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.SlowCertificate

/-! # Accumulated linear phase on the cubic slow time -/

@[expose] public section

namespace C19KdV

open C19Bogoliubov C19Jeans C19Core.CoarseGraining Filter Set Complex
open scoped Topology
noncomputable section

/-- A unit complex phase with positive sine for positive angles below pi. -/
def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

private theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

/-- The measured principal frequency generates the exact centered multiplier. -/
theorem tone_as_phase {k s : ℝ} (hk : 0 < k * s) (hsmall : k * s < 1 / 2) :
    tone k s = phase (timeStep * measuredFrequency k s) := by
  let θ := timeStep * measuredFrequency k s
  have hθ : θ ∈ Ioo 0 Real.pi := positive_principal_phase hk hsmall
  have hre : (tone k s).re = Real.cos θ := (temporal_phase_cos hk hsmall).symm
  have ht := (unit_multiplier_law (d := -k*s) (by linarith) (by linarith)).2.1
  have him : 0 ≤ (tone k s).im := by
    unfold tone unitMultiplier harmonicPhaseStep
    exact mul_nonneg time_pos.le (Real.sqrt_nonneg _)
  have hh : (tone k s).im^2 = Real.sin θ^2 := by
    change normSq (tone k s) = 1 at ht
    rw [Complex.normSq_apply, ← sq, ← sq, hre] at ht
    linarith only [ht, Real.sin_sq_add_cos_sq θ]
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hc : (tone k s).im = Real.sin θ := by
    have hj := congrArg Real.sqrt hh
    rwa [Real.sqrt_sq him, Real.sqrt_sq hsin] at hj
  apply Complex.ext
  · change (tone k s).re = (Complex.exp ((θ : ℂ) * I)).re
    rw [Complex.exp_ofReal_mul_I_re, hre]
  · change (tone k s).im = (Complex.exp ((θ : ℂ) * I)).im
    rw [Complex.exp_ofReal_mul_I_im, hc]

/-- Phase of the exact tangent after compensating only the linear sound motion. -/
def comovingPhase (l r s : ℝ) (n j : ℕ) : ℂ :=
  tone (periodicSymbol n) (periodicRoot l r s n)^j *
    phase (-(timeStep * (j : ℝ) * (Real.sqrt (6*s) * pitch n)))

/-- Native integer time samples can reach any finite slow time by appropriate rounding.
The only sampling hypothesis here is the actual scaled elapsed time. -/
theorem comoving_phase_limit {l r s τ : ℝ} {ticks : ℕ → ℕ}
    (hs : IsolatedSlope l r s) (hl : 0 < l)
    (ht : Tendsto (fun n => timeStep * (ticks n : ℝ) * pitch n ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun n => comovingPhase l r s n (ticks n)) atTop
      (𝓝 (phase (τ * cubicFrequency s))) := by
  have hlin := cubic_frequency_limit hs hl
  have H := phase_continuous.continuousAt.tendsto.comp (ht.mul hlin)
  have hk : Tendsto (fun n => periodicSymbol n * periodicRoot l r s n) atTop (𝓝 (0:ℝ)) := by
    simpa using periodic_symbol_tendsto_zero.mul (periodic_root_tendsto hs)
  apply H.congr'
  filter_upwards [hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    periodic_root_exact hs] with n hn hr
  have hpos : 0 < periodicSymbol n * periodicRoot l r s n :=
    mul_pos (periodic_symbol_positive n) (lt_trans hl hr.1.1)
  have he : (timeStep * (ticks n : ℝ) * pitch n^3) *
      ((omega l r s n - Real.sqrt (6*s)*pitch n) / pitch n^3) =
      (ticks n : ℝ) * (timeStep * omega l r s n) -
        timeStep * (ticks n : ℝ) * (Real.sqrt (6*s)*pitch n) := by
    field_simp [(pitch_pos n).ne']
  change phase ((timeStep * (ticks n : ℝ) * pitch n^3) *
    ((omega l r s n - Real.sqrt (6*s)*pitch n) / pitch n^3)) = _
  rw [he, comovingPhase, tone_as_phase hpos hn]
  unfold phase omega
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

end

end C19KdV
