/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.AcousticCorrection
public import Mathlib.Analysis.Calculus.Taylor

/-! # Measured long-wave cubic dispersion on the fixed occupied branch -/

@[expose] public section

namespace C19KdV

open C19Bogoliubov C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- The real centered-difference symbol with step size d. -/
def centeredSymbol (d w : ℝ) : ℝ := 2 * (1 - Real.cos (d * w)) / d^2

private theorem cosine_polynomial (x : ℝ) :
    taylorWithinEval Real.cos 4 univ 0 x = 1 - x^2/2 + x^4/24 := by
  have h₂ : iteratedDeriv 2 Real.cos = -Real.cos := by
    simpa only [Nat.mul_one, pow_one, neg_one_mul] using Real.iteratedDeriv_even_cos 1
  have h₃ : iteratedDeriv 3 Real.cos = Real.sin := by
    simpa using Real.iteratedDeriv_odd_cos 1
  have h₄ : iteratedDeriv 4 Real.cos = Real.cos := by
    simpa only [show (2:ℕ) * 2 = 4 by decide, neg_one_sq, one_mul] using
      Real.iteratedDeriv_even_cos 2
  simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, Finset.sum_range_succ,
    h₂, h₃, h₄, Real.deriv_cos, Nat.factorial, smul_eq_mul]
  ring

private theorem cosine_remainder :
    Tendsto (fun x : ℝ => (Real.cos x - (1 - x^2/2 + x^4/24)) / x^4)
      (𝓝 0) (𝓝 0) := by
  simpa only [nhdsWithin_univ, sub_zero, cosine_polynomial] using
    Real.taylor_tendsto (f := Real.cos) (n := 4) (x₀ := 0)
      convex_univ (mem_univ 0) Real.contDiff_cos.contDiffOn

/-- First correction to a centered symbol, along any nonzero refining phase. -/
theorem centered_symbol_correction {ι : Type*} {f : Filter ι} {w : ι → ℝ}
    {d : ℝ} (hd : d ≠ 0) (hw : Tendsto w f (𝓝 0)) (hn : ∀ᶠ n in f, w n ≠ 0) :
    Tendsto (fun n => (centeredSymbol d (w n) - (w n)^2) / (w n)^4)
      f (𝓝 (-d^2/12)) := by
  have he : Tendsto (fun n => d * w n) f (𝓝 (0:ℝ)) := by
    simpa using (tendsto_const_nhds (x := d)).mul hw
  have hc := cosine_remainder.comp he
  have H : Tendsto (fun n => -d^2/12 - (2*d^2) *
      ((Real.cos (d*w n) - (1 - (d*w n)^2/2 + (d*w n)^4/24)) / (d*w n)^4))
      f (𝓝 (-d^2/12)) := by
    simpa using (tendsto_const_nhds (x := -d^2/12)).sub
      ((tendsto_const_nhds (x := 2*d^2)).mul hc)
  apply H.congr'
  filter_upwards [hn] with n h
  unfold centeredSymbol
  field_simp [hd, h]
  ring

/-- The native axis symbol gives its own spatial fourth-order correction. -/
theorem periodic_symbol_correction :
    Tendsto (fun n => (periodicSymbol n - 6*(pitch n)^2) / (pitch n)^4)
      atTop (𝓝 (-(1/2 : ℝ))) := by
  have h := centered_symbol_correction (d := 1) one_ne_zero pitch_tendsto_zero
    (Eventually.of_forall fun n => (pitch_pos n).ne')
  have hh := (tendsto_const_nhds (x := (6:ℝ))).mul h
  norm_num at hh
  apply hh.congr'
  exact Eventually.of_forall fun n => by
    unfold periodicSymbol centeredSymbol axisStencilRate
    ring_nf

/-- Leading C19 symbol in the same measured pitch. -/
theorem periodic_symbol_leading :
    Tendsto (fun n => periodicSymbol n / pitch n^2) atTop (𝓝 (6:ℝ)) := by
  have h : Tendsto (fun n => Real.sinc (pitch n/2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      Real.continuous_sinc.continuousAt.tendsto.comp (pitch_tendsto_zero.div_const 2)
  convert (tendsto_const_nhds (x := (6:ℝ))).mul (h.pow 2) using 1
  · funext n
    rw [periodic_symbol_identity]
    field_simp [(pitch_pos n).ne']
  · norm_num

/-- The fourth-order coefficient of the squared frequency measured using the centered phase. -/
def squaredCorrection (s : ℝ) : ℝ :=
  36*slopeCorrection s - s/2 + timeStep^2*(6*s)^2/12

/-- Coefficient of the cubic correction to angular frequency in the measured pitch. -/
def cubicFrequency (s : ℝ) : ℝ := squaredCorrection s / (2 * Real.sqrt (6*s))

/-- Angular frequency measured by phase advance per reference step on the exact periodic root. -/
def omega (l r s : ℝ) (n : ℕ) : ℝ :=
  measuredFrequency (periodicSymbol n) (periodicRoot l r s n)

theorem restoring_rate_correction {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (fun n => (periodicSymbol n * periodicRoot l r s n - 6*s*pitch n^2) /
      pitch n^4) atTop (𝓝 (36*slopeCorrection s - s/2)) := by
  have h := ((periodic_symbol_leading.pow 2).mul (periodic_root_correction hs)).add
    ((tendsto_const_nhds (x := s)).mul periodic_symbol_correction)
  have ht : (6:ℝ)^2 * slopeCorrection s + s * (-(1/2)) =
      36*slopeCorrection s - s/2 := by ring
  rw [ht] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    field_simp [(pitch_pos n).ne', (periodic_symbol_positive n).ne']
    ring

/-- Both live fields contribute to this measured, centered-time fourth-order limit. -/
theorem squared_frequency_correction {l r s : ℝ} (hs : IsolatedSlope l r s) (hl : 0 < l) :
    Tendsto (fun n => ((omega l r s n)^2 - 6*s*pitch n^2) / pitch n^4)
      atTop (𝓝 (squaredCorrection s)) := by
  have hs₀ := lt_trans hl hs.interior.1
  have hphase : Tendsto (fun n => omega l r s n / pitch n) atTop (𝓝 (Real.sqrt (6*s))) :=
    acoustic_phase_speed hs hl
  have h₀ : Tendsto (omega l r s) atTop (𝓝 (0:ℝ)) := by
    convert hphase.mul pitch_tendsto_zero using 1
    · funext n
      field_simp [(pitch_pos n).ne']
    · simp
  have hk : Tendsto (fun n => periodicSymbol n * periodicRoot l r s n) atTop (𝓝 (0:ℝ)) := by
    simpa using periodic_symbol_tendsto_zero.mul (periodic_root_tendsto hs)
  have hvalid : ∀ᶠ n in atTop,
      periodicSymbol n * periodicRoot l r s n ∈ Ioo (0:ℝ) (1/2) := by
    filter_upwards [hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      periodic_root_exact hs] with n hb ha
    exact ⟨mul_pos (periodic_symbol_positive n) (lt_trans hl ha.1.1), hb⟩
  have hn : ∀ᶠ n in atTop, omega l r s n ≠ 0 := by
    filter_upwards [hvalid] with n hn
    have H := (positive_principal_phase hn.1 hn.2).1
    change 0 < timeStep * omega l r s n at H
    exact right_ne_zero_of_mul H.ne'
  have htime := centered_symbol_correction time_pos.ne' h₀ hn
  have h := (restoring_rate_correction hs).sub (htime.mul (hphase.pow 4))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6*s)
  have he : 36*slopeCorrection s - s/2 -
      (-timeStep^2/12) * (Real.sqrt (6*s))^4 = squaredCorrection s := by
    rw [show (Real.sqrt (6*s))^4 = ((Real.sqrt (6*s))^2)^2 by ring, hsq]
    unfold squaredCorrection
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hvalid, hn] with n hv hn
  have ht : centeredSymbol timeStep (omega l r s n) = periodicSymbol n * periodicRoot l r s n := by
    unfold centeredSymbol omega
    rw [temporal_phase_cos hv.1 hv.2, tone_real]
    field_simp [time_pos.ne']
    ring
  rw [ht]
  field_simp [hn, (pitch_pos n).ne']
  ring

/-- Long-wave limit after removing the measured linear sound propagation. -/
theorem cubic_frequency_limit {l r s : ℝ} (hs : IsolatedSlope l r s) (hl : 0 < l) :
    Tendsto (fun n => (omega l r s n - Real.sqrt (6*s)*pitch n) / pitch n^3)
      atTop (𝓝 (cubicFrequency s)) := by
  have hs₀ := lt_trans hl hs.interior.1
  have hp : 0 < Real.sqrt (6*s) := by positivity
  have hden : Tendsto (fun n => omega l r s n / pitch n + Real.sqrt (6*s)) atTop
      (𝓝 (2*Real.sqrt (6*s))) := by
    have ht := (acoustic_phase_speed hs hl).add_const (Real.sqrt (6*s))
    simpa only [omega, add_comm, two_mul] using ht
  have hnon : 2*Real.sqrt (6*s) ≠ 0 := by positivity
  have hev := hden.eventually (isOpen_ne.mem_nhds hnon)
  have h := (squared_frequency_correction hs hl).div hden hnon
  apply h.congr'
  filter_upwards [hev] with n hn
  have hz := (pitch_pos n).ne'
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6*s)
  apply (div_eq_iff hn).2
  field_simp [hz]
  nlinarith only [congrArg (fun x : ℝ => x * pitch n^2) hsq]

end

end C19KdV
