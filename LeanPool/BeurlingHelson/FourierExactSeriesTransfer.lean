/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.UniformPhaseLift
public import LeanPool.BeurlingHelson.FourierMeasureGates
public import LeanPool.BeurlingHelson.PhaseDefectBridge
public import LeanPool.BeurlingHelson.M8Exponent
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.Floor

/-! # Spectral measures of absolutely convergent series -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierExactSeriesTransfer
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierHitCover FourierM8Exponent

/-- Exact finite positive measure from an absolutely summable Fourier series.
No finite truncation or near-unit error is introduced. -/
def spectralMeasure (c : ℤ → ℂ) : Measure ℝ :=
  Measure.sum (fun k : ℤ => ENNReal.ofReal ‖c k‖ • Measure.dirac (k:ℝ))

/-- The unit phase `c n / ‖c n‖` of the coefficient at `n = ⌊x⌋`, which is zero when `c n = 0`. -/
def spectralPhase (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  c (Int.floor x) / (‖c (Int.floor x)‖:ℂ)

theorem spectralPhase_measurable (c : ℤ → ℂ) : Measurable (spectralPhase c) :=
  (measurable_of_countable (fun k : ℤ => c k / (‖c k‖:ℂ))).comp Int.measurable_floor

theorem spectralPhase_norm (c : ℤ → ℂ) (x : ℝ) : ‖spectralPhase c x‖≤1 := by
  unfold spectralPhase
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h : ‖c (Int.floor x)‖=0
  · simp [h]
  · rw [div_self h]

theorem spectralMeasure_mass (c : ℤ → ℂ) (hs : Summable (fun k => ‖c k‖)) :
    spectralMeasure c Set.univ = ENNReal.ofReal (∑' k,‖c k‖) := by
  rw [spectralMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) hs).symm

theorem spectralMeasure_finite (c : ℤ → ℂ) (hs : Summable (fun k => ‖c k‖)) :
    IsFiniteMeasure (spectralMeasure c) :=
  ⟨by rw [spectralMeasure_mass c hs]; exact ENNReal.ofReal_lt_top⟩

theorem spectralMeasure_transform (c : ℤ → ℂ) (t : ℝ) :
    maskedFourier (spectralMeasure c) (spectralPhase c) (fun _=>1) t =
      ∑' k, c k * χ t (k:ℝ) := by
  unfold maskedFourier spectralMeasure
  rw [integral_sum_dirac (fun _=>ENNReal.ofReal_ne_top)]
  congr with k
  simp only [ENNReal.toReal_ofReal (norm_nonneg _),Complex.real_smul, mul_one,
    spectralPhase,Int.floor_intCast]
  by_cases h : c k=0
  · simp [h]
  · have hn : (‖c k‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

theorem norm_sum_ge_one (c : ℤ → ℂ) (hs : Summable (fun k => ‖c k‖))
    (hu : ‖∑' k, c k * χ 0 (k : ℝ)‖ = 1) : 1≤∑' k,‖c k‖ := by
  have hnorm : ∀ k, ‖c k * χ 0 (k:ℝ)‖=‖c k‖ := by intro k; rw [norm_mul,χ_norm,mul_one]
  have hsum : Summable (fun k=>‖c k*χ 0 (k:ℝ)‖) := by simpa only [hnorm] using hs
  have hh := norm_tsum_le_tsum_norm hsum
  simpa only [hu,hnorm] using hh

/-- An exact real-line phase theorem with a measure mass bound implies the
individual-power bound for a Fourier series directly. The analytic theorem
is a visible hypothesis here. No near-unit theorem or truncation is needed. -/
theorem individual_power_bound (C : ℝ) (hC : 1 ≤ C)
    (real_line : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (M : ℝ)
      (p : ℝ → ℝ), 1 ≤ M → ν Set.univ ≤ ENNReal.ofReal M →
      Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → UniformContinuous p →
      (∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x) →
      (∀ t, Real.log (2 + phaseDefect p t) ≤ C * M ^ 8 * (Real.log (2 * M)) ^ 2))
    (p : ℝ → ℝ) (hp : UniformContinuous p) (t : ℝ)
    (n : ℕ)
    (c : ℤ → ℂ) (hs : Summable (fun k => ‖c k‖))
    (hFourier : ∀ x, phaseExp ((n : ℝ) * p x) = ∑' k, c k * χ x (k : ℝ))
    (hLarge : Real.exp 1 ≤ Real.log (2 + (n : ℝ) * phaseDefect p t)) :
    Real.log (2+(n:ℝ)*phaseDefect p t) /
      (4*C*(Real.log (Real.log (2+(n:ℝ)*phaseDefect p t)))^2) ≤ (∑' k,‖c k‖)^8 := by
  let ν := spectralMeasure c
  let : IsFiniteMeasure ν := spectralMeasure_finite c hs
  let M := ∑' k,‖c k‖
  have hM : 1≤M :=
      norm_sum_ge_one c hs (by rw [←hFourier 0]; unfold phaseExp; rw [Complex.norm_exp]; simp)
  have hm : ν Set.univ≤ENNReal.ofReal M := le_of_eq (spectralMeasure_mass c hs)
  have hphase : ∀ x, phaseExp ((n:ℝ)*p x)=maskedFourier ν (spectralPhase c) (fun _=>1) x := by
    intro x
    rw [hFourier,spectralMeasure_transform]
  have h := real_line ν (spectralPhase c) M (fun x=>(n:ℝ)*p x) hM hm
    (spectralPhase_measurable c) (spectralPhase_norm c) (uniform_scaled p hp (n:ℝ)) hphase t
  rw [defect_scale p hp,abs_of_nonneg (Nat.cast_nonneg n)] at h
  exact invert_m8 M C _ hM hC hLarge h

/-- For any nonaffine lift, the same positive phase defect is used for
every integer power admitting an absolutely summable series. -/
theorem every_power_conditional (C : ℝ) (hC : 1 ≤ C)
    (real_line : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (M : ℝ)
      (p : ℝ → ℝ), 1 ≤ M → ν Set.univ ≤ ENNReal.ofReal M →
      Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → UniformContinuous p →
      (∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x) →
      (∀ t, Real.log (2 + phaseDefect p t) ≤ C * M ^ 8 * (Real.log (2 * M)) ^ 2))
    (p : ℝ → ℝ) (hp : UniformContinuous p)
    (hna : ¬∃ a b : ℝ,∀ x,p x=a*x+b) :
    ∃ d>0,∀ (n : ℕ) (c : ℤ→ℂ), Summable (fun k=>‖c k‖) →
      (∀ x,phaseExp ((n:ℝ)*p x)=∑' k,c k*χ x (k:ℝ)) →
      Real.exp 1≤Real.log (2+(n:ℝ)*d) →
      Real.log (2+(n:ℝ)*d)/(4*C*(Real.log (Real.log (2+(n:ℝ)*d)))^2) ≤
        (∑' k,‖c k‖)^8 := by
  obtain ⟨t,ht⟩ := nonaffine_positive_defect p hp hna
  refine ⟨phaseDefect p t,ht,?_⟩
  intro n c hs hf hl
  exact individual_power_bound C hC real_line p hp t n c hs hf hl

end FourierExactSeriesTransfer

end
end FourierBank
