/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Waveforms
public import Mathlib.Tactic.Linarith

/-!
# Fundamental periods with a phase offset

Taking a real part can lose all the samples of a nonzero complex tone. The
period transfer for discrete cosines therefore assumes a nonzero sequence.
-/

@[expose] public section

namespace SignalProcessingLib

open Real

noncomputable section

/-- Real cosine of angular frequency `ω` and initial phase `φ`. -/
def ctCosine (ω φ : ℝ) : CTSignal ℝ := fun t => cos (ω * t + φ)

/-- Discrete cosine with angular increment `Ω` and phase `φ`. -/
def dtCosine (Ω φ : ℝ) : DTSignal ℝ := fun n => ctCosine Ω φ n

theorem sample_ctCosine (ω φ τ : ℝ) :
    sample τ (ctCosine ω φ) = dtCosine (ω * τ) φ := by
  funext n
  simp only [sample, ctCosine, dtCosine, mul_comm, mul_assoc]

theorem ctCosine_shift (ω φ d : ℝ) :
    shift d (ctCosine ω φ) = ctCosine ω (φ - ω * d) := by
  funext t
  simp only [shift, ctCosine]
  congr 1
  ring

theorem dtCosine_shift (Ω φ : ℝ) (d : ℤ) :
    shift d (dtCosine Ω φ) = dtCosine Ω (φ - Ω * d) := by
  funext n
  simp only [shift, dtCosine, ctCosine, Int.cast_sub]
  congr 1
  ring

private theorem period_of_cosine_pair {a b : ℝ} (ha : cos a ≠ 0)
    (h₁ : cos (a + b) = cos a) (h₂ : cos (a - b) = cos a) : cos b = 1 := by
  rw [cos_add] at h₁
  rw [cos_sub] at h₂
  apply mul_left_cancel₀ ha
  linarith

private theorem cosine_turn (a b : ℝ) (hb : cos b = 1) : cos (a + b) = cos a := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff b).mp hb
  rw [← hk, Real.cos_add_int_mul_two_pi]

theorem periodic_ctCosine_iff {ω : ℝ} (hω : ω ≠ 0) (φ T : ℝ) :
    Function.Periodic (ctCosine ω φ) T ↔ Function.Periodic (ctTone ω) T := by
  have he : Function.Periodic (ctTone ω) T ↔ cos (ω * T) = 1 := by
    rw [periodic_ctTone_iff, Real.cos_eq_one_iff]
    exact exists_congr fun _ => eq_comm
  rw [he]
  constructor
  · intro h
    have hp := h (-φ / ω)
    simpa only [ctCosine, mul_add, mul_div_cancel₀ _ hω, add_right_comm (-φ),
      neg_add_cancel, zero_add, cos_zero] using hp
  · intro h t
    simp only [ctCosine, mul_add, add_right_comm (ω * t) (ω * T)]
    exact cosine_turn _ _ h

/-- A signed angular frequency has period `2π / |ω|` away from zero. -/
theorem fundamentalPeriod_ctTone_abs {ω : ℝ} (hω : ω ≠ 0) :
    FundamentalPeriod (ctTone ω) (2 * π / |ω|) := by
  have hp (T : ℝ) : Function.Periodic (ctTone ω) T ↔ Function.Periodic (ctTone |ω|) T := by
    rcases hω.lt_or_gt with h | h
    · rw [abs_of_neg h, periodic_ctTone_iff, periodic_ctTone_iff, neg_mul]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨-k, by rw [Int.cast_neg, neg_mul, hk]⟩
      · rintro ⟨k, hk⟩
        exact ⟨-k, by rw [Int.cast_neg, neg_mul, ← hk, neg_neg]⟩
    · rw [abs_of_pos h]
  simp only [FundamentalPeriod, hp]
  exact fundamentalPeriod_ctTone (abs_pos.mpr hω)

theorem fundamentalPeriod_ctCosine {ω : ℝ} (hω : ω ≠ 0) (φ : ℝ) :
    FundamentalPeriod (ctCosine ω φ) (2 * π / |ω|) := by
  simp only [FundamentalPeriod, periodic_ctCosine_iff hω]
  exact fundamentalPeriod_ctTone_abs hω

theorem periodic_dtCosine_iff {Ω φ : ℝ} (hx : dtCosine Ω φ ≠ 0) (N : ℤ) :
    Function.Periodic (dtCosine Ω φ) N ↔ Function.Periodic (dtTone Ω) N := by
  have he : Function.Periodic (dtTone Ω) N ↔ cos (Ω * N) = 1 := by
    rw [periodic_dtTone_iff, Real.cos_eq_one_iff]
    exact exists_congr fun _ => eq_comm
  rw [he]
  constructor
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, dtCosine Ω φ n ≠ 0 := by
      by_contra! hz
      exact hx (funext hz)
    apply period_of_cosine_pair (a := Ω * n + φ) hn
    · simpa only [dtCosine, ctCosine, Int.cast_add, mul_add,
        add_right_comm (Ω * n) (Ω * N)] using h n
    · simpa only [dtCosine, ctCosine, Int.cast_sub, mul_sub,
        sub_add_eq_add_sub] using h.sub_eq n
  · intro h n
    simp only [dtCosine, ctCosine, Int.cast_add, mul_add, add_right_comm (Ω * n) (Ω * N)]
    exact cosine_turn _ _ h

theorem fundamentalPeriod_dtCosine {Ω φ : ℝ} {q : ℚ} (hx : dtCosine Ω φ ≠ 0)
    (hq : Ω / (2 * π) = (q : ℝ)) : FundamentalPeriod (dtCosine Ω φ) (q.den : ℤ) := by
  simp only [FundamentalPeriod, periodic_dtCosine_iff hx]
  exact fundamentalPeriod_dtTone hq

/-- The only vanishing cosine sequences are quadrature samples of a multiple of π. -/
theorem dtCosine_zero_iff (Ω φ : ℝ) : dtCosine Ω φ = 0 ↔ cos φ = 0 ∧ sin Ω = 0 := by
  constructor
  · intro h
    have h₀ : cos φ = 0 := by simpa [dtCosine, ctCosine] using congrFun h 0
    have h₁ := congrFun h 1
    have hs : sin φ ≠ 0 := by
      intro hφ
      have := sin_sq_add_cos_sq φ
      simp [hφ, h₀] at this
    simpa [dtCosine, ctCosine, cos_add, h₀, hs] using And.intro h₀ h₁
  · rintro ⟨hc, hs⟩
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    funext n
    have hn : Ω * n = ((k * n : ℤ) : ℝ) * π := by rw [← hk, Int.cast_mul]; ring
    simp only [dtCosine, ctCosine, hn, cos_add, hc, Real.sin_int_mul_pi,
      zero_mul, mul_zero, sub_zero, Pi.zero_apply]

/-- A constant sequence, including the zero sequence, has least positive period one. -/
theorem fundamentalPeriod_constant_dt {V : Type*} (v : V) :
    FundamentalPeriod (fun _ : ℤ => v) 1 :=
  ⟨by decide, fun _ => rfl, fun N hN _ => by omega⟩

theorem periodic_dtCosine_iff_rational (Ω φ : ℝ) :
    IsPeriodic (dtCosine Ω φ) ↔ ∃ q : ℚ, Ω / (2 * π) = (q : ℝ) := by
  by_cases h : dtCosine Ω φ = 0
  · have hs := ((dtCosine_zero_iff Ω φ).mp h).2
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    constructor
    · intro _
      refine ⟨k / 2, ?_⟩
      push_cast
      rw [← hk]
      field_simp
    · intro _
      rw [h]
      exact ⟨1, by decide, fun _ => rfl⟩
  · rw [← periodic_dtTone_iff_rational]
    simp only [IsPeriodic, periodic_dtCosine_iff h]

end

end SignalProcessingLib
