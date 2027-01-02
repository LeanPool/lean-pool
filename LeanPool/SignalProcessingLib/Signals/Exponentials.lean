/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Complex tones, angular frequency and aliasing

Both frequencies are angular. Continuous time uses radians per unit time.
Discrete time uses radians per sample. Periods in discrete time are integers.
-/

@[expose] public section

namespace SignalProcessingLib

open Real

noncomputable section

/-- A unit complex exponential of angular frequency `ω`. -/
def ctTone (ω : ℝ) : CTSignal ℂ := fun t => Complex.exp ((ω * t : ℝ) * Complex.I)

/-- A sampled complex exponential with angular increment `Ω`. -/
def dtTone (Ω : ℝ) : DTSignal ℂ := fun n => ctTone Ω n

@[simp] theorem ctTone_zero (ω : ℝ) : ctTone ω 0 = 1 := by simp [ctTone]

@[simp] theorem ctTone_norm (ω t : ℝ) : ‖ctTone ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem dtTone_norm (Ω : ℝ) (n : ℤ) : ‖dtTone Ω n‖ = 1 :=
  ctTone_norm _ _

theorem ctTone_re (ω t : ℝ) : (ctTone ω t).re = Real.cos (ω * t) :=
  Complex.exp_ofReal_mul_I_re _

theorem ctTone_im (ω t : ℝ) : (ctTone ω t).im = Real.sin (ω * t) :=
  Complex.exp_ofReal_mul_I_im _

theorem ctTone_add (ω s t : ℝ) : ctTone ω (s + t) = ctTone ω s * ctTone ω t := by
  simp only [ctTone, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem ctTone_shift (ω d t : ℝ) :
    shift d (ctTone ω) t = ctTone ω t * ctTone ω (-d) := by
  rw [shift, sub_eq_add_neg, ctTone_add]

theorem dtTone_add (Ω : ℝ) (n m : ℤ) :
    dtTone Ω (n + m) = dtTone Ω n * dtTone Ω m := by
  simp only [dtTone, Int.cast_add, ctTone_add]

theorem sample_ctTone (ω τ : ℝ) : sample τ (ctTone ω) = dtTone (ω * τ) := by
  funext n
  simp only [sample, dtTone, ctTone, mul_comm, mul_assoc]

theorem ctTone_eq_one_iff (ω t : ℝ) :
    ctTone ω t = 1 ↔ ∃ k : ℤ, ω * t = k * (2 * π) := by
  rw [ctTone, Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  rw [← mul_assoc (k : ℂ), mul_left_inj' Complex.I_ne_zero]
  norm_cast

theorem periodic_ctTone_iff (ω T : ℝ) :
    Function.Periodic (ctTone ω) T ↔ ∃ k : ℤ, ω * T = k * (2 * π) := by
  rw [← ctTone_eq_one_iff]
  constructor
  · intro h
    simpa using h 0
  · intro h t
    rw [ctTone_add, h, mul_one]

/-- At positive frequency the least positive period is the reciprocal frequency in Hz. -/
theorem fundamentalPeriod_ctTone {ω : ℝ} (hω : 0 < ω) :
    FundamentalPeriod (ctTone ω) (2 * π / ω) := by
  refine ⟨by positivity, (periodic_ctTone_iff _ _).2 ⟨1, ?_⟩, ?_⟩
  · rw [Int.cast_one, one_mul, mul_div_cancel₀ _ hω.ne']
  · intro T hT hp
    obtain ⟨k, hk⟩ := (periodic_ctTone_iff _ _).1 hp
    have hkpos : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ mul_pos hω hT) Real.two_pi_pos.le
    have hki : (0 : ℤ) < k := by exact_mod_cast hkpos
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    rw [div_le_iff₀ hω, mul_comm T, hk]
    exact le_mul_of_one_le_left Real.two_pi_pos.le hk1

/-- A constant continuous-time signal has no least positive period. -/
theorem constant_no_fundamental_ct {V : Type*} (v : V) (T : ℝ) :
    ¬ FundamentalPeriod (fun _ : ℝ => v) T := by
  rintro ⟨hT, _, hmin⟩
  exact (not_le_of_gt (half_lt_self hT)) (hmin (T / 2) (half_pos hT) (fun _ => rfl))

theorem periodic_dtTone_iff (Ω : ℝ) (N : ℤ) :
    Function.Periodic (dtTone Ω) N ↔ ∃ k : ℤ, Ω * N = k * (2 * π) := by
  rw [← ctTone_eq_one_iff]
  constructor
  · intro h
    simpa [dtTone] using h 0
  · intro h n
    rw [dtTone_add, show dtTone Ω N = 1 from h, mul_one]

/-- The normalized angular increment of a periodic sequence is rational, and conversely. -/
theorem periodic_dtTone_iff_rational (Ω : ℝ) :
    IsPeriodic (dtTone Ω) ↔ ∃ q : ℚ, Ω / (2 * π) = (q : ℝ) := by
  constructor
  · rintro ⟨N, hN, hp⟩
    obtain ⟨k, hk⟩ := (periodic_dtTone_iff _ _).1 hp
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    refine ⟨(k : ℚ) / (N : ℚ), ?_⟩
    push_cast
    exact (div_eq_div_iff Real.two_pi_pos.ne' hn).2 hk
  · rintro ⟨q, hq⟩
    refine ⟨q.den, by exact_mod_cast q.den_pos, (periodic_dtTone_iff _ _).2 ⟨q.num, ?_⟩⟩
    rw [Rat.cast_def] at hq
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    push_cast
    exact (div_eq_div_iff Real.two_pi_pos.ne' hd).1 hq

/-- For a normalized rational frequency, the reduced denominator is the fundamental period. -/
theorem fundamentalPeriod_dtTone {Ω : ℝ} {q : ℚ} (hq : Ω / (2 * π) = (q : ℝ)) :
    FundamentalPeriod (dtTone Ω) (q.den : ℤ) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def] at hq
  have hω := (div_eq_div_iff Real.two_pi_pos.ne' hd).1 hq
  refine ⟨by exact_mod_cast q.den_pos, (periodic_dtTone_iff _ _).2 ⟨q.num, ?_⟩, ?_⟩
  · push_cast
    exact hω
  · intro N hN hp
    obtain ⟨k, hk⟩ := (periodic_dtTone_iff _ _).1 hp
    have hprod : (q.num : ℝ) * N = (k : ℝ) * q.den := by
      apply mul_left_inj' Real.two_pi_pos.ne' |>.mp
      calc
        (q.num : ℝ) * N * (2 * π) = (q.num * (2 * π)) * N := by ring
        _ = (k : ℝ) * q.den * (2 * π) := by rw [← hω, mul_right_comm, hk]; ring
    have hint : q.num * N = k * (q.den : ℤ) := by exact_mod_cast hprod
    have habs := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hdiv : q.den ∣ q.num.natAbs * N.natAbs := by
      rw [habs]
      exact dvd_mul_left _ _
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hN.ne')
      (q.reduced.symm.dvd_of_dvd_mul_left hdiv)
    have hle' : (q.den : ℤ) ≤ N.natAbs := by exact_mod_cast hle
    simpa [Int.natAbs_of_nonneg hN.le] using hle'

/-- Two discrete tones coincide exactly at angular frequencies differing by whole turns. -/
theorem dtTone_eq_iff (Ω Ω' : ℝ) :
    dtTone Ω = dtTone Ω' ↔ ∃ k : ℤ, Ω - Ω' = k * (2 * π) := by
  have point (n : ℤ) :
      dtTone Ω n = dtTone Ω' n ↔ ctTone (Ω - Ω') n = 1 := by
    simp only [dtTone, ctTone, sub_mul, Complex.ofReal_sub, Complex.exp_sub]
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).symm
  constructor
  · intro h
    simpa only [Int.cast_one, mul_one] using
      (ctTone_eq_one_iff _ _).1 ((point 1).1 (congrFun h 1))
  · rintro ⟨k, hk⟩
    funext n
    apply (point n).2
    refine (ctTone_eq_one_iff _ _).2 ⟨k * n, ?_⟩
    rw [hk, Int.cast_mul]
    ring

theorem sampled_tones_eq_iff (ω ν τ : ℝ) :
    sample τ (ctTone ω) = sample τ (ctTone ν) ↔
      ∃ k : ℤ, (ω - ν) * τ = k * (2 * π) := by
  rw [sample_ctTone, sample_ctTone, dtTone_eq_iff, sub_mul]

end

end SignalProcessingLib
