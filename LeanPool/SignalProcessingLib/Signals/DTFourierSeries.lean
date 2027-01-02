/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Exponentials
public import LeanPool.SignalProcessingLib.Signals.PeriodicPower
public import LeanPool.SignalProcessingLib.Signals.Symmetry
public import LeanPool.SignalProcessingLib.Signals.DiscreteImpulse
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Discrete-Time Fourier Series (Oppenheim §§ 3.6–3.7, Table 3.2)

This module formalizes discrete-time Fourier series (DTFS) for `N`-periodic
sequences, exact finite-sum orthogonality and inversion, Table 3.2 properties
(linearity, shift, modulation, reflection, conjugation, symmetry, first
difference, periodic convolution, multiplication), exact Parseval's relation,
and worked examples (periodic impulse train and periodic square wave).
-/

@[expose] public section

open Filter Topology

namespace SignalProcessingLib

/-- Discrete-time fundamental frequency `2π / N` for period `N`. -/
noncomputable def dtFundamentalFreq (N : ℕ) : ℝ := 2 * Real.pi / N

/-- `k`-th discrete-time Fourier series coefficient of an `N`-periodic signal
`x` (Oppenheim eq. 3.95). -/
noncomputable def dtFourierCoeff (N : ℕ) (x : DTSignal ℂ) (k : ℤ) : ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) *
    ∑ n ∈ Finset.range N, x (n : ℤ) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))

/-- Discrete-time Fourier synthesis from `N`-periodic coefficients `a`
(Oppenheim eq. 3.94). -/
noncomputable def dtFourierSynth (N : ℕ) (a : ℤ → ℂ) : DTSignal ℂ :=
  fun n => ∑ k ∈ Finset.range N, a (k : ℤ) * dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) n

/-- Discrete-time periodic convolution of `N`-periodic sequences (Table 3.2). -/
noncomputable def dtPeriodicConv (N : ℕ) (x y : DTSignal ℂ) : DTSignal ℂ :=
  fun n => ∑ r ∈ Finset.range N, x (r : ℤ) * y (n - (r : ℤ))

/-- Discrete-time periodic impulse train `∑_m δ[n - mN]` (Oppenheim Example 3.11). -/
def dtImpulseTrain (N : ℕ) : DTSignal ℂ :=
  fun n => if (N : ℤ) ∣ n then 1 else 0

/-- Discrete-time `N`-periodic square wave taking value `1` on `-N₁ ≤ n ≤ N₁`
modulo `N` and `0` elsewhere (Oppenheim Example 3.12). -/
def dtPeriodicPulse (N N₁ : ℕ) : DTSignal ℂ :=
  fun n => if n % (N : ℤ) ≤ (N₁ : ℤ) ∨ (N : ℤ) - (N₁ : ℤ) ≤ n % (N : ℤ) then 1 else 0

@[simp]
lemma conj_dtTone (Ω : ℝ) (n : ℤ) : star (dtTone Ω n) = dtTone (-Ω) n := by
  simp only [dtTone, ctTone, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [mul_assoc]

lemma dtTone_mul_conj_dtTone (Ω₁ Ω₂ : ℝ) (n : ℤ) :
    dtTone Ω₁ n * star (dtTone Ω₂ n) = dtTone (Ω₁ - Ω₂) n := by
  rw [conj_dtTone]
  simp only [dtTone, ctTone, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
lemma dtTone_mul_dtTone_neg (Ω₁ Ω₂ : ℝ) (n : ℤ) :
    dtTone Ω₁ n * dtTone (-Ω₂) n = dtTone (Ω₁ - Ω₂) n := by
  simpa using dtTone_mul_conj_dtTone Ω₁ Ω₂ n

lemma dtTone_harmonic_eq_zpow (k : ℤ) {N : ℕ} (n : ℤ) :
    dtTone ((k : ℝ) * dtFundamentalFreq N) n =
      (Complex.exp (((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I)) ^ n := by
  simp only [dtTone, ctTone]
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

lemma dtTone_harmonic_eq_npow (k : ℤ) {N : ℕ} (n : ℕ) :
    dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ) =
      (Complex.exp (((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I)) ^ n := by
  rw [dtTone_harmonic_eq_zpow k (n : ℤ), zpow_natCast]

lemma dtTone_harmonic_swap (k n : ℤ) (N : ℕ) :
    dtTone ((k : ℝ) * dtFundamentalFreq N) n = dtTone ((n : ℝ) * dtFundamentalFreq N) k := by
  simp only [dtTone, ctTone]
  congr 1
  push_cast
  ring

lemma dtTone_harmonic_periodic_time (k : ℤ) {N : ℕ} (hN : N ≠ 0) :
    Function.Periodic (dtTone ((k : ℝ) * dtFundamentalFreq N)) (N : ℤ) := by
  intro n
  have hω : (k : ℝ) * dtFundamentalFreq N * ((n + (N : ℤ) : ℤ) : ℝ) =
      (k : ℝ) * dtFundamentalFreq N * (n : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    simp only [dtFundamentalFreq]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hN]
  simp only [dtTone, ctTone]
  rw [hω, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h2pi : Complex.exp (((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
    have hmul : (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2pi, mul_one]

lemma dtTone_harmonic_periodic_freq (n : ℤ) {N : ℕ} (hN : N ≠ 0) (k : ℤ) :
    dtTone (((k + (N : ℤ) : ℤ) : ℝ) * dtFundamentalFreq N) n =
      dtTone ((k : ℝ) * dtFundamentalFreq N) n := by
  rw [dtTone_harmonic_swap, dtTone_harmonic_swap k]
  exact dtTone_harmonic_periodic_time n hN k

/-- DTFS coefficients `a_k = dtFourierCoeff N x k` are always `N`-periodic in `k`. -/
theorem dtFourierCoeff_periodic {N : ℕ} (hN : N ≠ 0) (x : DTSignal ℂ) :
    Function.Periodic (dtFourierCoeff N x) (N : ℤ) := by
  intro k
  unfold dtFourierCoeff
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dtTone_harmonic_periodic_freq (n : ℤ) hN k]

/-- DTFS synthesis `dtFourierSynth N a` is always `N`-periodic in time `n`. -/
theorem dtFourierSynth_periodic {N : ℕ} (hN : N ≠ 0) (a : ℤ → ℂ) :
    Function.Periodic (dtFourierSynth N a) (N : ℤ) := by
  intro n
  unfold dtFourierSynth
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dtTone_harmonic_periodic_time (k : ℤ) hN n]

private lemma complex_exp_harmonic_eq_one_iff {N : ℕ} (hN : 0 < N) (k : ℤ) :
    Complex.exp (((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I) = 1 ↔ (N : ℤ) ∣ k := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hN0 : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne')
    have hmul' : ((k : ℂ) * (2 * ↑Real.pi / (N : ℂ))) * Complex.I =
        ((m : ℂ) * (2 * ↑Real.pi)) * Complex.I := by
      simp only [dtFundamentalFreq] at hm
      push_cast at hm
      linear_combination hm
    have h1 := mul_right_cancel₀ hI hmul'
    have h2 : (k : ℂ) / (N : ℂ) = (m : ℂ) := by
      field_simp [hpi, hN0] at h1
      apply (div_eq_iff hN0).mpr
      simpa [mul_comm] using h1
    have hcm : (k : ℂ) = (N : ℂ) * (m : ℂ) := by
      rw [(div_eq_iff hN0).mp h2, mul_comm]
      push_cast
      rfl
    exact_mod_cast hcm
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    simp only [dtFundamentalFreq]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Sum of one harmonic exponential over `[0, N)`: equals `N` when `N ∣ k` and `0` otherwise. -/
theorem dtTone_sum_period {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (∑ n ∈ Finset.range N, dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  set z : ℂ := Complex.exp (((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I)
  have hrew :
      (∑ n ∈ Finset.range N, dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
        ∑ n ∈ Finset.range N, z ^ n :=
    Finset.sum_congr rfl fun n _ => dtTone_harmonic_eq_npow k n
  rw [hrew]
  by_cases hdiv : (N : ℤ) ∣ k
  · have hz : z = 1 := (complex_exp_harmonic_eq_one_iff hN k).mpr hdiv
    simp [hz, hdiv]
  · have hz : z ≠ 1 := fun h => hdiv ((complex_exp_harmonic_eq_one_iff hN k).mp h)
    rw [geom_sum_eq hz]
    have hzN : z ^ N = 1 := by
      simp only [z, ← Complex.exp_natCast_mul]
      have harg : (N : ℂ) * (((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        simp only [dtFundamentalFreq]
        push_cast
        field_simp [Nat.cast_ne_zero.mpr hN.ne']
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hzN, sub_self, zero_div]
    simp [hdiv]

/-- Finite-sum orthogonality of discrete-time harmonics over `[0, N)`. -/
theorem dtTone_orthogonality {N : ℕ} (hN : 0 < N) (m k : ℤ) :
    ((1 / (N : ℝ) : ℝ) : ℂ) *
      (∑ n ∈ Finset.range N,
        dtTone ((m : ℝ) * dtFundamentalFreq N) (n : ℤ) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) =
      if (N : ℤ) ∣ (m - k) then 1 else 0 := by
  have heq :
      (∑ n ∈ Finset.range N,
        dtTone ((m : ℝ) * dtFundamentalFreq N) (n : ℤ) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) =
      ∑ n ∈ Finset.range N, dtTone (((m - k : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [dtTone_mul_conj_dtTone]
    congr 1
    push_cast
    ring
  rw [heq, dtTone_sum_period hN (m - k)]
  by_cases hdiv : (N : ℤ) ∣ (m - k)
  · have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [hdiv, hNC]
  · simp [hdiv]

/-- Helper: shifting a sum over `Finset.range N` by any offset `n₀ : ℤ` preserves
the sum for any `N`-periodic function. -/
theorem periodic_sum_shift {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 0 < N)
    {f : ℤ → M} (hf : Function.Periodic f (N : ℤ)) (n₀ : ℤ) :
    (∑ r ∈ Finset.range N, f (n₀ + (r : ℤ))) = ∑ n ∈ Finset.range N, f (n : ℤ) := by
  have hmod : ∀ r ∈ Finset.range N,
      f (n₀ + (r : ℤ)) = f ((n₀ + (r : ℤ)) % (N : ℤ)) := by
    intro r _
    have hdiv : (n₀ + (r : ℤ)) / (N : ℤ) * (N : ℤ) + (n₀ + (r : ℤ)) % (N : ℤ) =
        n₀ + (r : ℤ) := by
      linarith [Int.emod_def (n₀ + (r : ℤ)) (N : ℤ)]
    have hper : f ((n₀ + (r : ℤ)) % (N : ℤ) + ((n₀ + (r : ℤ)) / (N : ℤ)) * (N : ℤ)) =
        f ((n₀ + (r : ℤ)) % (N : ℤ)) :=
      (hf.int_mul ((n₀ + (r : ℤ)) / (N : ℤ))) ((n₀ + (r : ℤ)) % (N : ℤ))
    have hsum : (n₀ + (r : ℤ)) % (N : ℤ) + ((n₀ + (r : ℤ)) / (N : ℤ)) * (N : ℤ) =
        n₀ + (r : ℤ) := by linarith
    rw [hsum] at hper
    exact hper
  rw [Finset.sum_congr rfl hmod]
  refine Finset.sum_bij
    (fun r _ => Int.toNat ((n₀ + (r : ℤ)) % (N : ℤ)))
    (fun r _ => ?_)
    (fun r₁ hr₁ r₂ hr₂ h => ?_)
    (fun n hn => ?_)
    (fun r _ => ?_)
  · rw [Finset.mem_range]
    have hpos : (0 : ℤ) ≤ (n₀ + (r : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (n₀ + (r : ℤ)) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  · rw [Finset.mem_range] at hr₁ hr₂
    have hpos₁ : 0 ≤ (n₀ + (r₁ : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have hpos₂ : 0 ≤ (n₀ + (r₂ : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have heq : (n₀ + (r₁ : ℤ)) % (N : ℤ) = (n₀ + (r₂ : ℤ)) % (N : ℤ) := by omega
    have hmod_r : ((r₁ : ℤ) - (r₂ : ℤ)) % (N : ℤ) = 0 := by
      have h1 : (n₀ + (r₁ : ℤ) - (n₀ + (r₂ : ℤ))) % (N : ℤ) = 0 := by
        rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
      simpa [add_sub_add_left_eq_sub] using h1
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmod_r
    have hm0 : m = 0 := by nlinarith
    subst hm0
    omega
  · rw [Finset.mem_range] at hn
    refine ⟨Int.toNat (((n : ℤ) - n₀) % (N : ℤ)), Finset.mem_range.mpr ?_, ?_⟩
    · have hlt := Int.emod_lt_of_pos ((n : ℤ) - n₀) (by omega : (0 : ℤ) < N)
      omega
    · have hpos := Int.emod_nonneg ((n : ℤ) - n₀) (by omega : (N : ℤ) ≠ 0)
      have hcoe : ((Int.toNat (((n : ℤ) - n₀) % (N : ℤ)) : ℕ) : ℤ) =
          ((n : ℤ) - n₀) % (N : ℤ) := Int.toNat_of_nonneg hpos
      rw [hcoe, Int.add_emod_emod, show n₀ + ((n : ℤ) - n₀) = (n : ℤ) by ring,
        Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega)]
      exact Int.toNat_natCast n
  · have hpos := Int.emod_nonneg (n₀ + (r : ℤ)) (by omega : (N : ℤ) ≠ 0)
    rw [Int.toNat_of_nonneg hpos]

/-- For an `N`-periodic signal `x`, the DTFS coefficient sum can be taken over
any `N` consecutive integers `[n₀, n₀ + N)`. -/
theorem dtFourierCoeff_sum_shift {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (k n₀ : ℤ) :
    dtFourierCoeff N x k =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ r ∈ Finset.range N,
          x (n₀ + (r : ℤ)) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n₀ + (r : ℤ))) := by
  have hper : Function.Periodic
      (fun n => x n * star (dtTone ((k : ℝ) * dtFundamentalFreq N) n)) (N : ℤ) := by
    intro n
    dsimp only
    rw [hx n, (dtTone_harmonic_periodic_time k hN.ne') n]
  unfold dtFourierCoeff
  congr 1
  exact (periodic_sum_shift hN hper n₀).symm

/-- Exact DTFS synthesis inversion (Oppenheim eq. 3.94): if `x` is
`N`-periodic (`0 < N`), then synthesizing from `dtFourierCoeff N x` recovers `x`. -/
theorem dtFourierSynth_dtFourierCoeff {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (n : ℤ) :
    dtFourierSynth N (dtFourierCoeff N x) n = x n := by
  unfold dtFourierSynth dtFourierCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range N,
      (∑ k ∈ Finset.range N,
        ((1 / (N : ℝ) : ℝ) : ℂ) *
          (x (m : ℤ) * star (dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) (m : ℤ))) *
          dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) n) =
        x (m : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            dtTone ((n : ℝ) * dtFundamentalFreq N) (k : ℤ) *
              star (dtTone (((m : ℤ) : ℝ) * dtFundamentalFreq N) (k : ℤ))) := by
    intro m _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dtTone_harmonic_swap (k : ℤ) n N, dtTone_harmonic_swap (k : ℤ) (m : ℤ) N]
    ring
  rw [Finset.sum_congr rfl hterm]
  have horth : ∀ m ∈ Finset.range N,
      x (m : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          dtTone ((n : ℝ) * dtFundamentalFreq N) (k : ℤ) *
            star (dtTone (((m : ℤ) : ℝ) * dtFundamentalFreq N) (k : ℤ))) =
        if (N : ℤ) ∣ (n - (m : ℤ)) then x n else 0 := by
    intro m _
    rw [dtTone_orthogonality hN n (m : ℤ)]
    by_cases hdiv : (N : ℤ) ∣ (n - (m : ℤ))
    · simp only [hdiv, ↓reduceIte, mul_one]
      obtain ⟨q, hq⟩ := hdiv
      have hnq : n = (m : ℤ) + q * (N : ℤ) := by linarith
      have hper_q : x ((m : ℤ) + q * (N : ℤ)) = x (m : ℤ) := by
        simpa [smul_eq_mul] using (hx.int_mul q) (m : ℤ)
      rw [hnq, hper_q]
    · simp [hdiv]
  rw [Finset.sum_congr rfl horth]
  have hum : ∃! m ∈ Finset.range N, (N : ℤ) ∣ (n - (m : ℤ)) := by
    refine ⟨Int.toNat (n % (N : ℤ)), ⟨Finset.mem_range.mpr ?_, ?_⟩, fun m hm => ?_⟩
    · have hlt := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < N)
      omega
    · have hpos := Int.emod_nonneg n (by omega : (N : ℤ) ≠ 0)
      rw [Int.toNat_of_nonneg hpos]
      exact ⟨n / (N : ℤ), by linarith [Int.emod_def n (N : ℤ)]⟩
    · have hr := Finset.mem_range.mp hm.1
      have h2 : n % (N : ℤ) = (m : ℤ) % (N : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hm.2)
      rw [h2, Int.emod_eq_of_lt (Int.natCast_nonneg m) (by omega)]
      exact (Int.toNat_natCast m).symm
  obtain ⟨m₀, ⟨hm₀_mem, hm₀_dvd⟩, hm₀_uniq⟩ := hum
  have hsingle : (∑ m ∈ Finset.range N, if (N : ℤ) ∣ (n - (m : ℤ)) then x n else 0) =
      ∑ m ∈ Finset.range N, if m = m₀ then x n else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases heq : m = m₀
    · subst heq; simp [hm₀_dvd]
    · have hnd : ¬ ((N : ℤ) ∣ (n - (m : ℤ))) := fun hd => heq (hm₀_uniq m ⟨hm, hd⟩)
      simp [heq, hnd]
  rw [hsingle, Finset.sum_ite_eq' (Finset.range N) m₀ (fun _ => x n)]
  simp [hm₀_mem]

/-- Exact DTFS analysis inversion: for `N`-periodic coefficients `a` (`0 < N`),
`dtFourierCoeff N (dtFourierSynth N a) k = a k`. -/
theorem dtFourierCoeff_dtFourierSynth {N : ℕ} (hN : 0 < N) {a : ℤ → ℂ}
    (ha : Function.Periodic a (N : ℤ)) (k : ℤ) :
    dtFourierCoeff N (dtFourierSynth N a) k = a k := by
  unfold dtFourierCoeff dtFourierSynth
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range N,
      (∑ n ∈ Finset.range N,
        ((1 / (N : ℝ) : ℝ) : ℂ) *
          (a (m : ℤ) * dtTone (((m : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) *
            star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)))) =
        a (m : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N,
          dtTone (((m : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) *
            star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) := by
    intro m _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm]
  have horth : ∀ m ∈ Finset.range N,
      a (m : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N,
        dtTone (((m : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) =
        if (N : ℤ) ∣ ((m : ℤ) - k) then a k else 0 := by
    intro m _
    rw [dtTone_orthogonality hN (m : ℤ) k]
    by_cases hdiv : (N : ℤ) ∣ ((m : ℤ) - k)
    · simp only [hdiv, ↓reduceIte, mul_one]
      obtain ⟨q, hq⟩ := hdiv
      have hmk : (m : ℤ) = k + q * (N : ℤ) := by linarith
      have hper_q : a (k + q * (N : ℤ)) = a k := by
        simpa [smul_eq_mul] using (ha.int_mul q) k
      rw [hmk, hper_q]
    · simp [hdiv]
  rw [Finset.sum_congr rfl horth]
  have hum : ∃! m ∈ Finset.range N, (N : ℤ) ∣ ((m : ℤ) - k) := by
    refine ⟨Int.toNat (k % (N : ℤ)), ⟨Finset.mem_range.mpr ?_, ?_⟩, fun m hm => ?_⟩
    · have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < N)
      omega
    · have hpos := Int.emod_nonneg k (by omega : (N : ℤ) ≠ 0)
      rw [Int.toNat_of_nonneg hpos]
      refine ⟨-(k / (N : ℤ)), ?_⟩
      linarith [Int.emod_def k (N : ℤ)]
    · have hr := Finset.mem_range.mp hm.1
      have h2 : k % (N : ℤ) = (m : ℤ) % (N : ℤ) :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hm.2)).symm
      rw [h2, Int.emod_eq_of_lt (Int.natCast_nonneg m) (by omega)]
      exact (Int.toNat_natCast m).symm
  obtain ⟨m₀, ⟨hm₀_mem, hm₀_dvd⟩, hm₀_uniq⟩ := hum
  have hsingle : (∑ m ∈ Finset.range N, if (N : ℤ) ∣ ((m : ℤ) - k) then a k else 0) =
      ∑ m ∈ Finset.range N, if m = m₀ then a k else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases heq : m = m₀
    · subst heq; simp [hm₀_dvd]
    · have hnd : ¬ ((N : ℤ) ∣ ((m : ℤ) - k)) := fun hd => heq (hm₀_uniq m ⟨hm, hd⟩)
      simp [heq, hnd]
  rw [hsingle, Finset.sum_ite_eq' (Finset.range N) m₀ (fun _ => a k)]
  simp [hm₀_mem]

/-! ## Table 3.2: Properties of Discrete-Time Fourier Series -/

/-- Linearity (additivity) of DTFS coefficients. -/
theorem dtFourierCoeff_add (N : ℕ) (x y : DTSignal ℂ) (k : ℤ) :
    dtFourierCoeff N (fun n => x n + y n) k = dtFourierCoeff N x k + dtFourierCoeff N y k := by
  unfold dtFourierCoeff
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]

/-- Linearity (scaling) of DTFS coefficients. -/
theorem dtFourierCoeff_smul (N : ℕ) (c : ℂ) (x : DTSignal ℂ) (k : ℤ) :
    dtFourierCoeff N (fun n => c * x n) k = c * dtFourierCoeff N x k := by
  unfold dtFourierCoeff
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Time-shift property (Table 3.2). -/
theorem dtFourierCoeff_shift {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (n₀ k : ℤ) :
    dtFourierCoeff N (shift n₀ x) k =
      dtTone (-((k : ℝ) * dtFundamentalFreq N)) n₀ * dtFourierCoeff N x k := by
  rw [dtFourierCoeff_sum_shift hN (fun n => by
    simp only [shift]
    have : n + (N : ℤ) - n₀ = n - n₀ + (N : ℤ) := by ring
    rw [this, hx (n - n₀)]) k n₀]
  unfold dtFourierCoeff
  simp only [shift, add_sub_cancel_left]
  have hterm : ∀ r ∈ Finset.range N,
      x (r : ℤ) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n₀ + (r : ℤ))) =
        dtTone (-((k : ℝ) * dtFundamentalFreq N)) n₀ *
          (x (r : ℤ) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (r : ℤ))) := by
    intro r _
    rw [dtTone_add, star_mul, conj_dtTone, conj_dtTone]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- Frequency-shift (modulation) property (Table 3.2). -/
theorem dtFourierCoeff_modulate (N : ℕ) (x : DTSignal ℂ) (m k : ℤ) :
    dtFourierCoeff N (fun n => dtTone ((m : ℝ) * dtFundamentalFreq N) n * x n) k =
      dtFourierCoeff N x (k - m) := by
  unfold dtFourierCoeff
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hmul : dtTone ((m : ℝ) * dtFundamentalFreq N) (n : ℤ) *
      star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
      star (dtTone (((k - m : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ)) := by
    rw [conj_dtTone, conj_dtTone]
    simp only [dtTone, ctTone, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc dtTone ((m : ℝ) * dtFundamentalFreq N) (n : ℤ) * x (n : ℤ) *
        star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))
      = x (n : ℤ) * (dtTone ((m : ℝ) * dtFundamentalFreq N) (n : ℤ) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) := by ring
    _ = x (n : ℤ) * star (dtTone (((k - m : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ)) := by
        rw [hmul]

/-- Time-reversal property (Table 3.2):
`dtFourierCoeff N (reflect x) k = dtFourierCoeff N x (-k)`. -/
theorem dtFourierCoeff_reflect {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (k : ℤ) :
    dtFourierCoeff N (reflect x) k = dtFourierCoeff N x (-k) := by
  unfold dtFourierCoeff reflect
  congr 1
  have hper : Function.Periodic
      (fun m => x m * star (dtTone (((-k : ℤ) : ℝ) * dtFundamentalFreq N) m)) (N : ℤ) := by
    intro m
    dsimp only
    rw [hx m, (dtTone_harmonic_periodic_time (-k) hN.ne') m]
  have hrew : ∀ n ∈ Finset.range N,
      x (-(n : ℤ)) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
        x (-(n : ℤ)) * star (dtTone (((-k : ℤ) : ℝ) * dtFundamentalFreq N) (-(n : ℤ))) := by
    intro n _
    congr 1
    rw [conj_dtTone, conj_dtTone]
    simp only [dtTone, ctTone]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hrew]
  let g : ℤ → ℂ := fun m => x m * star (dtTone (((-k : ℤ) : ℝ) * dtFundamentalFreq N) m)
  change (∑ n ∈ Finset.range N, g (-(n : ℤ))) = ∑ n ∈ Finset.range N, g (n : ℤ)
  have hsplit : ∀ n ∈ Finset.range N,
      g (-(n : ℤ)) = g ((if n = 0 then 0 else N - n : ℕ) : ℤ) := by
    intro n hn
    rw [Finset.mem_range] at hn
    by_cases hn0 : n = 0
    · subst hn0; simp [g]
    · simp only [hn0, ↓reduceIte]
      have hcast : ((N - n : ℕ) : ℤ) = -(n : ℤ) + (N : ℤ) := by omega
      rw [hcast]
      exact (hper (-(n : ℤ))).symm
  rw [Finset.sum_congr rfl hsplit]
  refine Finset.sum_bij (fun n _ => if n = 0 then 0 else N - n)
    (fun n hn => Finset.mem_range.mpr (by rw [Finset.mem_range] at hn; split_ifs <;> omega))
    (fun n₁ hn₁ n₂ hn₂ h => by
      rw [Finset.mem_range] at hn₁ hn₂
      by_cases h1 : n₁ = 0 <;> by_cases h2 : n₂ = 0 <;>
        simp only [h1, h2, ↓reduceIte] at h <;> omega)
    (fun m hm => ⟨if m = 0 then 0 else N - m,
      Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; split_ifs <;> omega),
      by rw [Finset.mem_range] at hm; split_ifs <;> omega⟩)
    (fun _ _ => rfl)

/-- Conjugation property (Table 3.2). -/
theorem dtFourierCoeff_conj (N : ℕ) (x : DTSignal ℂ) (k : ℤ) :
    dtFourierCoeff N (fun n => star (x n)) k = star (dtFourierCoeff N x (-k)) := by
  unfold dtFourierCoeff
  have heq :
      (∑ n ∈ Finset.range N,
        star (x (n : ℤ)) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) =
      ∑ n ∈ Finset.range N,
        star (x (n : ℤ) * star (dtTone (((-k : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul, star_star, mul_comm]
    congr 1
    rw [conj_dtTone]
    congr 1
    simp
  rw [heq]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, map_sum]

/-- First-difference property (Table 3.2):
`dtFourierCoeff N (fun n => x n - x (n - 1)) k`. -/
theorem dtFourierCoeff_firstDiff {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (k : ℤ) :
    dtFourierCoeff N (fun n => x n - x (n - 1)) k =
      (1 - dtTone (-((k : ℝ) * dtFundamentalFreq N)) 1) * dtFourierCoeff N x k := by
  have hsub : (fun n => x n - x (n - 1)) = fun n => x n + (-1 : ℂ) * shift 1 x n := by
    ext n; simp [shift, sub_eq_add_neg]
  rw [hsub, dtFourierCoeff_add, dtFourierCoeff_smul, dtFourierCoeff_shift hN hx 1 k]
  ring

/-- Periodic convolution property (Table 3.2):
`dtFourierCoeff N (dtPeriodicConv N x y) k = N · a_k · b_k`. -/
theorem dtFourierCoeff_periodicConv {N : ℕ} (hN : 0 < N) {x y : DTSignal ℂ}
    (hy : Function.Periodic y (N : ℤ)) (k : ℤ) :
    dtFourierCoeff N (dtPeriodicConv N x y) k =
      (N : ℂ) * dtFourierCoeff N x k * dtFourierCoeff N y k := by
  unfold dtFourierCoeff dtPeriodicConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range N,
      (∑ n ∈ Finset.range N,
        x (r : ℤ) * y ((n : ℤ) - (r : ℤ)) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) =
        (x (r : ℤ) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (r : ℤ))) *
          ∑ m ∈ Finset.range N,
            y (m : ℤ) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (m : ℤ)) := by
    intro r _
    have hfact : ∀ n ∈ Finset.range N,
        x (r : ℤ) * y ((n : ℤ) - (r : ℤ)) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
          (x (r : ℤ) * star (dtTone ((k : ℝ) * dtFundamentalFreq N) (r : ℤ))) *
            (y (-(r : ℤ) + (n : ℤ)) *
              star (dtTone ((k : ℝ) * dtFundamentalFreq N) (-(r : ℤ) + (n : ℤ)))) := by
      intro n _
      have hsplit : dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ) =
          dtTone ((k : ℝ) * dtFundamentalFreq N) (r : ℤ) *
            dtTone ((k : ℝ) * dtFundamentalFreq N) (-(r : ℤ) + (n : ℤ)) := by
        rw [← dtTone_add]
        congr 1
        ring
      rw [hsplit, star_mul, show -(r : ℤ) + (n : ℤ) = (n : ℤ) - (r : ℤ) by ring]
      ring
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
    congr 1
    have hper : Function.Periodic
        (fun m => y m * star (dtTone ((k : ℝ) * dtFundamentalFreq N) m)) (N : ℤ) := by
      intro m
      dsimp only
      rw [hy m, (dtTone_harmonic_periodic_time k hN.ne') m]
    exact periodic_sum_shift hN hper (-(r : ℤ))
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hNC]

/-- Multiplication property (Table 3.2):
DTFS of a pointwise product equals the periodic convolution of the DTFS coefficients. -/
theorem dtFourierCoeff_mul {N : ℕ} (hN : 0 < N) {x y : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (_hy : Function.Periodic y (N : ℤ)) (k : ℤ) :
    dtFourierCoeff N (fun n => x n * y n) k =
      dtPeriodicConv N (dtFourierCoeff N x) (dtFourierCoeff N y) k := by
  set a := dtFourierCoeff N x
  have hrew : (fun n : ℤ => x n * y n) =
      fun n => (dtFourierSynth N a n) * y n := by
    ext n
    rw [dtFourierSynth_dtFourierCoeff hN hx n]
  rw [hrew]
  unfold dtFourierCoeff dtFourierSynth dtPeriodicConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfact : ∀ n ∈ Finset.range N,
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        (a (r : ℤ) * dtTone (((r : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) * y (n : ℤ) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))) =
        a (r : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
          (y (n : ℤ) * star (dtTone (((k - (r : ℤ) : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ)))) := by
    intro n _
    have hmul : dtTone (((r : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) *
        star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
        star (dtTone (((k - (r : ℤ) : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ)) := by
      rw [conj_dtTone, conj_dtTone]
      simp only [dtTone, ctTone, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((1 / (N : ℝ) : ℝ) : ℂ) *
          (a (r : ℤ) * dtTone (((r : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) * y (n : ℤ) *
            star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)))
        = a (r : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) * (y (n : ℤ) *
            (dtTone (((r : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ) *
              star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ))))) := by ring
      _ = a (r : ℤ) * (((1 / (N : ℝ) : ℝ) : ℂ) * (y (n : ℤ) *
            star (dtTone (((k - (r : ℤ) : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ)))) := by
          rw [hmul]
  rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Exact Parseval relation for discrete-time Fourier series (Oppenheim eq. 3.120):
`(1/N) ∑_{n=0}^{N-1} ‖x[n]‖² = ∑_{k=0}^{N-1} ‖a_k‖²`. -/
theorem dtFourier_parseval {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) :
    dtBlockEnergy x 0 N / (N : ℝ) = ∑ k ∈ Finset.range N, ‖dtFourierCoeff N x k‖ ^ 2 := by
  have hC :
      ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N, (↑(‖x (n : ℤ)‖ ^ 2) : ℂ) =
        ∑ k ∈ Finset.range N, (↑(‖dtFourierCoeff N x k‖ ^ 2) : ℂ) := by
    have hrew_x : ∀ n ∈ Finset.range N,
        (↑(‖x (n : ℤ)‖ ^ 2) : ℂ) =
          x (n : ℤ) * star (dtFourierSynth N (dtFourierCoeff N x) (n : ℤ)) := by
      intro n _
      rw [dtFourierSynth_dtFourierCoeff hN hx (n : ℤ)]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
        ← Complex.star_def]
    rw [Finset.sum_congr rfl hrew_x]
    unfold dtFourierSynth
    simp_rw [star_sum, star_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm :
        (∑ n ∈ Finset.range N,
          ((1 / (N : ℝ) : ℝ) : ℂ) *
            (x (n : ℤ) * (star (dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ)) *
              star (dtFourierCoeff N x (k : ℤ))))) =
          star (dtFourierCoeff N x (k : ℤ)) * dtFourierCoeff N x (k : ℤ) := by
      have hrhs :
          star (dtFourierCoeff N x (k : ℤ)) * dtFourierCoeff N x (k : ℤ) =
            star (dtFourierCoeff N x (k : ℤ)) *
              (((1 / (N : ℝ) : ℝ) : ℂ) *
                ∑ n ∈ Finset.range N,
                  x (n : ℤ) * star (dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) (n : ℤ))) := rfl
      rw [hrhs, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hterm, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      ← Complex.star_def]
  have hre := congrArg Complex.re hC
  simp only [Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re] at hre
  simpa [dtBlockEnergy, div_eq_mul_inv, mul_comm] using hre

/-- Average-power Parseval theorem for `N`-periodic discrete-time signals. -/
theorem dtPower_of_dtFourierCoeff {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) :
    HasDTPower x (∑ k ∈ Finset.range N, ‖dtFourierCoeff N x k‖ ^ 2) := by
  have hpow := dtPower_of_periodic hx hN
  rwa [dtFourier_parseval hN hx] at hpow

/-- Worked Example (Oppenheim Example 3.11): DTFS coefficients of the
`N`-periodic impulse train `dtImpulseTrain N` are identically `1 / N`. -/
theorem dtFourierCoeff_impulseTrain {N : ℕ} (hN : 0 < N) (k : ℤ) :
    dtFourierCoeff N (dtImpulseTrain N) k = ((1 / (N : ℝ) : ℝ) : ℂ) := by
  unfold dtFourierCoeff dtImpulseTrain
  have hterm : ∀ n ∈ Finset.range N,
      (if (N : ℤ) ∣ (n : ℤ) then (1 : ℂ) else 0) *
        star (dtTone ((k : ℝ) * dtFundamentalFreq N) (n : ℤ)) =
        if n = 0 then (1 : ℂ) else 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    by_cases hn0 : n = 0
    · subst hn0
      simp [dtTone, ctTone]
    · have hndvd : ¬ ((N : ℤ) ∣ (n : ℤ)) := by
        rintro ⟨m, hm⟩
        have hm0 : m = 0 := by nlinarith
        subst hm0
        omega
      simp [hn0, hndvd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => (1 : ℂ))]
  simp [hN]

lemma dtPeriodicPulse_periodic (N N₁ : ℕ) :
    Function.Periodic (dtPeriodicPulse N N₁) (N : ℤ) := by
  intro n
  simp [dtPeriodicPulse]

/-- Worked Example (Oppenheim Example 3.12): DTFS coefficients of the periodic
square pulse `dtPeriodicPulse N N₁` (`2 * N₁ + 1 < N`). -/
theorem dtFourierCoeff_periodicPulse {N N₁ : ℕ} (hN : 0 < N) (hsub : 2 * N₁ + 1 < N) (k : ℤ) :
    dtFourierCoeff N (dtPeriodicPulse N N₁) k =
      if (N : ℤ) ∣ k then (((2 * N₁ + 1 : ℕ) : ℝ) / (N : ℝ) : ℂ)
      else ((1 / (N : ℝ) : ℝ) : ℂ) *
        (Complex.sin (((k : ℝ) * Real.pi * ((2 * N₁ + 1 : ℕ) : ℝ) / N : ℝ)) /
          Complex.sin (((k : ℝ) * Real.pi / N : ℝ))) := by
  rw [dtFourierCoeff_sum_shift hN (dtPeriodicPulse_periodic N N₁) k (-(N₁ : ℤ))]
  let z : ℂ := Complex.exp (-(((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I))
  have hrew :
      (∑ r ∈ Finset.range N,
        dtPeriodicPulse N N₁ (-(N₁ : ℤ) + (r : ℤ)) *
          star (dtTone ((k : ℝ) * dtFundamentalFreq N) (-(N₁ : ℤ) + (r : ℤ)))) =
        ∑ r ∈ Finset.range (2 * N₁ + 1),
          z ^ (-(N₁ : ℤ) + (r : ℤ)) := by
    have hle : 2 * N₁ + 1 ≤ N := hsub.le
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hzero :
        (∑ r ∈ Finset.Ico (2 * N₁ + 1) N,
          dtPeriodicPulse N N₁ (-(N₁ : ℤ) + (r : ℤ)) *
            star (dtTone ((k : ℝ) * dtFundamentalFreq N) (-(N₁ : ℤ) + (r : ℤ)))) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have hmod : (-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ) = -(N₁ : ℤ) + (r : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hnot : ¬ ((-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ) ≤ (N₁ : ℤ) ∨
          (N : ℤ) - (N₁ : ℤ) ≤ (-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ)) := by
        rw [hmod]
        omega
      simp only [dtPeriodicPulse, hnot, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hval : dtPeriodicPulse N N₁ (-(N₁ : ℤ) + (r : ℤ)) = 1 := by
      have hif : (-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ) ≤ (N₁ : ℤ) ∨
          (N : ℤ) - (N₁ : ℤ) ≤ (-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ) := by
        by_cases hsign : 0 ≤ -(N₁ : ℤ) + (r : ℤ)
        · left
          rw [Int.emod_eq_of_lt hsign (by omega)]
          omega
        · right
          have hmod : (-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ) = -(N₁ : ℤ) + (r : ℤ) + (N : ℤ) := by
            have h1 : (-(N₁ : ℤ) + (r : ℤ)) % (N : ℤ) =
                ((-(N₁ : ℤ) + (r : ℤ) + (N : ℤ)) % (N : ℤ)) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨-1, by ring⟩)
            rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]
          omega
      simp only [dtPeriodicPulse, hif, ↓reduceIte]
    rw [hval, one_mul, conj_dtTone, dtTone]
    simp only [ctTone, z, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  rw [hrew]
  have hz_ne0 : z ≠ 0 := Complex.exp_ne_zero _
  have hshift_zpow :
      (∑ r ∈ Finset.range (2 * N₁ + 1), z ^ (-(N₁ : ℤ) + (r : ℤ))) =
        z ^ (-(N₁ : ℤ)) * ∑ r ∈ Finset.range (2 * N₁ + 1), z ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [zpow_add₀ hz_ne0, zpow_natCast]
  rw [hshift_zpow]
  have hz1_iff : z = 1 ↔ (N : ℤ) ∣ k := by
    have hinv : z = (Complex.exp (((k : ℝ) * dtFundamentalFreq N : ℝ) * Complex.I))⁻¹ := by
      simp only [z, ← Complex.exp_neg]
    rw [hinv, inv_eq_one, complex_exp_harmonic_eq_one_iff hN k]
  by_cases hdiv : (N : ℤ) ∣ k
  · have hz : z = 1 := hz1_iff.mpr hdiv
    simp only [hdiv, ↓reduceIte, hz, one_zpow, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_mul]
    push_cast
    ring
  · simp only [hdiv, ↓reduceIte]
    have hz : z ≠ 1 := fun h => hdiv (hz1_iff.mp h)
    rw [geom_sum_eq hz]
    have hratio :
        z ^ (-(N₁ : ℤ)) * ((z ^ (2 * N₁ + 1) - 1) / (z - 1)) =
          Complex.sin (((k : ℝ) * Real.pi * ((2 * N₁ + 1 : ℕ) : ℝ) / N : ℝ)) /
            Complex.sin (((k : ℝ) * Real.pi / N : ℝ)) := by
      let θ : ℂ := ((k : ℂ) * ↑Real.pi / (N : ℂ))
      let w : ℂ := Complex.exp (θ * Complex.I)
      have hw : w ≠ 0 := Complex.exp_ne_zero _
      have hz_w : z = w ^ (-2 : ℤ) := by
        simp only [z, w, θ, dtFundamentalFreq, ← Complex.exp_intCast_mul]
        congr 1
        push_cast
        ring
      have hnum : w * (z ^ (-(N₁ : ℤ)) * (z ^ (2 * N₁ + 1) - 1)) =
          (w ^ (2 * N₁ + 1))⁻¹ - w ^ (2 * N₁ + 1) := by
        rw [hz_w]
        have h1 : w * (w ^ (-2 : ℤ)) ^ (-(N₁ : ℤ)) = w ^ (2 * N₁ + 1) := by
          rw [← zpow_mul, show (-2 : ℤ) * -(N₁ : ℤ) = (2 * N₁ : ℤ) by ring,
            ← zpow_natCast w (2 * N₁ + 1), ← zpow_one_add₀ hw]
          congr 1
          omega
        have h2 : w ^ (2 * N₁ + 1) * ((w ^ (-2 : ℤ)) ^ (2 * N₁ + 1)) =
            (w ^ (2 * N₁ + 1))⁻¹ := by
          rw [← zpow_natCast w (2 * N₁ + 1), ← zpow_natCast (w ^ (-2 : ℤ)) (2 * N₁ + 1),
            ← zpow_mul, ← zpow_add₀ hw, ← zpow_neg]
          congr 1
          omega
        calc w * ((w ^ (-2 : ℤ)) ^ (-(N₁ : ℤ)) * ((w ^ (-2 : ℤ)) ^ (2 * N₁ + 1) - 1))
            = (w * (w ^ (-2 : ℤ)) ^ (-(N₁ : ℤ))) * ((w ^ (-2 : ℤ)) ^ (2 * N₁ + 1) - 1) := by
                ring
          _ = w ^ (2 * N₁ + 1) * ((w ^ (-2 : ℤ)) ^ (2 * N₁ + 1)) - w ^ (2 * N₁ + 1) := by
                rw [h1, mul_sub, mul_one]
          _ = (w ^ (2 * N₁ + 1))⁻¹ - w ^ (2 * N₁ + 1) := by rw [h2]
      have hden : w * (z - 1) = w⁻¹ - w := by
        rw [hz_w, mul_sub, mul_one]
        have h1 : w * w ^ (-2 : ℤ) = w⁻¹ := by
          rw [← zpow_one_add₀ hw, show (1 : ℤ) + (-2 : ℤ) = -1 by norm_num, zpow_neg_one]
        rw [h1]
      have hsin_eq :
          Complex.sin (((k : ℝ) * Real.pi * ((2 * N₁ + 1 : ℕ) : ℝ) / N : ℝ)) =
            ((w ^ (2 * N₁ + 1))⁻¹ - w ^ (2 * N₁ + 1)) * Complex.I / 2 := by
        rw [Complex.sin]
        have heq1 : (((k : ℝ) * Real.pi * ((2 * N₁ + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) =
            ((2 * N₁ + 1 : ℕ) : ℂ) * θ := by
          simp only [θ]; push_cast; ring
        have hwpow : Complex.exp (((2 * N₁ + 1 : ℕ) : ℂ) * (θ * Complex.I)) = w ^ (2 * N₁ + 1) := by
          simp only [w, Complex.exp_natCast_mul]
        rw [heq1, show -(((2 * N₁ + 1 : ℕ) : ℂ) * θ) * Complex.I =
            -(((2 * N₁ + 1 : ℕ) : ℂ) * (θ * Complex.I)) by ring,
          show (((2 * N₁ + 1 : ℕ) : ℂ) * θ) * Complex.I =
            ((2 * N₁ + 1 : ℕ) : ℂ) * (θ * Complex.I) by ring,
          Complex.exp_neg, hwpow]
      have hsin_den :
          Complex.sin (((k : ℝ) * Real.pi / N : ℝ)) = (w⁻¹ - w) * Complex.I / 2 := by
        rw [Complex.sin]
        have harg : (((k : ℝ) * Real.pi / N : ℝ) : ℂ) = θ := by simp only [θ]; push_cast; ring
        rw [harg, neg_mul, Complex.exp_neg]
      have hden_ne : w⁻¹ - w ≠ 0 := by
        intro h0
        have hw2 : w ^ 2 = 1 := by
          have : w⁻¹ = w := sub_eq_zero.mp h0
          calc w ^ 2 = w * w := sq w
            _ = w * w⁻¹ := by nth_rw 2 [← this]
            _ = 1 := mul_inv_cancel₀ hw
        have hz1 : z = 1 := by
          rw [hz_w, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, hw2, inv_one]
        exact hz hz1
      have hzsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      have hsin_ne : Complex.sin (((k : ℝ) * Real.pi / N : ℝ)) ≠ 0 := by
        rw [hsin_den]
        exact div_ne_zero (mul_ne_zero hden_ne Complex.I_ne_zero) two_ne_zero
      calc z ^ (-(N₁ : ℤ)) * ((z ^ (2 * N₁ + 1) - 1) / (z - 1))
          = (w * (z ^ (-(N₁ : ℤ)) * (z ^ (2 * N₁ + 1) - 1))) / (w * (z - 1)) := by
              field_simp [hw, hzsub_ne]
        _ = ((w ^ (2 * N₁ + 1))⁻¹ - w ^ (2 * N₁ + 1)) / (w⁻¹ - w) := by rw [hnum, hden]
        _ = (((w ^ (2 * N₁ + 1))⁻¹ - w ^ (2 * N₁ + 1)) * Complex.I / 2) /
              ((w⁻¹ - w) * Complex.I / 2) := by
            have hI : Complex.I ≠ 0 := Complex.I_ne_zero
            field_simp [hI, hden_ne]
        _ = Complex.sin (((k : ℝ) * Real.pi * ((2 * N₁ + 1 : ℕ) : ℝ) / N : ℝ)) /
              Complex.sin (((k : ℝ) * Real.pi / N : ℝ)) := by
            rw [← hsin_eq, ← hsin_den]
    rw [hratio]

end SignalProcessingLib
