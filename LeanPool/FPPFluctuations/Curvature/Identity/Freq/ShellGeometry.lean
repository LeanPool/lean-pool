/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring

/-! Shell lengths and the number of radii in the frequency lemma (pl:3592–3603, 3643–3660). -/

public section

open Filter Set

namespace FPPCurvature

private def freqForwardShell (K : ℕ) (I : ℤ × ℤ) : Prop :=
  I = (0, 1) ∨ ∃ j < K, I = ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1))

private def freqReflect (I : ℤ × ℤ) : ℤ × ℤ := (-I.2, -I.1)

private theorem freqShell_cases {K : ℕ} {I : ℤ × ℤ} (hI : I ∈ shellIntervals K) :
    freqForwardShell K I ∨ freqForwardShell K (freqReflect I) := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((h | h) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (by simp [freqReflect, h]))
  · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  · exact Or.inr (Or.inr ⟨j, hj, by simp [freqReflect]⟩)

private theorem freqForwardShell_nonneg {K : ℕ} {I : ℤ × ℤ}
    (hI : freqForwardShell K I) : 0 ≤ I.1 := by
  rcases hI with rfl | ⟨j, _, rfl⟩
  · exact le_rfl
  · exact pow_nonneg (by decide) _

private theorem freqForwardShell_separated {K : ℕ} {I J : ℤ × ℤ}
    (hI : freqForwardShell K I) (hJ : freqForwardShell K J) (hne : I ≠ J) :
    I.2 ≤ J.1 ∨ J.2 ≤ I.1 := by
  rcases hI with rfl | ⟨i, _, rfl⟩
  · rcases hJ with rfl | ⟨j, _, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl (one_le_pow₀ (by decide))
  · rcases hJ with rfl | ⟨j, _, rfl⟩
    · exact Or.inr (one_le_pow₀ (by decide))
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl (pow_le_pow_right₀ (by decide) hij)
      · exact (hne rfl).elim
      · exact Or.inr (pow_le_pow_right₀ (by decide) hji)

/-- Distinct shells have disjoint half-open layer-index intervals. -/
theorem freq_shellIntervals_disjoint {K : ℕ} {I J : ℤ × ℤ}
    (hI : I ∈ shellIntervals K) (hJ : J ∈ shellIntervals K) (hne : I ≠ J) :
    I.2 ≤ J.1 ∨ J.2 ≤ I.1 := by
  rcases freqShell_cases hI with hi | hi <;> rcases freqShell_cases hJ with hj | hj
  · exact freqForwardShell_separated hi hj hne
  · refine Or.inr (le_trans ?_ (freqForwardShell_nonneg hi))
    have := freqForwardShell_nonneg hj
    dsimp [freqReflect] at this
    omega
  · refine Or.inl (le_trans ?_ (freqForwardShell_nonneg hj))
    have := freqForwardShell_nonneg hi
    dsimp [freqReflect] at this
    omega
  · have href : freqReflect I ≠ freqReflect J := by
      intro h
      apply hne
      simpa [freqReflect] using congrArg freqReflect h
    rcases freqForwardShell_separated hi hj href with h | h <;> dsimp [freqReflect] at h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

private theorem freqForwardShell_length {L : ℕ} {N : ℝ} (hL : (L : ℝ) ≤ N)
    (I : ℤ × ℤ) (hI : freqForwardShell (shellCount L N) I) :
    I.1 < I.2 ∧ ((I.2 : ℝ) - I.1) * L ≤ N := by
  rcases hI with rfl | ⟨j, hj, rfl⟩
  · norm_num
    exact hL
  · have hpos : (0 : ℤ) < 2 ^ j := by positivity
    have hpow : (2 : ℝ) ^ j < N / L := by
      change j < Nat.clog 2 ⌈N / L⌉₊ at hj
      exact_mod_cast (Nat.lt_ceil.mp ((Nat.lt_clog_iff_pow_lt (by decide)).mp hj))
    have hLpos : (0 : ℝ) < L := by
      by_contra! h
      have hzero : (L : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg L)
      rw [hzero, div_zero] at hpow
      exact (not_lt_of_ge (by positivity)) hpow
    constructor
    · simp only [pow_succ]
      omega
    · push_cast
      rw [pow_succ]
      have h := (lt_div_iff₀ hLpos).mp hpow
      nlinarith only [h]

/-- Every shell has positive length and fits within the interval-tail length bound. -/
theorem freq_shellIntervals_length {L : ℕ} {N : ℝ} (hL : (L : ℝ) ≤ N)
    {I : ℤ × ℤ} (hI : I ∈ shellIntervals (shellCount L N)) :
    I.1 < I.2 ∧ ((I.2 : ℝ) - I.1) * L ≤ N := by
  rcases freqShell_cases hI with h | h
  · exact freqForwardShell_length hL I h
  · obtain ⟨hlt, hle⟩ := freqForwardShell_length hL _ h
    simp only [freqReflect, Int.cast_neg] at hlt hle
    exact ⟨by omega, by convert hle using 1; ring⟩

private theorem freq_shellIntervals_card (K : ℕ) : (shellIntervals K).card ≤ 2 + 2 * K := by
  unfold shellIntervals
  have hb : ({(0, 1), (-1, 0)} : Finset (ℤ × ℤ)).card ≤ 2 := by decide
  have h₁ := Finset.card_image_le (s := Finset.range K)
    (f := fun j => ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1)))
  have h₂ := Finset.card_image_le (s := Finset.range K)
    (f := fun j => (-(2 : ℤ) ^ (j + 1), -(2 : ℤ) ^ j))
  simp only [Finset.card_range] at h₁ h₂
  have h₃ := Finset.card_union_le ({(0, 1), (-1, 0)} : Finset (ℤ × ℤ))
    ((Finset.range K).image (fun j => ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1))))
  apply (Finset.card_union_le _ _).trans
  omega

/-- The shells used in l:freq are at most logarithmically numerous. -/
theorem freq_shellIntervals_card_le {k : ℕ} (hk : 2 ≤ k) :
    ((shellIntervals (shellCount (k ^ 19) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))).card : ℝ)
      ≤ (12 / Real.log 2) * Real.log ((k ^ 20 : ℕ) : ℝ) := by
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let K := shellCount L N
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (2 : ℝ) ≤ n := by
    change (2 : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ)
    push_cast
    exact hkreal.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ k) (by decide))
  have hl : (1 : ℝ) ≤ L := by
    change (1 : ℝ) ≤ ((k ^ 19 : ℕ) : ℝ)
    push_cast
    exact one_le_pow₀ (by linarith)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hN : N / L ≤ (n : ℝ) ^ (4 : ℕ) := by
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hfour : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn]
    calc
      _ ≤ N := div_le_self (by dsimp [N]; positivity) hl
      _ ≤ 4 * (n : ℝ) ^ (2 : ℕ) := by
        have hpow : (n : ℝ) ^ (101 / 100 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        simpa only [N, n, Nat.cast_pow] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ)
          ≤ 4)
      _ ≤ _ := by
        calc
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfour (by positivity)
          _ = _ := by ring
  have hK : (K : ℝ) ≤ 1 + 4 * Real.log n / Real.log 2 := by
    rcases hKval : K with _ | j
    · push_cast
      positivity
    · have h : j < Nat.clog 2 ⌈N / L⌉₊ := by change j < K; rw [hKval]; omega
      have h' := Nat.lt_ceil.mp ((Nat.lt_clog_iff_pow_lt (by decide)).mp h)
      have hd : (2 : ℝ) ^ j < (n : ℝ) ^ (4 : ℕ) := by exact_mod_cast h'.trans_le hN
      have hh := Real.log_le_log (by positivity) hd.le
      rw [Real.log_pow, Real.log_pow] at hh
      push_cast
      have := (le_div_iff₀ hlogtwo).mpr hh
      linarith
  have hh : ((shellIntervals K).card : ℝ) ≤ 2 + 2 * (K : ℝ) := by
    exact_mod_cast freq_shellIntervals_card K
  change ((shellIntervals K).card : ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogtwo]
  have hK' : ((K : ℝ) - 1) * Real.log 2 ≤ 4 * Real.log n :=
    (le_div_iff₀ hlogtwo).mp (by linarith only [hK])
  nlinarith only [mul_le_mul_of_nonneg_right hh hlogtwo.le, hK', hlogn]

/-- For large `k`, the interval of degree exponents contains logarithmically many integers. -/
theorem freq_radiiExps_card_ge (lam₁ lam₂ : ℝ) (h₁ : 0 < lam₁) (h₁₂ : lam₁ < lam₂)
    (h₂ : lam₂ < 1 / 20) :
    ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      a * Real.log ((k ^ 20 : ℕ) : ℝ) ≤ (radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card := by
  let a := (lam₂ - lam₁) / (2 * Real.log 2)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := div_pos (sub_pos.mpr h₁₂) (by positivity)
  have hlarge : ∀ᶠ k : ℕ in atTop, 2 / a ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hlarge
  refine ⟨a, ha, max 2 k₀, fun k hk => ?_⟩
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (le_max_left 2 k₀ |>.trans hk)
  have hkpos : (0 : ℝ) < k := by linarith
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hnlog : Real.log n = 20 * Real.log k := by
    dsimp [n]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hLlog : Real.log L = 19 * Real.log k := by
    dsimp [L]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hnpos : (0 : ℝ) < n := by dsimp [n]; push_cast; positivity
  have hLpos : (0 : ℝ) < L := by dsimp [L]; push_cast; positivity
  let x := ((1 - lam₂) * Real.log n - Real.log L) / Real.log 2
  let y := ((1 - lam₁) * Real.log n - Real.log L) / Real.log 2
  have hx : 0 ≤ x := by
    dsimp [x]
    rw [hnlog, hLlog]
    apply div_nonneg _ hlogtwo.le
    nlinarith only [mul_nonneg (show 0 ≤ 1 - 20 * lam₂ by linarith) hklog]
  have hwidth : y - x = 2 * (a * Real.log n) := by
    dsimp [x, y, a]
    field_simp
    ring
  have htwo : 2 ≤ a * Real.log n := by
    have h := (div_le_iff₀ ha).mp (hk₀ k ((le_max_right 2 k₀).trans hk))
    rw [hnlog]
    nlinarith only [h]
  have hy : 0 ≤ y := by linarith only [hwidth, hx, htwo]
  have hyn : y ≤ n := by
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n :=
      n)))
    have hh := Real.log_le_log hnpos hpow
    rw [Real.log_pow] at hh
    dsimp [y]
    apply (div_le_iff₀ hlogtwo).mpr
    nlinarith only [hh, mul_nonneg h₁.le (show 0 ≤ Real.log n by rw [hnlog]; positivity),
      hLlog, hklog]
  let J := Finset.Icc ⌈x⌉₊ ⌊y⌋₊
  have hsub : J ⊆ radiiExps n L lam₁ lam₂ := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    have hl := (Nat.le_ceil x).trans (Nat.cast_le.mpr hlo)
    have hu := (Nat.cast_le.mpr hhi).trans (Nat.floor_le hy)
    unfold radiiExps
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hu.trans hyn))), ?_, ?_⟩
    · apply (Real.strictMonoOn_log.le_iff_le (Real.rpow_pos_of_pos hnpos _)
        (show 0 < (2 : ℝ) ^ j * L by positivity)).mp
      rw [Real.log_rpow hnpos, Real.log_mul (by positivity) hLpos.ne', Real.log_pow]
      have hh := (div_le_iff₀ hlogtwo).mp hl
      linarith only [hh]
    · apply (Real.strictMonoOn_log.le_iff_le (show 0 < (2 : ℝ) ^ j * L by positivity)
        (Real.rpow_pos_of_pos hnpos _)).mp
      rw [Real.log_rpow hnpos, Real.log_mul (by positivity) hLpos.ne', Real.log_pow]
      have hh := (le_div_iff₀ hlogtwo).mp hu
      linarith only [hh]
  have hcard : (⌊y⌋₊ : ℝ) + 1 - (⌈x⌉₊ : ℝ) ≤ (J.card : ℝ) := by
    have hh : ⌊y⌋₊ + 1 ≤ J.card + ⌈x⌉₊ := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    have hh' : (⌊y⌋₊ : ℝ) + 1 ≤ (J.card : ℝ) + (⌈x⌉₊ : ℝ) := by exact_mod_cast hh
    linarith only [hh']
  have hcard' : a * Real.log n ≤ (J.card : ℝ) := by
    linarith only [Nat.lt_floor_add_one y, Nat.ceil_lt_add_one hx, hcard, hwidth, htwo]
  exact hcard'.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

end FPPCurvature
