/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.Iteration

/-! # Actual native pulses of arbitrarily small logarithmic energy density -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial

/-- Extending a core cannot decrease its nonnegative torus energy. -/
theorem energy_monotone (p : Polynomial ℤ) : Monotone (coreEnergy p) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro i _ _; exact sq_nonneg _

/-- A zero-padded translate has exactly the truncated original energy; no wrap is introduced. -/
theorem shifted_energy (p : Polynomial ℤ) (r k : ℕ) :
    coreEnergy (X ^ r * p) (r + k) = coreEnergy p k := by
  unfold coreEnergy
  rw [Finset.sum_range_add]
  simp_rw [shift_phase]
  have h : (∑ i ∈ Finset.range r, torDist (phase p.coeff (i + 1 - r)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi; rw [Finset.mem_range] at hi
    simp [Nat.sub_eq_zero_of_le (show i + 1 ≤ r by omega), phase, torDist]
  rw [h, zero_add]; apply Finset.sum_congr rfl; intro i _
  rw [show r + i + 1 - r = i + 1 by omega]

/-- The aggregate energy outside a certified small core costs at most a constant
on the whole block, because the actual post-core amplitudes are at most 1/N. -/
theorem Envelope.full_energy {N D : ℕ} {E : ℝ} (env : Envelope N D E)
    (hN : 0 < N) : coreEnergy env.p N ≤ E := by
  have lN : env.L ≤ N := by have := env.quarter; omega
  let k := N - env.L
  have kN : env.L + k = N := by dsimp [k]; omega
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hB (i : ℕ) : torDist (phase env.p.coeff (env.L + i + 1)) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
    have tv : torDist (phase env.p.coeff (env.L + i + 1)) ≤ |phase env.p.coeff (env.L + i + 1)|
      := by
      simpa [torDist] using round_le (phase env.p.coeff (env.L + i + 1)) (0 : ℤ)
    have bd := polynomial_tail env.p (env.L + i + 1) (by have := env.degree_le; omega)
    have hi : (1 : ℝ) ≤ 2 * root.im := by
      change 1 ≤ 2 * (Real.sqrt 15 / 4)
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15), Real.sqrt_nonneg (15 : ℝ)]
    have hh := mul_le_mul_of_nonneg_right hi (abs_nonneg (phase env.p.coeff (env.L + i + 1)))
    apply pow_le_pow_left₀ (abs_nonneg _)
    linarith [env.amp_le]
  have s := Finset.sum_le_sum (s := Finset.range k) (fun i _ => hB i)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by dsimp [k]; omega)
  have hc : (k : ℝ) * (1 / (N : ℝ)) ^ 2 ≤ 1 := by
    calc
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hkn (sq_nonneg _)
      _ = 1 / (N : ℝ) := by field_simp
      _ ≤ 1 := by rw [div_le_iff₀ pos, one_mul]; exact_mod_cast (by omega : 1 ≤ N)
  have he := env.energy
  unfold coreEnergy at he ⊢
  have hh := Finset.sum_range_add (fun j => torDist (phase env.p.coeff (j + 1)) ^ 2) env.L k
  rw [kN] at hh
  rw [hh]
  linarith

/-- Main uniform localization conclusion. For every tolerance and arbitrarily large
minimum register size there is *one genuine integer-forced pulse* with a core no more
than a quarter of the register, first phase 1/2, tail amplitude ≤1/N, and total
squared torus-distance energy ≤ ε log N. The same bound holds after any nonwrapping shift. -/
theorem exists_low_energy_pulse {ε : ℝ} (hε : 0 < ε) (minimum : ℕ) :
    ∃ (N L : ℕ) (p : Polynomial ℤ), minimum ≤ N ∧ 0 < N ∧ 4 * L ≤ N ∧
      p.natDegree ≤ L ∧ p.coeff 0 = 1 ∧ amp p ≤ 1 / (N : ℝ) ∧
      ∀ r ≤ N, coreEnergy (X ^ r * p) N ≤ ε * Real.log (N : ℝ) := by
  have hp : 0 < ε * Real.log 2 / 2 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (4 : ℝ) / 5 < 1)
  let m := max minimum (8 * 2 ^ k * (2 * 2 ^ k + 3) + 4)
  have ms : 8 * 2 ^ k * (2 * 2 ^ k + 3) + 4 ≤ m := le_max_right _ _
  have mm : minimum ≤ m := le_max_left _ _
  have ma : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  let a := 5 ^ k * m
  let N := 2 ^ a
  have e := completeEnvelope k m (eventual_slack k m ms)
  have pN : 0 < N := by dsimp [N]; positivity
  have mN : m ≤ a := by
    dsimp [a]; have : 1 ≤ (5 : ℕ) ^ k := Nat.one_le_pow k 5 (by decide)
    simpa using Nat.mul_le_mul_right m this
  have toN : a ≤ N := (Nat.lt_two_pow_self (n := a)).le
  refine ⟨N, e.L, e.p, mm.trans (mN.trans toN), pN, e.quarter, e.degree_le, e.pivot_one, e.amp_le,
    ?_⟩
  intro r hr
  have hEq : r + (N - r) = N := by omega
  have hshort : coreEnergy (X ^ r * e.p) N ≤ coreEnergy e.p N := by
    rw [← hEq, shifted_energy, hEq]
    exact energy_monotone e.p (Nat.sub_le _ _)
  have et : coreEnergy e.p N ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * m + 4) := e.full_energy pN
  apply hshort.trans (et.trans ?_)
  have logN : Real.log (N : ℝ) = (5 : ℝ) ^ k * m * Real.log 2 := by
    change Real.log ((2 ^ ((5 : ℕ) ^ k * m) : ℕ) : ℝ) = _
    push_cast; rw [Real.log_pow]; push_cast; rfl
  rw [logN]
  rw [div_pow] at hk
  have p5 : 0 < (5 : ℝ) ^ k := by positivity
  have rat : (4 : ℝ) ^ k < (ε * Real.log 2 / 2) * 5 ^ k := (div_lt_iff₀ p5).mp hk
  have t2 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h4m : (4 : ℝ) ≤ (2 : ℝ) ^ k * m := by nlinarith [mul_le_mul_of_nonneg_right h2 (by
    positivity : (0 : ℝ) ≤ m)]
  have pm : (0 : ℝ) ≤ m := by positivity
  have e2 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * m + 4) ≤ 2 * (4 : ℝ) ^ k * m := by
    nlinarith only [mul_le_mul_of_nonneg_left h4m (show 0 ≤ (2 : ℝ) ^ k by
      positivity), congrArg (fun q : ℝ => q * m) t2]
  nlinarith [mul_le_mul_of_nonneg_right rat.le pm]

end C200.Entropy.Pulse
