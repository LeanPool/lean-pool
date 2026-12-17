/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ForcedPulse
public import LeanPool.ConservedThermalRegister.U3.Arithmetic

/-! # Integer forcing yields a genuine character of the manuscript's native dyadic charge -/

@[expose] public section

namespace C200.Entropy.Pulse

/-- Numerator of the real phase at site i, with denominator 2^i. -/
def numerator (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => f 0
  | n + 2 => numerator f (n + 1) - 4 * numerator f n + 2 ^ (n + 1) * f (n + 1)

/-- The integer recurrence gives the exact real phase, not just its reduction modulo one. -/
theorem phase_scaled (f : ℕ → ℤ) (n : ℕ) : (2 : ℝ) ^ n * phase f n = (numerator f n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [phase, numerator]
  | one => simp [phase, numerator]; ring
  | more k h₀ h₁ =>
    rw [phase, numerator]
    push_cast
    rw [pow_succ, pow_succ] at *
    nlinarith only [h₁, h₀]

private theorem extra_bit (f : ℕ → ℤ) (n : ℕ) (r : ℤ)
    (fit : ∀ i ≤ n, (2 : ℤ) ^ i ∣ numerator f i - r * U3.F i) :
    (2 : ℤ) ^ n ∣ numerator f (n + 1) - r * U3.F (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨a, ha⟩ := fit k (by omega)
    obtain ⟨b, hb⟩ := fit (k + 1) (by omega)
    refine ⟨b - 2 * a + f (k + 1), ?_⟩
    rw [show numerator f (k + 2) = _ by rfl, show U3.F (k + 2) = U3.F (k + 1) - 4 * U3.F k by rfl]
    change numerator f (k + 1) - 4 * numerator f k + (2 : ℤ) ^ (k + 1) * f (k + 1)
      - r * (U3.F (k + 1) - 4 * U3.F k) = _
    rw [pow_succ] at hb ⊢
    linear_combination hb - 4 * ha

/-- A single integer Fourier frequency r simultaneously realizes every pulse phase
on all native dyadic sites of the chosen register. No inverse or lifting oracle is assumed. -/
theorem common_frequency (f : ℕ → ℤ) (d : ℕ) :
    ∃ r : ℤ, ∀ i ≤ d, (2 : ℤ) ^ i ∣ numerator f i - r * U3.F i := by
  induction d with
  | zero =>
    exact ⟨0, fun _ h => by obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero h; simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    let δ := numerator f (n + 1) - r * U3.F (n + 1)
    have hd : (2 : ℤ) ^ n ∣ δ := extra_bit f n r hr
    refine ⟨r + δ, ?_⟩
    intro i hi
    by_cases h : i ≤ n
    · have hδ : (2 : ℤ) ^ i ∣ δ := (pow_dvd_pow 2 h).trans hd
      convert dvd_sub (hr i h) (dvd_mul_of_dvd_left hδ (U3.F i)) using 1; ring
    · have ei : i = n + 1 := by omega
      subst i
      obtain ⟨k, hk⟩ := hd
      have ho := U3.F_odd n
      have he : ∃ j : ℤ, 1 - U3.F (n + 1) = 2 * j := by
        exact ⟨-(U3.F (n + 1) / 2), by omega⟩
      obtain ⟨j, hj⟩ := he
      refine ⟨k * j, ?_⟩
      calc
        _ = δ * (1 - U3.F (n + 1)) := by dsimp [δ]; ring
        _ = _ := by rw [hj, hk, pow_succ]; ring

/-- Reconstruct the phase modulo integers using the same native F coefficients as raw/addr. -/
theorem phase_congr_native (f : ℕ → ℤ) (d : ℕ) :
    ∃ r : ℤ, ∀ i ≤ d, ∃ z : ℤ,
      phase f i = (r : ℝ) * ((U3.F i : ℝ) / (2 : ℝ) ^ i) + (z : ℝ) := by
  obtain ⟨r, hr⟩ := common_frequency f d
  refine ⟨r, ?_⟩
  intro i hi
  obtain ⟨z, hz⟩ := hr i hi
  refine ⟨z, ?_⟩
  have hc : (numerator f i : ℝ) - (r : ℝ) * (U3.F i : ℝ) = (2 : ℝ) ^ i * (z : ℝ) := by
    exact_mod_cast hz
  have hpow : (2 : ℝ) ^ i ≠ 0 := by positivity
  field_simp
  nlinarith only [phase_scaled f i, hc]

end C200.Entropy.Pulse

namespace C200.Entropy.Pulse

/-- Normalizing the integer numerator of the native charge gives the manuscript's
open-register coordinate sum with the physical weights F_i/2^i. -/
theorem raw_over_dyadic (d : ℕ) (x : Fin d → ℤ) :
    (U3.raw d x : ℝ) / (2 : ℝ) ^ d =
      ∑ i : Fin d, (U3.F (i.val + 1) : ℝ) / (2 : ℝ) ^ (i.val + 1) * (x i : ℝ) := by
  induction d with
  | zero => simp [U3.raw]
  | succ n ih =>
    rw [U3.raw, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (fun i => x i.castSucc)]
    push_cast
    rw [pow_succ]
    field_simp

/-- For every integer raw input the complete pulse pairing differs from a single
character evaluated at the manuscript's native charge numerator by an integer. -/
theorem row_pairing (f : ℕ → ℤ) (d : ℕ) :
    ∃ r : ℤ, ∀ x : Fin d → ℤ, ∃ v : ℤ,
      (∑ i : Fin d, phase f (i.val + 1) * (x i : ℝ)) =
        (r : ℝ) * ((U3.raw d x : ℝ) / (2 : ℝ) ^ d) + (v : ℝ) := by
  obtain ⟨r, hr⟩ := phase_congr_native f d
  refine ⟨r, ?_⟩
  intro x
  have h (i : Fin d) := hr (i.val + 1) (by omega)
  choose z hz using h
  refine ⟨∑ i : Fin d, z i * x i, ?_⟩
  rw [raw_over_dyadic, Finset.mul_sum]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  ring

/-- Equal actual stored charges give the same pulse phase modulo one, independently
of which raw integer representative is used. -/
theorem pairing_descends_to_charge {d : ℕ} (f : ℕ → ℤ) (x y : Fin d → ℤ)
    (same : U3.Q x = U3.Q y) :
    ∃ v : ℤ, (∑ i : Fin d, phase f (i.val + 1) * (x i : ℝ)) -
      (∑ i : Fin d, phase f (i.val + 1) * (y i : ℝ)) = (v : ℝ) := by
  obtain ⟨r, hr⟩ := row_pairing f d
  obtain ⟨a, ha⟩ := hr x
  obtain ⟨b, hb⟩ := hr y
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp same
  refine ⟨a - b - r * k, ?_⟩
  rw [ha, hb]
  have hc : (U3.raw d y : ℝ) - (U3.raw d x : ℝ) = (2 : ℝ) ^ d * (k : ℝ) := by exact_mod_cast hk
  push_cast
  field_simp
  linear_combination -(r : ℝ) * hc

end C200.Entropy.Pulse
