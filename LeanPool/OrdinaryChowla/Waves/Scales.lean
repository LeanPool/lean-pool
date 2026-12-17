/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Short
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The short length below the detection scale -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder
open Real (log)

/-- Small reference power of the block length. -/
def root (H : ℕ) := (H : ℝ) ^ (1 / 100 : ℝ)

/-- Integer length obtained from the twentieth power of the reference scale. -/
def short (H : ℕ) := ⌊(root H) ^ 20⌋₊

theorem root_tendsto : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop

theorem root_pow (H : ℕ) : root H ^ 100 = (H : ℝ) := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  norm_num

theorem root_log (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 100 * (log H) ^ A ≤ root H := by
  have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 100)).def (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with H hH h'
  have hp : 0 ≤ log H := Real.log_nonneg (by exact_mod_cast hH)
  change ‖log H ^ (A : ℝ)‖ ≤ (1 : ℝ) / 100 * ‖root H‖ at h'
  have hr : 0 ≤ root H := by unfold root; positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hr] at h'
  linarith

variable {W : Waves} {H : ℕ} {δ : ℝ}

theorem short_le (h : 4 ≤ root H) : root H * short H ≤ H := by
  have hr : 1 ≤ root H := by linarith
  have hp := zero_le_one.trans hr
  calc
    _ ≤ root H * (root H ^ 20) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp
    _ = root H ^ 21 := (pow_succ' ..).symm
    _ ≤ root H ^ 100 := pow_le_pow_right₀ hr (by decide)
    _ = _ := root_pow H

theorem short_ge (h : 4 ≤ root H) : 3 * root H ^ 9 ≤ short H := by
  have hr : 1 ≤ root H := by linarith
  have hu : root H ^ 10 ≤ root H ^ 20 := pow_le_pow_right₀ hr (by decide)
  have h₁ := Nat.lt_floor_add_one (root H ^ 20)
  rw [pow_succ] at hu
  unfold short
  nlinarith only [hu, h₁, one_le_pow₀ (n:=9) hr,
    mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hr) 9)]

theorem short_thrice_le (h : 4 ≤ root H) : 3 * short H ≤ H := by
  have hl := (mul_le_mul_of_nonneg_right (show 3 ≤ root H by linarith)
    (Nat.cast_nonneg (α:=ℝ) (short H))).trans (short_le h)
  exact_mod_cast hl

theorem root_mass :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ (mass (primes H))⁻¹ ≤ root H := by
  filter_upwards [Sieve.eventually_prime_count, root_log 1, eventually_ge_atTop 2]
    with H hcount hs hh
  have hH : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hl : 0 < log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hp : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hcount
    simp at hcount
    omega
  have hm := mass_pos primes_prime hp
  have hb : ((primes H).card : ℝ) ≤ 2 * H * mass (primes H) := by
    rw [mass, mul_sum]
    calc
      _ = ∑ _ ∈ primes H, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p h => ?_
        have hv : 0 < (p : ℝ) := by exact_mod_cast (primes_prime _ h).pos
        rw [← mul_div_assoc, mul_one, one_le_div hv]
        exact_mod_cast (mem_primes.mp h).1.2.le
  refine ⟨hp, ?_⟩
  have h₀ := hcount.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [pow_one] at hs
  refine (show (mass (primes H))⁻¹ ≤ 16 * log H from ?_).trans (by linarith)
  rw [inv_le_iff_one_le_mul₀ hm]
  apply le_of_mul_le_mul_left _ hH
  linarith only [h₀]

theorem atom_short {ρ A : ℝ} (hr : 4 ≤ root H) (hw : AtomNet W H ρ A) :
    AtomNet W (3 * short H) ρ A := by
  obtain ⟨D, hn, hd, hm, hc⟩ := hw
  refine ⟨D, hn, hd, hm, fun a ha => ?_⟩
  obtain ⟨d, h, h'⟩ := hc a ha
  exact ⟨d, h, fun i hi => h' i (hi.trans_le (short_thrice_le hr))⟩

theorem short_eventually (hnet : Gram.PolyNet W) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∃ ρ, ShortData W H (short H) δ (root H) ρ := by
  let K := 2 * Real.exp (Real.sqrt (z δ))
  let ρ := (δ / 200) ^ 2 / (K ^ 2 * (3072 * 16))
  have hk : 0 < K := by unfold K; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A, hA⟩ := hnet.cover ρ hρ
  filter_upwards [root_tendsto.eventually_ge_atTop 4,
    root_tendsto.eventually_ge_atTop (2 * log 4),
    root_tendsto.eventually_ge_atTop (1 / ρ), hA, root_log A, root_mass]
    with H hr h₁ h₂ h₃ h₄ h₅
  have hl := short_thrice_le hr
  have hn := Gram.loose_of_atom hnet.relative (atom_short hr h₃)
    hρ.le (by linarith : log 4 + 2 * log H ^ A ≤ root H)
  refine ⟨ρ, hd, by linarith, hρ.le, hn, short_ge hr, by omega, h₅.1, h₅.2, ?_⟩
  have hpos : 0 < root H := by linarith
  have hi : 8 / root H ≤ 8 * ρ := by
    rw [div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hρ).mp h₂]
  change K ^ 2 * (3072 * (8 / root H + 8 * ρ)) ≤ _
  calc
    _ ≤ K ^ 2 * (3072 * (8 * ρ + 8 * ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_left hi _) (by norm_num)) (sq_nonneg _)
    _ = (δ / 200) ^ 2 := by unfold ρ; field_simp; ring

end Chowla.Wave
