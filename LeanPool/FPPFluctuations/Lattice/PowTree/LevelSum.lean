/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCover.Dyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Summation of the depth allowances. -/

public section

namespace FPPLattice

open Filter
open scoped Topology

theorem powTree_dyadic_ratio {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (corDyadicScale n j / (n : ℝ)) ^ (1 / 10 : ℝ) =
      Real.exp (-((Real.log 2 / 10) * j)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [corDyadicScale, div_right_comm, div_self hn'.ne', one_div, Real.inv_rpow (by positivity),
    Real.rpow_def_of_pos (by positivity : 0 < (2 : ℝ) ^ j), Real.log_pow, ← Real.exp_neg]
  congr 1
  ring

theorem powTree_depth_log_le {n J : ℕ} (_hn : 0 < n) (hJ : 8 ≤ corDyadicScale n J) :
    (J : ℝ) * Real.log 2 ≤ Real.log n := by
  have hh : (2 : ℝ) ^ J ≤ n := by
    have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ J)).mp hJ
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ (2 : ℝ) ^ J) (by norm_num : (1 : ℝ) ≤
      8)).trans h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hh

theorem powTree_card_le {n j J : ℕ} (hJ : 8 ≤ corDyadicScale n J) (hj : j ≤ J) :
    2 ^ j ≤ n := by
  have hh : (2 : ℝ) ^ J ≤ n := by
    have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ J)).mp hJ
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ (2 : ℝ) ^ J) (by norm_num : (1 : ℝ) ≤
      8)).trans h
  exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hh

theorem powTree_card_exp_le (j : ℕ) : (2 : ℝ) ^ (j + 1) ≤ Real.exp ((j : ℝ) + 2) := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp 1 ^ (j + 1) := pow_le_pow_left₀ (by norm_num) h _
    _ = Real.exp ((j : ℝ) + 1) := by rw [← Real.exp_natCast_mul]; push_cast; simp
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem powTree_sum_dyadic_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n J : ℕ), 0 < n →
      ∑ j ∈ Finset.range J, ((j : ℝ) + 2) ^ 2 *
        (corDyadicScale n (j + 1) / (n : ℝ)) ^ (1 / 10 : ℝ) ≤ C := by
  let c := Real.log 2 / 10
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let f (j : ℕ) := ((j : ℝ) + 2) ^ 2 * Real.exp (-(c * j))
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hsum : Summable f := by
    have h := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 hc)
    convert h.mul_right (Real.exp (c * 2)) using 1
    ext j
    simp only [f, Nat.cast_add, Nat.cast_ofNat, neg_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨∑' j, f j, tsum_nonneg hf, fun n J hn => ?_⟩
  refine (Finset.sum_le_sum fun j _ => ?_).trans (hsum.sum_le_tsum (Finset.range J) fun j _ => hf j)
  rw [powTree_dyadic_ratio hn]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    change -(c * (↑(j + 1) : ℝ)) ≤ -(c * (j : ℝ))
    push_cast
    linarith only [hc])) (sq_nonneg _)

/-- The sum of the polylogarithmic errors and of the prescribed-path bounds below
the small-power cutoff is eventually smaller than the baseline fluctuation power. -/
theorem powTree_eventually_sum_additive_le {L : ℝ} (_hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n J : ℕ), N ≤ n →
      8 ≤ corDyadicScale n J →
      ((J : ℝ) + 1) * (((J : ℝ) + 2) ^ 2 + (n : ℝ) ^ (1 / 40 : ℝ) + Real.log n ^ L + 1) ≤
        C * (n : ℝ) ^ (1 / 10 : ℝ) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 2 + (Real.log 2)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hlogs (r : ℝ) :
      ∀ᶠ n : ℕ in atTop, Real.log n ^ r ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop r (show (0 : ℝ) < 1 / 20 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventuallyLE
    filter_upwards [h] with n hn
    have ht : 0 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by positivity
    simpa only [Function.comp_apply, Real.norm_of_nonneg ht] using (le_abs_self (Real.log n ^
    r)).trans (by simpa only [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg ht] using hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hlogs 3).and ((hlogs (L + 1)).and ((hlogs 1).and
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      1))))
  refine ⟨A ^ 3 + 3 * A, by positivity, max N 2, le_max_right .., ?_⟩
  intro n J hn hnJ
  have hn₂ : 2 ≤ n := (le_max_right ..).trans hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨hlog₃, hlogL, hlog, ht⟩ := hN n ((le_max_left ..).trans hn)
  change 1 ≤ Real.log n at ht
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans_le ht
  have hJ' : (J : ℝ) + 2 ≤ A * Real.log n := by
    have h := (le_div_iff₀ hlog₂).2 (powTree_depth_log_le (show 0 < n by omega) hnJ)
    rw [div_eq_mul_inv, mul_comm _ (Real.log 2)⁻¹] at h
    dsimp [A]
    nlinarith only [h, ht]
  have hJ₁ : (J : ℝ) + 1 ≤ A * Real.log n := by linarith only [hJ']
  have hp : (n : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have h₃ : (Real.log n) ^ (3 : ℕ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact hlog₃.trans hp
  have h₁ : Real.log n ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by rwa [Real.rpow_one] at hlog
  have htwo : Real.log n * (n : ℝ) ^ (1 / 40 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  calc
    _ ≤ (A * Real.log n) * ((A * Real.log n) ^ 2 +
        (n : ℝ) ^ (1 / 40 : ℝ) + Real.log n ^ L + 1) := by gcongr
    _ = A ^ 3 * Real.log n ^ (3 : ℕ) +
        A * (Real.log n * (n : ℝ) ^ (1 / 40 : ℝ)) +
        A * Real.log n ^ (L + 1) + A * Real.log n := by
      rw [Real.rpow_add_one hlog₀.ne']
      ring
    _ ≤ A ^ 3 * (n : ℝ) ^ (1 / 10 : ℝ) + A * (n : ℝ) ^ (1 / 10 : ℝ) +
        A * (n : ℝ) ^ (1 / 10 : ℝ) + A * (n : ℝ) ^ (1 / 10 : ℝ) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
        (mul_le_mul_of_nonneg_left htwo hA.le)) (mul_le_mul_of_nonneg_left (hlogL.trans hp) hA.le))
        (mul_le_mul_of_nonneg_left (h₁.trans hp) hA.le)
    _ = _ := by ring

end FPPLattice
