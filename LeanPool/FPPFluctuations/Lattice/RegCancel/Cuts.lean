/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Schedule
public import LeanPool.FPPFluctuations.Lattice.RegPaths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals

/-! Bounds on the history cut locations and the number of cuts. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regCancel_sqrt_le_sixth {n : ℕ} (hn : 36 ≤ n) : 6 * Nat.sqrt n ≤ n := by
  have hh : 6 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hn
  calc
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ hh
    _ ≤ n := by simpa only [pow_two] using Nat.sqrt_le' n

theorem regCancel_cut_interior {L n l k : ℕ} (hL : 2 ≤ L) (hn : 36 ≤ n)
    (hl : l ∈ regHistoryIndices L n) (hk : k ≤ l + 1)
    {i : ℤ} (hi : i ∈ regMiddle n) :
    0 < i - (regLag L n k : ℤ) ∧ i - (regLag L n k : ℤ) < n := by
  have h₁ : 1 ≤ n := by omega
  have hlag := ((regLag_strictMono hL h₁).monotone hk).trans
    ((regHistory_mem_indices_iff hL h₁).mp hl)
  have hlo := regCancel_sqrt_le_sixth hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  omega

theorem regCancel_gap_bounds {L n l j : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hl : l ∈ regHistoryIndices L n) (hj : j ≤ l) :
    let r := regLag L n (j + 1) - regLag L n j
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ r ∧ r ≤ n := by
  intro r
  refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast regLag_gap_ge_ceil hL j), ?_⟩
  have hc := (regHistory_mem_indices_iff hL hn).mp hl
  exact (Nat.sub_le ..).trans (((regLag_strictMono hL hn).monotone (by omega)).trans
    (hc.trans (Nat.sqrt_le_self n)))

theorem regCancel_history_length_le {L n j : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hj : j ∈ regHistoryIndices L n) :
    (j : ℝ) + 1 ≤ 1 + Real.log n / Real.log 2 := by
  have hceil : 1 ≤ ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _)
  have hp : (2 : ℕ) ^ j ≤ regLag L n (j + 1) := by
    simp only [regLag]
    calc
      _ ≤ L ^ j := Nat.pow_le_pow_left hL _
      _ ≤ _ := Nat.le_mul_of_pos_right _ hceil
  have hpn := hp.trans (((regHistory_mem_indices_iff hL hn).mp hj).trans (Nat.sqrt_le_self n))
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ j by positivity)
    (show (2 : ℝ) ^ j ≤ n by exact_mod_cast hpn)
  rw [Real.log_pow] at hlog
  have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
  linarith only [h]

theorem regCancel_lag_le_sqrt {L n l : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hl : l ∈ regHistoryIndices L n) :
    (regLag L n (l + 1) : ℝ) ≤ Real.sqrt n := by
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  exact_mod_cast Nat.le_sqrt'.mp ((regHistory_mem_indices_iff hL hn).mp hl)

theorem regCancel_quarter_growth {n r : ℕ} (h : (n : ℝ) ^ (1 / 4 : ℝ) ≤ r) :
    (n : ℝ) ^ (1 / 16 : ℝ) ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) h
    (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  rw [← Real.rpow_mul (Nat.cast_nonneg n)] at hr
  norm_num at hr ⊢
  exact hr

end FPPLattice
