/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Scale
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The geometric history schedule

The gaps increase geometrically up to the last eligible cut
(regularity.tex, lines 378–381).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Longitudinal lag of the j-th cut, with the current column at j=0. -/
@[expose] noncomputable def regLag (L n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => L ^ j * ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

/-- Zero-based history summand indices. For L≥2 and n≥1 these are exactly 0,…,k−1. -/
@[expose] noncomputable def regHistoryIndices (L n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun j => regLag L n (j + 1) ≤ Nat.sqrt n)

/-- Scale of the strip between the j-th and (j+1)-st cuts. -/
@[expose] noncomputable def regLagScale (μ : PtNorm 1) (t : ℝ) (L n j : ℕ) : ℝ :=
  scaleR μ ((regLag L n (j + 1) - regLag L n j : ℕ) : ℝ) t

theorem regLag_gap_succ (L n j : ℕ) :
    regLag L n (j + 2) - regLag L n (j + 1) =
      (L - 1) * (L ^ j * ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊) := by
  simp only [regLag, pow_succ]
  rw [mul_right_comm, mul_comm (L ^ j * _), Nat.sub_mul, one_mul]

theorem regLag_gap_ge_ceil {L n : ℕ} (hL : 2 ≤ L) (j : ℕ) :
    ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊ ≤ regLag L n (j + 1) - regLag L n j := by
  cases j with
  | zero => simp [regLag]
  | succ j =>
    rw [regLag_gap_succ]
    have hp : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul (show 1 ≤ L - 1 by omega)
      (Nat.mul_le_mul_right ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊ hp)
    simpa only [one_mul] using h

theorem regLag_gap_pos {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) (j : ℕ) :
    0 < regLag L n (j + 1) - regLag L n j := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnR _)).trans_le (regLag_gap_ge_ceil hL j)

theorem regLag_strictMono {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) :
    StrictMono (regLag L n) :=
  strictMono_nat_of_lt_succ fun j => Nat.lt_of_sub_pos (regLag_gap_pos hL hn j)

theorem regLag_gap_mul_le {L n : ℕ} (j : ℕ) :
    (L - 1) * (regLag L n (j + 1) - regLag L n j) ≤
      regLag L n (j + 2) - regLag L n (j + 1) := by
  cases j with
  | zero =>
    rw [regLag_gap_succ]
    simp only [regLag, pow_zero, one_mul, Nat.sub_zero, le_refl]
  | succ j =>
    rw [regLag_gap_succ, regLag_gap_succ]
    rw [pow_succ, mul_right_comm, mul_comm _ L, ← mul_assoc, mul_assoc (L - 1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem regHistory_mem_indices_iff {L n j : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) :
    j ∈ regHistoryIndices L n ↔ regLag L n (j + 1) ≤ Nat.sqrt n := by
  unfold regHistoryIndices
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  have hg (k : ℕ) : k ≤ regLag L n k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (regLag_strictMono hL hn (Nat.lt_succ_self k)))
  have := Nat.sqrt_le_self n
  have := hg (j + 1)
  omega

theorem regHistory_indices_eq_range {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) :
    regHistoryIndices L n = Finset.range (regHistoryIndices L n).card := by
  let J := regHistoryIndices L n
  have hdown {i j : ℕ} (hi : i ≤ j) (hj : j ∈ J) : i ∈ J :=
    (regHistory_mem_indices_iff hL hn).mpr
      (((regLag_strictMono hL hn).monotone (Nat.succ_le_succ hi)).trans
        ((regHistory_mem_indices_iff hL hn).mp hj))
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_range])
  intro j hj
  rw [Finset.mem_range]
  have hs : Finset.range (j + 1) ⊆ J := fun i hi =>
    hdown (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj
  have hcard := Finset.card_le_card hs
  rw [Finset.card_range] at hcard
  exact Nat.lt_of_succ_le hcard

private theorem reg_history_quarter_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx _ 2]
  norm_num

theorem regHistory_log_le_card {L n : ℕ} (hL : 2 ≤ L) (hn : 16 ≤ n) :
    (8 * Real.log (L : ℝ))⁻¹ * Real.log n ≤ (regHistoryIndices L n).card := by
  let k := (regHistoryIndices L n).card
  let x := (n : ℝ) ^ (1 / 4 : ℝ)
  let d := ⌈x⌉₊
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : 1 ≤ n := by omega
  have hx : 2 ≤ x := by
    have hh : (2 : ℝ) ^ (4 : ℝ) ≤ n := by
      rw [Real.rpow_ofNat]
      norm_num
      exact_mod_cast hn
    have hh' := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hh'
  have hd : (d : ℝ) ≤ 2 * x := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    linarith only [hx, hh]
  have hxsq : x ^ 2 = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact reg_history_quarter_sq _ hn₀.le
  have hdle : d ≤ Nat.sqrt n := by
    apply Nat.le_sqrt'.mpr
    have hdx : (d : ℝ) ≤ x ^ 2 := by
      refine hd.trans ?_
      have hx0 : 0 ≤ x := by linarith
      have hx2 : 0 ≤ x - 2 := by linarith
      nlinarith only [hx, mul_nonneg hx0 hx2]
    rw [hxsq] at hdx
    exact_mod_cast (show (d : ℝ) ^ 2 ≤ n from (sq_le_sq₀ (by positivity)
      (Real.sqrt_nonneg _)).mpr hdx |>.trans_eq (Real.sq_sqrt hn₀.le))
  have hk : 1 ≤ k := by
    have hm : 0 ∈ regHistoryIndices L n := (regHistory_mem_indices_iff hL hn₁).mpr
      (by simpa only [regLag, pow_zero, one_mul] using hdle)
    rw [regHistory_indices_eq_range hL hn₁, Finset.mem_range] at hm
    exact hm
  have hmax : Nat.sqrt n < L ^ k * d := by
    by_contra! hh
    have hm : k ∈ regHistoryIndices L n := (regHistory_mem_indices_iff hL hn₁).mpr hh
    rw [regHistory_indices_eq_range hL hn₁, Finset.mem_range] at hm
    exact (Nat.lt_irrefl k) hm
  have hsqrt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
    have hh : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' n
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rwa [Real.sq_sqrt hn₀.le]
  have hmaxR : (Nat.sqrt n : ℝ) + 1 ≤ (L : ℝ) ^ k * d := by exact_mod_cast hmax
  have hl₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hpow : x < 2 * (L : ℝ) ^ k := by
    have hh := (hsqrt.trans_le hmaxR).trans_le (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [← hxsq, show (L : ℝ) ^ k * (2 * x) = (2 * (L : ℝ) ^ k) * x by ring,
      pow_two] at hh
    exact lt_of_mul_lt_mul_right hh (by linarith)
  have hlog := Real.strictMonoOn_log (show x ∈ Ioi 0 by exact hx.trans_lt' (by norm_num))
    (show 2 * (L : ℝ) ^ k ∈ Ioi 0 by exact mul_pos (by norm_num) (pow_pos (by linarith) _)) hpow
  rw [Real.log_rpow hn₀, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have hlo : Real.log 2 ≤ (k : ℝ) * Real.log (L : ℝ) :=
    (Real.log_le_log (by norm_num) hl₂).trans (le_mul_of_one_le_left hl.le (by exact_mod_cast hk))
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity : 0 < 8 * Real.log (L : ℝ))).mpr (by linarith only [hlog, hlo])

end FPPLattice
