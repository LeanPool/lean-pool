/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WeightWidth
public import LeanPool.ConservedThermalRegister.GaussianLaw

/-! # Native signed Gaussian tails and a finite positive normalization bound -/

@[expose] public section

namespace C200.Coding.Resource
open Finset C200.Entropy.Pulse
/-- Paired nonzero lattice weights, one site from each tail. -/
def shell (f : ℤ → ℝ) (i : ℕ) : ℝ :=
  f ((i : ℤ) + 1) + f (-((i : ℤ) + 1))
/-- Weight on all sites from -m through m, zero counted only once. -/
def within (f : ℤ → ℝ) (m : ℕ) : ℝ :=
  f 0 + ∑ i ∈ range m, shell f i
private theorem shell_sum {f : ℤ → ℝ} (hs : Summable f) (m : ℕ) :
    (∑' j : ℤ, f j) = within f m + ∑' i : ℕ, shell f (i + m) :=
  by
  obtain ⟨p, n⟩ := summable_int_iff_summable_nat_and_neg.mp hs
  have p' : Summable (fun i : ℕ => f ((i : ℤ) + 1)) := by
    simpa using ((summable_nat_add_iff 1).mpr p)
  have n' : Summable (fun i : ℕ => f (-((i : ℤ) + 1))) := by
    simpa using ((summable_nat_add_iff 1).mpr n)
  have e : (∑' j : ℤ, f j) = f 0 + ∑' n, shell f n :=
    by
    rw [← tsum_nat_add_neg_add_one hs, p.tsum_add n', p.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, shell, p'.tsum_add n']
    ring
  have sm : Summable (shell f) := p'.add n'
  rw [e, ← (sm.sum_add_tsum_nat_add m)]
  simp [within, add_assoc]
/-- At an integer whose absolute value is at least 2|u| and 8T the original raw Gaussian
weight is bounded by 2 to the negative integer magnitude; no truncated law is substituted. -/
theorem one_tail {u T : ℝ} (tp : 0 < T) (z : ℤ) (hu : 2 * |u| ≤ |(z : ℝ)|)
    (ht : 8 * T ≤ |(z : ℝ)|) : gWeight (1 / (2 * T)) u z ≤ (1 / 2 : ℝ) ^ z.natAbs :=
  by
  have lo := abs_sub_abs_le_abs_sub (z : ℝ) u
  have twice : |(z : ℝ)| ≤ 2 * |(z : ℝ) - u| := by linarith
  have sq := mul_self_le_mul_self (abs_nonneg _) twice
  have absT := mul_le_mul_of_nonneg_left ht (abs_nonneg (z : ℝ))
  have xy : |(z : ℝ)| ≤ ((z : ℝ) - u) ^ 2 / (2 * T) :=
    by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq, absT, sq_abs ((z : ℝ) - u)]
  have a : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have E : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have B : (2 : ℝ) ^ z.natAbs ≤ Real.exp (z.natAbs : ℝ) := by
    simpa [← Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) E z.natAbs
  calc
    _ = Real.exp (-(((z : ℝ) - u) ^ 2 / (2 * T))) := by unfold gWeight; congr 1; ring
    _ ≤ Real.exp (-((z.natAbs : ℝ))) := by rw [Real.exp_le_exp, a]; linarith
    _ ≤ _ := by
      rw [Real.exp_neg, div_pow, one_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) B
/-- The whole unnormalized signed partition is captured except at most 2*(1/2)^m,
with both infinite tails covered explicitly. -/
theorem true_partition_upper {u T : ℝ} (tp : 0 < T) (m : ℕ) (hu : 2 * |u| ≤ m)
    (ht : 8 * T ≤ m) :
    (∑' z : ℤ, gWeight (1 / (2 * T)) u z) ≤
      within (gWeight (1 / (2 * T)) u) m + 2 * (1 / 2 : ℝ) ^ m :=
  by
  let f := gWeight (1 / (2 * T)) u
  have fs : Summable f := gaussian_weight_sum (by positivity) u
  rw [shell_sum fs m]; apply add_le_add_right
  have p := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have maj : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m) :=
    by norm_num at p; exact p.mul_right ((1 / 2 : ℝ) ^ m)
  have mass (i : ℕ) : shell f (i + m) ≤ (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m :=
    by
    let a : ℤ := ((i + m : ℕ) : ℤ) + 1
    have aa : |(a : ℝ)| = (i : ℝ) + m + 1 := by
      dsimp [a]; push_cast
      rw [abs_of_nonneg (by positivity)]
    have n : a.natAbs = (i + m) + 1 := by dsimp [a]; norm_cast
    have pos : (m : ℝ) ≤ |(a : ℝ)| := by rw [aa]; linarith [Nat.cast_nonneg i (α := ℝ)]
    have neg : (m : ℝ) ≤ |((-a : ℤ) : ℝ)| := by simpa using pos
    have h1 := one_tail tp a (hu.trans pos) (ht.trans pos)
    have h2 := one_tail tp (-a) (hu.trans neg) (ht.trans neg)
    rw [Int.natAbs_neg, n] at h2; rw [n] at h1
    change f a + f (-a) ≤ _
    dsimp only [f]
    rw [pow_succ, pow_add] at h1 h2
    linarith
  have sm : Summable (fun i : ℕ => shell f (i + m)) :=
    Summable.of_nonneg_of_le (fun i => by dsimp [shell, f, gWeight]; positivity) mass
      maj.summable
  exact maj.tsum_eq ▸ sm.tsum_le_tsum mass maj.summable
end C200.Coding.Resource
