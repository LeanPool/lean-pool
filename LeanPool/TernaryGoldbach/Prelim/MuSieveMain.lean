/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveData1
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData2
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData3
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData4
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData5
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData6
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData7
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData8
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData9
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData10
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData11
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData12
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData13
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData14
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData15
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData16
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData17
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData18
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData19
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData20
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData21
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData22
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData23
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData24
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData25
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData26
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData27
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData28
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData29
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData30
public import LeanPool.TernaryGoldbach.Prelim.MuSieveData31
public import LeanPool.TernaryGoldbach.Prelim.SmallMuMain

/-!
# `|M(u)| ≤ 0.571 √u` for `100 ≤ u ≤ 10⁸`

The chain of packed `μ`-sieve windows (`MuSieve.walkM`, data `Prelim/MuSieveData*.lean`, generated
  by
`scripts/gen_mu_sieve.py`) from `2 160 534`, where the trial-division walk (`SmallMuMain`) ends.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim.MuSieve

theorem Mz_start : Mz 2160534 = -498 := by
  have h := SmallMu.sum_mu_eq 2160534
  obtain ⟨hs, -⟩ := SmallMu.u1080
  simp only [Prod.mk.injEq] at hs
  rw [hs.1, hs.2.1] at h
  have : (Mz 2160534 : ℝ) = ∑ n ∈ Icc 1 2160534, (μ n : ℝ) := by unfold Mz; push_cast; rfl
  have h' : ((Mz 2160534 : ℤ) : ℝ) = ((-498 : ℤ) : ℝ) := by rw [this, h]; norm_num
  exact_mod_cast h'

theorem stg0 : Mz 2559778 = 358 ∧ ∀ u, 2160534 < u → u ≤ 2559778 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) := by
  obtain ⟨h1, h3⟩ := chunk0 Mz_start
  exact ⟨h1, h3⟩

theorem stg1 : Mz 3084786 = 217 ∧ ∀ u, 2160534 < u → u ≤ 3084786 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg0
  obtain ⟨h1, h3⟩ := chunk1 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 2559778 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg2 : Mz 3487438 = -260 ∧ ∀ u, 2160534 < u → u ≤ 3487438 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg1
  obtain ⟨h1, h3⟩ := chunk2 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 3084786 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg3 : Mz 4133656 = 304 ∧ ∀ u, 2160534 < u → u ≤ 4133656 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg2
  obtain ⟨h1, h3⟩ := chunk3 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 3487438 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg4 : Mz 4696573 = -59 ∧ ∀ u, 2160534 < u → u ≤ 4696573 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg3
  obtain ⟨h1, h3⟩ := chunk4 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 4133656 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg5 : Mz 5244876 = -606 ∧ ∀ u, 2160534 < u → u ≤ 5244876 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg4
  obtain ⟨h1, h3⟩ := chunk5 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 4696573 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg6 : Mz 5799245 = 462 ∧ ∀ u, 2160534 < u → u ≤ 5799245 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg5
  obtain ⟨h1, h3⟩ := chunk6 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 5244876 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg7 : Mz 6466754 = 931 ∧ ∀ u, 2160534 < u → u ≤ 6466754 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg6
  obtain ⟨h1, h3⟩ := chunk7 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 5799245 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg8 : Mz 7029704 = -326 ∧ ∀ u, 2160534 < u → u ≤ 7029704 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg7
  obtain ⟨h1, h3⟩ := chunk8 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 6466754 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg9 : Mz 7655882 = -228 ∧ ∀ u, 2160534 < u → u ≤ 7655882 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg8
  obtain ⟨h1, h3⟩ := chunk9 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 7029704 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg10 : Mz 8475082 = 199 ∧ ∀ u, 2160534 < u → u ≤ 8475082 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg9
  obtain ⟨h1, h3⟩ := chunk10 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 7655882 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg11 : Mz 9238877 = -386 ∧ ∀ u, 2160534 < u → u ≤ 9238877 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg10
  obtain ⟨h1, h3⟩ := chunk11 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 8475082 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg12 : Mz 10007948 = 1043 ∧ ∀ u, 2160534 < u → u ≤ 10007948 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg11
  obtain ⟨h1, h3⟩ := chunk12 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 9238877 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg13 : Mz 10554112 = 800 ∧ ∀ u, 2160534 < u → u ≤ 10554112 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg12
  obtain ⟨h1, h3⟩ := chunk13 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 10007948 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg14 : Mz 11365496 = -241 ∧ ∀ u, 2160534 < u → u ≤ 11365496 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg13
  obtain ⟨h1, h3⟩ := chunk14 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 10554112 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg15 : Mz 12184696 = -646 ∧ ∀ u, 2160534 < u → u ≤ 12184696 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg14
  obtain ⟨h1, h3⟩ := chunk15 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 11365496 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg16 : Mz 12888117 = -1335 ∧ ∀ u, 2160534 < u → u ≤ 12888117 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg15
  obtain ⟨h1, h3⟩ := chunk16 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 12184696 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg17 : Mz 13652680 = -261 ∧ ∀ u, 2160534 < u → u ≤ 13652680 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg16
  obtain ⟨h1, h3⟩ := chunk17 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 12888117 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg18 : Mz 14467293 = 256 ∧ ∀ u, 2160534 < u → u ≤ 14467293 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg17
  obtain ⟨h1, h3⟩ := chunk18 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 13652680 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg19 : Mz 15286493 = 532 ∧ ∀ u, 2160534 < u → u ≤ 15286493 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg18
  obtain ⟨h1, h3⟩ := chunk19 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 14467293 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg20 : Mz 16105693 = 838 ∧ ∀ u, 2160534 < u → u ≤ 16105693 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg19
  obtain ⟨h1, h3⟩ := chunk20 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 15286493 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg21 : Mz 16924893 = -103 ∧ ∀ u, 2160534 < u → u ≤ 16924893 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg20
  obtain ⟨h1, h3⟩ := chunk21 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 16105693 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg22 : Mz 17744093 = -639 ∧ ∀ u, 2160534 < u → u ≤ 17744093 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg21
  obtain ⟨h1, h3⟩ := chunk22 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 16924893 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg23 : Mz 18563293 = -160 ∧ ∀ u, 2160534 < u → u ≤ 18563293 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg22
  obtain ⟨h1, h3⟩ := chunk23 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 17744093 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg24 : Mz 19382493 = -593 ∧ ∀ u, 2160534 < u → u ≤ 19382493 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg23
  obtain ⟨h1, h3⟩ := chunk24 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 18563293 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg25 : Mz 20201693 = -813 ∧ ∀ u, 2160534 < u → u ≤ 20201693 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg24
  obtain ⟨h1, h3⟩ := chunk25 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 19382493 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg26 : Mz 21020893 = -344 ∧ ∀ u, 2160534 < u → u ≤ 21020893 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg25
  obtain ⟨h1, h3⟩ := chunk26 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 20201693 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg27 : Mz 21840093 = -161 ∧ ∀ u, 2160534 < u → u ≤ 21840093 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg26
  obtain ⟨h1, h3⟩ := chunk27 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 21020893 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg28 : Mz 22659293 = 500 ∧ ∀ u, 2160534 < u → u ≤ 22659293 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg27
  obtain ⟨h1, h3⟩ := chunk28 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 21840093 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg29 : Mz 23478493 = 175 ∧ ∀ u, 2160534 < u → u ≤ 23478493 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg28
  obtain ⟨h1, h3⟩ := chunk29 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 22659293 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg30 : Mz 24297693 = 213 ∧ ∀ u, 2160534 < u → u ≤ 24297693 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg29
  obtain ⟨h1, h3⟩ := chunk30 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 23478493 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg31 : Mz 25116893 = 451 ∧ ∀ u, 2160534 < u → u ≤ 25116893 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg30
  obtain ⟨h1, h3⟩ := chunk31 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 24297693 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg32 : Mz 25936093 = 952 ∧ ∀ u, 2160534 < u → u ≤ 25936093 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg31
  obtain ⟨h1, h3⟩ := chunk32 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 25116893 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg33 : Mz 26755293 = 687 ∧ ∀ u, 2160534 < u → u ≤ 26755293 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg32
  obtain ⟨h1, h3⟩ := chunk33 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 25936093 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg34 : Mz 27574493 = 220 ∧ ∀ u, 2160534 < u → u ≤ 27574493 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg33
  obtain ⟨h1, h3⟩ := chunk34 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 26755293 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg35 : Mz 28393693 = -482 ∧ ∀ u, 2160534 < u → u ≤ 28393693 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg34
  obtain ⟨h1, h3⟩ := chunk35 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 27574493 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg36 : Mz 29212893 = 141 ∧ ∀ u, 2160534 < u → u ≤ 29212893 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg35
  obtain ⟨h1, h3⟩ := chunk36 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 28393693 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg37 : Mz 30032093 = -1267 ∧ ∀ u, 2160534 < u → u ≤ 30032093 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg36
  obtain ⟨h1, h3⟩ := chunk37 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 29212893 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg38 : Mz 30802002 = -2407 ∧ ∀ u, 2160534 < u → u ≤ 30802002 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg37
  obtain ⟨h1, h3⟩ := chunk38 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 30032093 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg39 : Mz 31494553 = -999 ∧ ∀ u, 2160534 < u → u ≤ 31494553 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg38
  obtain ⟨h1, h3⟩ := chunk39 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 30802002 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg40 : Mz 32313753 = -1385 ∧ ∀ u, 2160534 < u → u ≤ 32313753 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg39
  obtain ⟨h1, h3⟩ := chunk40 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 31494553 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg41 : Mz 33132953 = -1402 ∧ ∀ u, 2160534 < u → u ≤ 33132953 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg40
  obtain ⟨h1, h3⟩ := chunk41 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 32313753 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg42 : Mz 33952153 = -777 ∧ ∀ u, 2160534 < u → u ≤ 33952153 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg41
  obtain ⟨h1, h3⟩ := chunk42 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 33132953 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg43 : Mz 34771353 = 1533 ∧ ∀ u, 2160534 < u → u ≤ 34771353 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg42
  obtain ⟨h1, h3⟩ := chunk43 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 33952153 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg44 : Mz 35565272 = 2066 ∧ ∀ u, 2160534 < u → u ≤ 35565272 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg43
  obtain ⟨h1, h3⟩ := chunk44 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 34771353 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg45 : Mz 36375508 = 1285 ∧ ∀ u, 2160534 < u → u ≤ 36375508 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg44
  obtain ⟨h1, h3⟩ := chunk45 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 35565272 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg46 : Mz 37187033 = 1947 ∧ ∀ u, 2160534 < u → u ≤ 37187033 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg45
  obtain ⟨h1, h3⟩ := chunk46 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 36375508 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg47 : Mz 38004036 = 1867 ∧ ∀ u, 2160534 < u → u ≤ 38004036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg46
  obtain ⟨h1, h3⟩ := chunk47 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 37187033 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg48 : Mz 38823236 = 1073 ∧ ∀ u, 2160534 < u → u ≤ 38823236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg47
  obtain ⟨h1, h3⟩ := chunk48 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 38004036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg49 : Mz 39642436 = -813 ∧ ∀ u, 2160534 < u → u ≤ 39642436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg48
  obtain ⟨h1, h3⟩ := chunk49 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 38823236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg50 : Mz 40461636 = -972 ∧ ∀ u, 2160534 < u → u ≤ 40461636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg49
  obtain ⟨h1, h3⟩ := chunk50 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 39642436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg51 : Mz 41280836 = -651 ∧ ∀ u, 2160534 < u → u ≤ 41280836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg50
  obtain ⟨h1, h3⟩ := chunk51 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 40461636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg52 : Mz 42100036 = 19 ∧ ∀ u, 2160534 < u → u ≤ 42100036 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg51
  obtain ⟨h1, h3⟩ := chunk52 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 41280836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg53 : Mz 42919236 = -220 ∧ ∀ u, 2160534 < u → u ≤ 42919236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg52
  obtain ⟨h1, h3⟩ := chunk53 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 42100036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg54 : Mz 43738436 = 487 ∧ ∀ u, 2160534 < u → u ≤ 43738436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg53
  obtain ⟨h1, h3⟩ := chunk54 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 42919236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg55 : Mz 44557636 = 421 ∧ ∀ u, 2160534 < u → u ≤ 44557636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg54
  obtain ⟨h1, h3⟩ := chunk55 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 43738436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg56 : Mz 45376836 = -1216 ∧ ∀ u, 2160534 < u → u ≤ 45376836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg55
  obtain ⟨h1, h3⟩ := chunk56 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 44557636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg57 : Mz 46196036 = -1353 ∧ ∀ u, 2160534 < u → u ≤ 46196036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg56
  obtain ⟨h1, h3⟩ := chunk57 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 45376836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg58 : Mz 47015236 = -768 ∧ ∀ u, 2160534 < u → u ≤ 47015236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg57
  obtain ⟨h1, h3⟩ := chunk58 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 46196036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg59 : Mz 47834436 = -876 ∧ ∀ u, 2160534 < u → u ≤ 47834436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg58
  obtain ⟨h1, h3⟩ := chunk59 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 47015236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg60 : Mz 48653636 = 144 ∧ ∀ u, 2160534 < u → u ≤ 48653636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg59
  obtain ⟨h1, h3⟩ := chunk60 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 47834436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg61 : Mz 49472836 = -194 ∧ ∀ u, 2160534 < u → u ≤ 49472836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg60
  obtain ⟨h1, h3⟩ := chunk61 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 48653636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg62 : Mz 50292036 = -630 ∧ ∀ u, 2160534 < u → u ≤ 50292036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg61
  obtain ⟨h1, h3⟩ := chunk62 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 49472836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg63 : Mz 51111236 = -808 ∧ ∀ u, 2160534 < u → u ≤ 51111236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg62
  obtain ⟨h1, h3⟩ := chunk63 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 50292036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg64 : Mz 51930436 = -1233 ∧ ∀ u, 2160534 < u → u ≤ 51930436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg63
  obtain ⟨h1, h3⟩ := chunk64 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 51111236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg65 : Mz 52749636 = -833 ∧ ∀ u, 2160534 < u → u ≤ 52749636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg64
  obtain ⟨h1, h3⟩ := chunk65 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 51930436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg66 : Mz 53568836 = -272 ∧ ∀ u, 2160534 < u → u ≤ 53568836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg65
  obtain ⟨h1, h3⟩ := chunk66 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 52749636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg67 : Mz 54388036 = 729 ∧ ∀ u, 2160534 < u → u ≤ 54388036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg66
  obtain ⟨h1, h3⟩ := chunk67 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 53568836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg68 : Mz 55207236 = 1059 ∧ ∀ u, 2160534 < u → u ≤ 55207236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg67
  obtain ⟨h1, h3⟩ := chunk68 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 54388036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg69 : Mz 56026436 = 971 ∧ ∀ u, 2160534 < u → u ≤ 56026436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg68
  obtain ⟨h1, h3⟩ := chunk69 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 55207236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg70 : Mz 56845636 = 131 ∧ ∀ u, 2160534 < u → u ≤ 56845636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg69
  obtain ⟨h1, h3⟩ := chunk70 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 56026436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg71 : Mz 57664836 = 180 ∧ ∀ u, 2160534 < u → u ≤ 57664836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg70
  obtain ⟨h1, h3⟩ := chunk71 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 56845636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg72 : Mz 58484036 = 385 ∧ ∀ u, 2160534 < u → u ≤ 58484036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg71
  obtain ⟨h1, h3⟩ := chunk72 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 57664836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg73 : Mz 59303236 = 38 ∧ ∀ u, 2160534 < u → u ≤ 59303236 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg72
  obtain ⟨h1, h3⟩ := chunk73 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 58484036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg74 : Mz 60122436 = 1672 ∧ ∀ u, 2160534 < u → u ≤ 60122436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg73
  obtain ⟨h1, h3⟩ := chunk74 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 59303236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg75 : Mz 60941636 = 1379 ∧ ∀ u, 2160534 < u → u ≤ 60941636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg74
  obtain ⟨h1, h3⟩ := chunk75 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 60122436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg76 : Mz 61760836 = 2462 ∧ ∀ u, 2160534 < u → u ≤ 61760836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg75
  obtain ⟨h1, h3⟩ := chunk76 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 60941636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg77 : Mz 62580036 = 1964 ∧ ∀ u, 2160534 < u → u ≤ 62580036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg76
  obtain ⟨h1, h3⟩ := chunk77 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 61760836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg78 : Mz 63399236 = 1141 ∧ ∀ u, 2160534 < u → u ≤ 63399236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg77
  obtain ⟨h1, h3⟩ := chunk78 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 62580036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg79 : Mz 64218436 = 904 ∧ ∀ u, 2160534 < u → u ≤ 64218436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg78
  obtain ⟨h1, h3⟩ := chunk79 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 63399236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg80 : Mz 65037636 = 1656 ∧ ∀ u, 2160534 < u → u ≤ 65037636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg79
  obtain ⟨h1, h3⟩ := chunk80 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 64218436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg81 : Mz 65856836 = 1866 ∧ ∀ u, 2160534 < u → u ≤ 65856836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg80
  obtain ⟨h1, h3⟩ := chunk81 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 65037636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg82 : Mz 66676036 = 90 ∧ ∀ u, 2160534 < u → u ≤ 66676036 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg81
  obtain ⟨h1, h3⟩ := chunk82 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 65856836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg83 : Mz 67495236 = -627 ∧ ∀ u, 2160534 < u → u ≤ 67495236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg82
  obtain ⟨h1, h3⟩ := chunk83 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 66676036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg84 : Mz 68314436 = -368 ∧ ∀ u, 2160534 < u → u ≤ 68314436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg83
  obtain ⟨h1, h3⟩ := chunk84 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 67495236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg85 : Mz 69133636 = -644 ∧ ∀ u, 2160534 < u → u ≤ 69133636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg84
  obtain ⟨h1, h3⟩ := chunk85 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 68314436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg86 : Mz 69952836 = -1701 ∧ ∀ u, 2160534 < u → u ≤ 69952836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg85
  obtain ⟨h1, h3⟩ := chunk86 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 69133636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg87 : Mz 70772036 = -2211 ∧ ∀ u, 2160534 < u → u ≤ 70772036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg86
  obtain ⟨h1, h3⟩ := chunk87 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 69952836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg88 : Mz 71591236 = -2399 ∧ ∀ u, 2160534 < u → u ≤ 71591236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg87
  obtain ⟨h1, h3⟩ := chunk88 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 70772036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg89 : Mz 72410436 = -2877 ∧ ∀ u, 2160534 < u → u ≤ 72410436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg88
  obtain ⟨h1, h3⟩ := chunk89 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 71591236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg90 : Mz 73229636 = -1974 ∧ ∀ u, 2160534 < u → u ≤ 73229636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg89
  obtain ⟨h1, h3⟩ := chunk90 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 72410436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg91 : Mz 74048836 = -2360 ∧ ∀ u, 2160534 < u → u ≤ 74048836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg90
  obtain ⟨h1, h3⟩ := chunk91 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 73229636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg92 : Mz 74868036 = -2084 ∧ ∀ u, 2160534 < u → u ≤ 74868036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg91
  obtain ⟨h1, h3⟩ := chunk92 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 74048836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg93 : Mz 75687236 = -2532 ∧ ∀ u, 2160534 < u → u ≤ 75687236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg92
  obtain ⟨h1, h3⟩ := chunk93 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 74868036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg94 : Mz 76506436 = -2311 ∧ ∀ u, 2160534 < u → u ≤ 76506436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg93
  obtain ⟨h1, h3⟩ := chunk94 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 75687236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg95 : Mz 77325636 = -2201 ∧ ∀ u, 2160534 < u → u ≤ 77325636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg94
  obtain ⟨h1, h3⟩ := chunk95 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 76506436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg96 : Mz 78144836 = -437 ∧ ∀ u, 2160534 < u → u ≤ 78144836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg95
  obtain ⟨h1, h3⟩ := chunk96 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 77325636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg97 : Mz 78964036 = 40 ∧ ∀ u, 2160534 < u → u ≤ 78964036 → 10 ^ 6 * (Mz u * Mz u) ≤ 326041
  * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg96
  obtain ⟨h1, h3⟩ := chunk97 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 78144836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg98 : Mz 79783236 = 784 ∧ ∀ u, 2160534 < u → u ≤ 79783236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg97
  obtain ⟨h1, h3⟩ := chunk98 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 78964036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg99 : Mz 80602436 = 745 ∧ ∀ u, 2160534 < u → u ≤ 80602436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg98
  obtain ⟨h1, h3⟩ := chunk99 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 79783236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg100 : Mz 81421636 = 550 ∧ ∀ u, 2160534 < u → u ≤ 81421636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg99
  obtain ⟨h1, h3⟩ := chunk100 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 80602436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg101 : Mz 82240836 = 33 ∧ ∀ u, 2160534 < u → u ≤ 82240836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg100
  obtain ⟨h1, h3⟩ := chunk101 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 81421636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg102 : Mz 83060036 = -554 ∧ ∀ u, 2160534 < u → u ≤ 83060036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg101
  obtain ⟨h1, h3⟩ := chunk102 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 82240836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg103 : Mz 83879236 = 63 ∧ ∀ u, 2160534 < u → u ≤ 83879236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg102
  obtain ⟨h1, h3⟩ := chunk103 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 83060036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg104 : Mz 84698436 = 848 ∧ ∀ u, 2160534 < u → u ≤ 84698436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg103
  obtain ⟨h1, h3⟩ := chunk104 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 83879236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg105 : Mz 85517636 = 1113 ∧ ∀ u, 2160534 < u → u ≤ 85517636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg104
  obtain ⟨h1, h3⟩ := chunk105 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 84698436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg106 : Mz 86336836 = 260 ∧ ∀ u, 2160534 < u → u ≤ 86336836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg105
  obtain ⟨h1, h3⟩ := chunk106 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 85517636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg107 : Mz 87156036 = 600 ∧ ∀ u, 2160534 < u → u ≤ 87156036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg106
  obtain ⟨h1, h3⟩ := chunk107 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 86336836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg108 : Mz 87975236 = 744 ∧ ∀ u, 2160534 < u → u ≤ 87975236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg107
  obtain ⟨h1, h3⟩ := chunk108 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 87156036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg109 : Mz 88794436 = -43 ∧ ∀ u, 2160534 < u → u ≤ 88794436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg108
  obtain ⟨h1, h3⟩ := chunk109 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 87975236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg110 : Mz 89613636 = 985 ∧ ∀ u, 2160534 < u → u ≤ 89613636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg109
  obtain ⟨h1, h3⟩ := chunk110 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 88794436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg111 : Mz 90432836 = 1857 ∧ ∀ u, 2160534 < u → u ≤ 90432836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg110
  obtain ⟨h1, h3⟩ := chunk111 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 89613636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg112 : Mz 91252036 = 2762 ∧ ∀ u, 2160534 < u → u ≤ 91252036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg111
  obtain ⟨h1, h3⟩ := chunk112 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 90432836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg113 : Mz 92071236 = 3023 ∧ ∀ u, 2160534 < u → u ≤ 92071236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg112
  obtain ⟨h1, h3⟩ := chunk113 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 91252036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg114 : Mz 92890436 = 2600 ∧ ∀ u, 2160534 < u → u ≤ 92890436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg113
  obtain ⟨h1, h3⟩ := chunk114 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 92071236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg115 : Mz 93709636 = 2525 ∧ ∀ u, 2160534 < u → u ≤ 93709636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg114
  obtain ⟨h1, h3⟩ := chunk115 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 92890436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg116 : Mz 94528836 = 1787 ∧ ∀ u, 2160534 < u → u ≤ 94528836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg115
  obtain ⟨h1, h3⟩ := chunk116 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 93709636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg117 : Mz 95348036 = 1270 ∧ ∀ u, 2160534 < u → u ≤ 95348036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg116
  obtain ⟨h1, h3⟩ := chunk117 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 94528836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg118 : Mz 96167236 = 995 ∧ ∀ u, 2160534 < u → u ≤ 96167236 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg117
  obtain ⟨h1, h3⟩ := chunk118 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 95348036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg119 : Mz 96986436 = 1281 ∧ ∀ u, 2160534 < u → u ≤ 96986436 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg118
  obtain ⟨h1, h3⟩ := chunk119 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 96167236 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg120 : Mz 97805636 = 335 ∧ ∀ u, 2160534 < u → u ≤ 97805636 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg119
  obtain ⟨h1, h3⟩ := chunk120 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 96986436 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg121 : Mz 98624836 = -84 ∧ ∀ u, 2160534 < u → u ≤ 98624836 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg120
  obtain ⟨h1, h3⟩ := chunk121 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 97805636 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg122 : Mz 99444036 = 1396 ∧ ∀ u, 2160534 < u → u ≤ 99444036 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg121
  obtain ⟨h1, h3⟩ := chunk122 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 98624836 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

theorem stg123 : Mz 100001092 = 1951 ∧ ∀ u, 2160534 < u → u ≤ 100001092 → 10 ^ 6 * (Mz u * Mz u) ≤
  326041 * (u : ℤ) := by
  obtain ⟨p1, p3⟩ := stg122
  obtain ⟨h1, h3⟩ := chunk123 p1
  refine ⟨h1, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u 99444036 with h | h
  · exact p3 u hu1 h
  · exact h3 u h hu2

/-- `10⁶ M(u)² ≤ 326041 u` for `2 160 534 < u ≤ 100001092`. -/
theorem M_sieve {u : ℕ} (h1 : 2160534 < u) (h2 : u ≤ 100001092) : 10 ^ 6 * (Mz u * Mz u) ≤ 326041 *
  (u : ℤ) :=
  (stg123).2 u h1 h2

end TernaryGoldbach.Prelim.MuSieve
