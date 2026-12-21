/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

meta import LeanPoolLinters.Challenge
public import LeanPool.GraphCounting.Asymptotic
public import LeanPool.GraphCounting.CycleType
public import LeanPool.GraphCounting.Modular
public import LeanPool.GraphCounting.Rankin

/-! # Challenges for counting unlabeled graphs below the partition barrier -/

challenge_pair

open Filter GraphProof
open scoped Nat

public theorem problem_numGraphs_fin_eq_sum_partitions :
    ∀ n : ℕ, (numGraphs (Fin n) : ℚ) = ∑ p : n.Partition,
      (2 : ℚ) ^ cClassical n (fun k => p.parts.count k) / zPart p :=
  GraphProof.numGraphs_fin_eq_sum_partitions

public theorem problem_crt_correct_of_crtPrimes :
    ∀ (P : AlgParams) (x : ℕ), x < ∏ q ∈ crtPrimes P.n, q →
      (∀ q (hq : q ∈ crtPrimes P.n), haveI := Fact.mk (mem_crtPrimes.mp hq).2.2;
        (x : ZMod q) = P.dpValueK (ZMod q)) →
      x = P.n ! * numGraphs (Fin P.n) :=
  GraphProof.AlgParams.crt_correct_of_crtPrimes

public theorem problem_totalBitCost_r2 :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      Real.log P.totalBitCost ≤ 25 * Real.sqrt n / Real.log n :=
  GraphProof.totalBitCost_r2

public theorem problem_spaceBits_r2 :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      Real.log P.spaceBits ≤ 3 * Real.sqrt n / Real.log n :=
  GraphProof.spaceBits_r2

public theorem problem_psi_polylog_upper :
    ∀ (a ε : ℝ), 1 < a → 0 < ε →
      ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, (y : ℝ) ≤ Real.log x ^ a →
        (Psi x y : ℝ) ≤ (x : ℝ) ^ (1 - 1 / a + ε) :=
  GraphProof.psi_polylog_upper
