/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance
meta import LeanPoolLinters.Challenge

/-! # Lieb’s permanental dominance for immanants -/

challenge_pair

open scoped ComplexOrder

public theorem problem_normImmanant_le_permanent :
    ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (Lieb.normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (Lieb.normImmanant p A).re ≤ A.permanent.re :=
  Lieb.normImmanant_le_permanent

/-- Explicit large-order Lieb permanental dominance for all complex Hermitian positive semidefinite
matrices of order `n ≥ 10 ^ 132`. -/
public theorem problem_normImmanant_le_permanent_of_ge_10_132 :
    ∀ n : ℕ, 10 ^ 132 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (Lieb.normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (Lieb.normImmanant p A).re ≤ A.permanent.re :=
  Lieb.normImmanant_le_permanent_of_ge_10_132

/-- Qualitative Lieb permanental dominance for complex positive semidefinite matrices of
sufficiently large order (Theorem 1.3 in `paper/paper.tex`). -/
public theorem problem_exists_normImmanant_le_permanent :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (Lieb.normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (Lieb.normImmanant p A).re ≤ A.permanent.re :=
  Lieb.exists_normImmanant_le_permanent

/-- Ordinary Lieb permanental dominance for all partitions of Durfee rank at most `7` at every
order `n : ℕ`. -/
public theorem problem_normImmanant_le_permanent_of_durfeeRank_le_seven :
    ∀ n : ℕ, ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ 7 →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (Lieb.normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (Lieb.normImmanant p A).re ≤ A.permanent.re :=
  Lieb.normImmanant_le_permanent_of_durfeeRank_le_seven

/-- Small-order Lieb permanental dominance for all complex Hermitian positive semidefinite
matrices of order `n ≤ 63`. -/
public theorem problem_normImmanant_le_permanent_of_le_63 :
    ∀ n : ℕ, n ≤ 63 → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (Lieb.normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (Lieb.normImmanant p A).re ≤ A.permanent.re :=
  Lieb.normImmanant_le_permanent_of_le_63
