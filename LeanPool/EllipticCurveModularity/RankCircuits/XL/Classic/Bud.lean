/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Stages
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Sky

/-! Bud: approximate modularity of an eigensystem of weight two. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open North UpperHalfPlane CongruenceSubgroup

/-- The `n`-th coefficient of the `q`-expansion of `f`, transported into `QL p` by `beam p`. -/
def heard (p : Nat.Primes) (f : ℍ → ℂ) (n : ℕ) : QL p :=
  beam p ((qExpansion 1 f).coeff n)

/-- The sequence `a` is normalized and satisfies the Hecke relation for `t` at large primes, modulo
`p^r`. -/
def Fresh (p : Nat.Primes) (r : ℕ) (t : Nat.Primes → ℤ_[p])
    (a : ℕ → QL p) : Prop :=
  ‖a 1 - 1‖ ≤ (p : ℝ)⁻¹ ^ r ∧
  ∃ B : ℕ, ∀ q : Nat.Primes, B < q.val → ∀ n : ℕ, 0 < n → Rough B n →
    ‖a (q.val * n) + (if q.val ∣ n then (q : QL p) * a (n/q.val) else 0) - t q • a n‖
      ≤ (p : ℝ)⁻¹ ^ r

/-- Some weight-two modular form on `Gamma0 N` has coefficients satisfying the eigensystem `t`
modulo `p^r`. -/
def Step (p : Nat.Primes) (N r : ℕ) (t : Nat.Primes → ℤ_[p]) : Prop :=
  ∃ f : ModularForm (Gamma0 N) 2, Fresh p r t (heard p f)

/-- The system `t` is approximately modular to every precision `p^r`, at levels `N * p^e`. -/
def Bud (p : Nat.Primes) (N : ℕ) (t : Nat.Primes → ℤ_[p]) : Prop :=
  ∀ r : ℕ, ∃ e : ℕ, Step p (N * p.val^e) r t

end OAI.NumberTheory.RankCircuits.XL.Classic
