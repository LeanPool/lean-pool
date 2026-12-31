/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.SymH
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Bud

/-! Symbolic semisimplicity and Bud detection signature. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

open North

/-- Tuple witness for detecting the eigenvalues to precision r. -/
def Heard (p : Primes) (N r : ℕ) (t : Primes → ℤ_[p]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → SymH p t)
      (d : ι → SymH p t →ₗ[ℤ_[p]] Divs p),
    (∀ i, Fixed (Level.gamma0 N) (x i)) ∧
    (∑ i, d i (x i)) = Divs.coin p r ∧
    ∀ᶠ q in cofinite, (∑ i, d i (Hec q (x i))) = t q • Divs.coin p r

/-- The assumption of two properties of symbols: detection of `Step` data by `Heard`, and a
semisimplicity statement for Hecke. -/
class Voice : Prop where
  detect {p : Primes} {N r : ℕ} {t : Primes → ℤ_[p]} :
    2 < p.val → Diagnostic p t → N ≠ 0 → Step p N r t → Heard p N r t
  simple {p : Primes} {t : Primes → ℤ_[p]} {L : Level} :
    2 < p.val → Diagnostic p t → L.Good →
    ∀ᶠ q in cofinite, ∀ (a : QL p) (x y : QL p →ₗ[ℤ_[p]] SymH p t),
      (∀ b, Fixed L (x b)) → (∀ b, Fixed L (y b)) →
      (∀ b, Hec q (x b) = x (a*b) + y b) →
      (∀ b, Hec q (y b) = y (a*b)) → y = 0

end OAI.NumberTheory.RankCircuits.XL.Classic
