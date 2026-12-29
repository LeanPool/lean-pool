/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.SymH
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.Wind

/-! Short-depth Hecke signals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

variable (p : Primes)
variable {X : Type} [AddCommGroup X] [DistribMulAction GA X]
  [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]

/-- The action of the local group `Kq p` at `p` on `X` by `ℤ_p`-linear endomorphisms. -/
def wheel : Kq p →* Module.End ℤ_[p] X where
  toFun g := {
    toFun := (hereK p g • ·)
    map_add' := smul_add _
    map_smul' := smul_comm _ }
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' g h := LinearMap.ext fun _ => by simp [mul_smul]

@[simp] theorem wheel_apply (g : Kq p) (x : X) : wheel p g x = hereK p g • x := rfl

/-- `x` has full level `N` away from `p`, and at `p` either has full level `N` or satisfies
`Iw.Cool` with depth `d`. -/
def Short (N d : ℕ) (x : X) : Prop :=
  (∀ q, q ≠ p → Stable q (Level.full N q) x) ∧
    (Stable p (Level.full N p) x ∨ Iw.Cool (Iw.kPieces (wheel p)) d x)

/-- A diagnostic system `t` realized modulo every `p^r` by short-depth eigensymbols of exact order
`p^r`. -/
def Signal (t : Primes → ℤ_[p]) : Prop :=
  Diagnostic p t ∧
  ∃ N B C : ℕ, N ≠ 0 ∧ ∀ r : ℕ, 0 < r → ∃ x : SymH p t,
    Short p N (C*r) x ∧ p.val^r • x = 0 ∧ p.val^(r-1) • x ≠ 0 ∧
    ∀ q : Primes, B < q.val → Hec q x = t q • x

end OAI.NumberTheory.RankCircuits.XL.Classic
