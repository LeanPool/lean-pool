/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Jacobson.Radical

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

/-! # The Jacobson radical of a power series ring

For an arbitrary (possibly noncommutative) ring `R`, the Jacobson radical of `R⟦X⟧` is the
preimage of `J(R)` under `constantCoeff`:

`mem_jacobson_powerSeries_iff : f ∈ Ring.jacobson R⟦X⟧ ↔ constantCoeff f ∈ Ring.jacobson R`.

The whole content is Mathlib's `PowerSeries.isUnit_iff_constantCoeff` — which, unlike most of the
power-series inverse API, is already stated at `[Ring R]` generality (noncommutative) — combined
with TauCeti's elementwise description `TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left`
(`x ∈ J(R) ↔ ∀ y, IsUnit (1 + y * x)`).

This is the exact opposite of the polynomial situation: `J(R[X])` is always *nil* (Amitsur), while
`J(R⟦X⟧)` always contains `X`, which is neither zero nor nilpotent. It is therefore the standard
`MP14` ("passes to power series rings") refuter for every property whose content is "`J(R)` is
small": semiprimitive (`P6`), nilpotent radical (`P21`), nil radical (`P22`), and any of their
relatives. Conversely it makes `MP14` *true*, for free, for properties that only constrain
`R ⧸ J(R)` or the lifting of idempotents mod `J` (`P26`), since
`R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` via `constantCoeff`.

`MP12`/`MP14` infrastructure. -/

@[expose] public section

namespace DartLean

open PowerSeries



variable {R : Type*} [Ring R]

/-- **The Jacobson radical of `R⟦X⟧` is `constantCoeff⁻¹(J(R))`**, for any ring `R`. -/
theorem mem_jacobson_powerSeries_iff {f : R⟦X⟧} :
    f ∈ Ring.jacobson R⟦X⟧ ↔ constantCoeff f ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro hf y
    have h1 := (hf (C y)).map (constantCoeff (R := R))
    simpa using h1
  · intro hf g
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using hf (constantCoeff g)

/-- `X` always lies in the Jacobson radical of `R⟦X⟧`: `1 + gX` has invertible constant
coefficient, hence is a unit. -/
theorem X_mem_jacobson_powerSeries : (X : R⟦X⟧) ∈ Ring.jacobson R⟦X⟧ := by
  rw [mem_jacobson_powerSeries_iff, constantCoeff_X]
  exact Submodule.zero_mem _

/-- **A power series ring over a nontrivial ring is never semiprimitive** (`P6`'s `MP14`
refuter). -/
theorem jacobson_powerSeries_ne_bot [Nontrivial R] : Ring.jacobson R⟦X⟧ ≠ ⊥ := by
  intro h
  have hX : (X : R⟦X⟧) ∈ Ring.jacobson R⟦X⟧ := X_mem_jacobson_powerSeries
  rw [h, Ideal.mem_bot] at hX
  exact PowerSeries.X_ne_zero hX

/-- `X` is not nilpotent in `R⟦X⟧` (`P22`'s `MP14` refuter, together with
`X_mem_jacobson_powerSeries`). -/
theorem not_isNilpotent_X_powerSeries [Nontrivial R] : ¬ IsNilpotent (X : R⟦X⟧) := by
  rintro ⟨k, hk⟩
  have h := congrArg (coeff k) hk
  rw [coeff_X_pow_self] at h
  simp at h

/-- `(X)^k ≤ J(R⟦X⟧)^k`: the powers of `X` witness the failure of nilpotency of `J(R⟦X⟧)`. -/
theorem X_pow_mem_jacobson_powerSeries_pow (k : ℕ) :
    (X : R⟦X⟧) ^ k ∈ (Ring.jacobson R⟦X⟧) ^ k := by
  induction k with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ k ih =>
    rw [Submodule.pow_succ, pow_succ]
    exact Ideal.mul_mem_mul ih X_mem_jacobson_powerSeries

/-- **A power series ring over a nontrivial ring never has nilpotent Jacobson radical**
(`P21`'s `MP14` refuter). -/
theorem not_isNilpotent_jacobson_powerSeries [Nontrivial R] :
    ¬ IsNilpotent (Ring.jacobson R⟦X⟧) := by
  rintro ⟨k, hk⟩
  rw [Submodule.zero_eq_bot] at hk
  have hX := X_pow_mem_jacobson_powerSeries_pow (R := R) k
  rw [hk, Ideal.mem_bot] at hX
  exact not_isNilpotent_X_powerSeries ⟨k, hX⟩

end DartLean
