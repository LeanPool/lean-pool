/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200OuterMeter
public import LeanPool.ConservedThermalRegister.C200NativeOuter

/-! # Same C200 observable stream, same per-word decoder, executable finite-field output -/

@[expose] public section

namespace C200.Coding.Resource
open Polynomial C200.Entropy.Pulse U3
variable {F : Type*} [Field F] [DecidableEq F]

/--
On *every* vector, including errors outside the designed radius, the dense receiver returns
the field coefficients of the published origin decoder's polynomial quotient. -/
theorem outer_value_all {n : ℕ} (k t : ℕ) (a y : Fin n → F) :
    vpoly (outerDecode k t a y).1 =
      poly (numeratorCoeffs (wbSolve k t a y)) /
        (X ^ t + poly (locatorCoeffs (wbSolve k t a y))) :=
  by
  rw [(outerDecode_spec k t a y).1]
  unfold wbMessage
  rw [denseQuot_exact]
  have toFn {m : ℕ} (f : Fin m → F) : vpoly (Vector.ofFn f) = poly f := by
    unfold vpoly
    congr 1; funext i; simp
  rw [toFn, toFn]

/-- No latent read, true error set, or hidden symbol is introduced: this equality holds
pointwise in the actual register observation for the same codebook and hard decisions. -/
theorem same_native_decoding {n L b k m : ℕ} (k₀ t : ℕ) (nodes : Fin n → F) (c : Fin m → G L)
    (A : Side L k → Finset (G L)) (back : Fin m → F) (y : Fin (k + 1) → G (n * L + b)) :
    let word := fun i => readSymbol c A back i y
    vpoly (outerDecode k₀ t nodes word).1 = readPolynomial k₀ t nodes c A back y ∧
      (outerDecode k₀ t nodes word).2 ≤
        n * (k₀ + 4 * t + 1) + 2 * (n + 1) * (k₀ + t + t) * (k₀ + t + t + 1) + 2 * k₀ * t :=
  by
  intro word
  exact ⟨outer_value_all k₀ t nodes word, (outerDecode_spec k₀ t nodes word).2⟩
end C200.Coding.Resource
