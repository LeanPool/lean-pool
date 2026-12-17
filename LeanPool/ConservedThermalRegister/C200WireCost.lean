/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireCodec

/-! # One common polynomial in original specimen depth for the coupled message read/write -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 InnerScan C200.Coding Resource Resource.Binary Polynomial

/-- The original physical carry array never has more elements than the native
(k+1)-dimensional charge array, independently of how large the cutoff was. -/
theorem memo_carries {R k L m p : ℕ} (name : Fin R → ℕ → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den D : ℕ) (g₁ g₂ : G L) :
    (memoMachine L k m name p blank read num den D g₁ g₂).1.carry.length ≤
      (nativeAlphabet L k).size :=
  by
  simpa only [memoMachine, measuredBuild, runCarries_spec] using
    (carryList_spec (k := k) (D ^ 2) g₁ g₂).2

/-- A single uniform polynomial for an execution of either the coefficient
writer or receiver. Overestimates support widths with a power of D; does not
charge physical waiting as computational time or hide exponential-in-D terms. -/
noncomputable def codecPolynomial (M k : ℕ) : ℕ[X] :=
  let D : ℕ[X] := X
  let q : ℕ[X] := (2 * (D + 1)) ^ M
  let s : ℕ[X] := (2 * (D + 1)) ^ (M * (k + 1))
  let K : ℕ[X] := C (k + 1)
  let seek := q * (10 * q * q + q + 1)
  let setup := q * (q * (q + 1 + seek + 1) + 1 + 1)
  let field := q + 1 + seek + 10 * q * q + q + 1
  let block :=
    K * (2 * q + 1 + q * ((q + 1) * (11 * q + 5) + 14 * q + 7)) +
      (2 * q) * (s * (4 * s + K * (23 * q + 3) + 1) + 1)
  let ops := D * (D + 4 * D + 1) + 2 * (D + 1) * (D + D + D) * (D + D + D + 1) + 2 * D * D
  (D * (40 * (q + 1) ^ 3) + D * (2 * q + 1) + D + D * (2 * D) * field + setup) +
    (K * (40 * (D + 1) ^ 3) + D * block + (setup + ops * field))

/-- Same finite code, at every physical geometry with nL+b=D. Both
real run counters are bounded by the single polynomial, uniformly in payload
and observation. Claimed here: finite field/solve, charge IO and hard test.
Precomputed lookup-table generation is not included in this IO bound. -/
theorem codec_poly {D M k w n m b : ℕ} (hw : 0 < w) (span : w ≤ geom M D)
    (dims : n * geom M D + b = D) (nn : n ≤ D) (mm : m ≤ D) (zz : ℕ) (zt : zz ≤ D)
    (space : n ≤ 2 ^ w) (tab : Tables (geom M D) k (2 ^ w)) (room : 2 ^ w ≤ tab.kept.card)
    (items : tab.carry.length ≤ (nativeAlphabet (geom M D) k).size) (msg : Fin m → Word w)
    (rawY : Fin (k + 1) → List Bool) :
    (wireWrite (b := b) hw space tab room msg).2 +
        (wireReadMsg (b := b) (m := m) hw space tab zz rawY).2 ≤
      (codecPolynomial M k).eval D :=
  by
  let L := geom M D
  let Q := (2 * (D + 1)) ^ M
  let S := (2 * (D + 1)) ^ (M * (k + 1))
  have nb : 2 ^ w ≤ Q := alphabet_bound_geom span
  have ww : w ≤ Q := Nat.lt_two_pow_self.le.trans nb
  have LL : L ≤ Q :=
    Nat.lt_two_pow_self.le.trans (alphabet_bound_geom (M := M) (d := D) (w := L) le_rfl)
  have rem : b ≤ D := by omega
  have sb : (nativeAlphabet (geom M D) k).size ≤ S := full_state_bound M D k
  have hb : tab.carry.length ≤ S := items.trans sb
  have wr := (wireWrite_spec (b := b) hw space tab room msg).2
  have rd := (wireReadMsg_spec (m := m) (b := b) hw space tab zz rawY).2
  apply (Nat.add_le_add wr rd).trans
  rw [dims]
  simp only [codecPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
    checkBudget, lookupBudget, fieldOpBudget, blockCost,
    C200.Protected.ArrayCore.binaryPrimitivePrice, C200.Protected.ArrayCore.binaryInversePrice]
  dsimp only [L, Q, S] at nb ww LL sb hb
  gcongr

end C200.Coding.InnerBits
