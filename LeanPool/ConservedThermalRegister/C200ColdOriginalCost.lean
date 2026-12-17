/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdCachedCircuit
public import LeanPool.ConservedThermalRegister.C200OriginalWidth

/-! # Original specimen-depth bound for the complete cold Gaussian array of signed ticks
A fixed polynomial-time parameter-name output has a polynomial bit-size bound in b.
That alone bounds the full cached likelihood circuit and the address space at the original
logarithmic block schedule. No uniformity in a vanishing temperature or R↑C is asserted. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource C200.CloudOriginalWidth
/-- All parts of the explicitly exhibited natural polynomial fee are monotone in both
real input parameters: the bit-height of the rational name, and requested precision. -/
theorem rowFee_mono {H H' b b' : ℕ} (h : H ≤ H') (hb : b ≤ b') :
    rowCircuitFee H b ≤ rowCircuitFee H' b' :=
  by
  unfold rowCircuitFee addressHeight nativeExpFee kernelFee taylorWidth stepFee mulFee addFee
    projectFee squarePay coldPostFee cacheWidth divFee scanFee
  dsimp only [cacheWidth]
  gcongr
/-- A pure, explicit polynomial in the original specimen depth d for fixed K,M,A,E.
Q is a deliberately loose bound on the bit precision itself, as well as on 2^b. -/
def originalRowFee (K M A E d : ℕ) : ℕ :=
  let Q := (2 * (d + 1)) ^ (K * M)
  rowCircuitFee (A * (Q + 1) ^ E) Q
/-- On the actual requested width, output ticks are the native ones, their dyadic
denominator is polynomial in original d, and the charge for the whole Gaussian-row
circuit is bounded by a displayed polynomial in d, without assuming a hidden bound
on the derived exponent or any thermal likelihood. -/
theorem original_depth_cold_circuit {B : Box} {b H K M A E d : ℕ} (fit : B.Fits H)
    (lo : 0 < B.cold) (hi : 0 < B.hot) (precision : b ≤ K * (((d + 1).log2 + 1) * M))
    (name_bits : H ≤ A * (b + 1) ^ E) :
    (∀ i, value ((actualRowCircuit B b H).rows.get i) = filled (nativeCell B b b) (2 ^ b) i) ∧
      2 ^ b ≤ (2 * (d + 1)) ^ (K * M) ∧
        (actualRowCircuit B b H).pay ≤ originalRowFee K M A E d :=
  by
  have addr : 2 ^ b ≤ (2 * (d + 1)) ^ (K * M) := by
    simpa using packed_address_count_le 1 K M d b precision
  have wid := (Nat.lt_two_pow_self (n := b)).le.trans addr
  obtain ⟨v, c⟩ := actualRowCircuit_ok fit lo hi
  have size : H ≤ A * (((2 * (d + 1)) ^ (K * M)) + 1) ^ E :=
    name_bits.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right wid _) _))
  exact ⟨v, addr, c.trans (rowFee_mono size wid)⟩
end C200.Coding.InnerBits
