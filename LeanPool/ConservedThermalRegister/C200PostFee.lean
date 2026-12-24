/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PostWire

/-! # Uniform explicit cost expression for the native inner postprocessor -/

@[expose] public section

namespace C200.Coding.InnerBits

/-- All terms are nonnegative polynomial operations in the independently
bounded native length, state count, scalar alphabet, augmented digit width,
number of centers, rank fraction constants and squared carry radius. This same
expression will be evaluated as a polynomial in original depth. -/
def postFee {A : Type*} [CommSemiring A] (L k H W num den J states alphabet centers : A) :
    A :=
  let mac := fun h : A => h * (6 * (3 * h) + 1) + 6 * (3 * h) + h + 1
  let a := num * L
  let h := a * (den + 1) + 1
  let mulCost := h * (6 * (3 * h) + 1) + 4 * h + 2
  let thresh := a * (30 * (h + 1) + den * mulCost + 6 * (h + 1) + 10) + 6 * h + 3
  let rank := 2 * (k * (8 * L + 1)) + 2 * (H * (4 * states) + 2 * ((k + 1) * L) + 1) + 6 * H
  let bm :=
    states * (k * (9 * L + 1) + alphabet ^ 2 * (rank + 2 * L + 2) + alphabet * (12 * L + 2))
  let trial :=
    2 * (9 * L + 1) + 2 * (L * (6 * (3 * L) + 1) + 2 * L + 1) + (8 * L + 1) + (12 * L + 1)
  let carries :=
    states *
      ((k + 1) * ((2 * J + 1) * ((2 * J + 1) * (trial + 1) + 1) + 1) + 2 * ((k + 1) * L) + 1)
  let rivals :=
    states ^ 2 * ((k + 1) * (9 * L + 1)) +
      alphabet *
        (states * (mac H + states ^ 2 * (4 * states + (k + 1) * (23 * L + 3) + 1)) + 2 * H +
          1)
  let bump :=
    centers * (mac W + (2 * (9 * L + 1 + H * (4 * alphabet)) + 10 * W + 1)) + 2 * W + 1
  let book := centers * ((alphabet + 1) * (bump + 6 * W + (W + L) + 1) + L * centers + 1)
  let keep :=
    (alphabet * (mac W + H) + 2 * W + 1) + W * (6 * (3 * W) + 1) + W + 1 +
      centers *
        (centers * (mac W + 9 * L + 1 + H * (4 * alphabet)) + 2 * W + 1 +
                W * (6 * (3 * W) + 1) +
              18 * W +
            W +
          1)
  2 * H * states + thresh + bm + carries + rivals + book + keep
end C200.Coding.InnerBits
