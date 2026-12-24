/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireCap

/-! # Replacing the original irrational-looking list capacity with a costed Boolean circuit -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource

/-- Output the singleton bit at position n; builds the dyadic threshold
2^n by fixed wiring, not arithmetic exponentiation. -/
def powerWire (n : ℕ) : List Bool :=
  List.replicate n false ++ [true]

theorem powerWire_spec (n : ℕ) : (powerWire n).length = n + 1 ∧ value (powerWire n) = 2 ^ n :=
  by
  induction n with
  | zero => simp [powerWire, value]
  | succ n
    ih =>
    have e : powerWire (n + 1) = false :: powerWire n := by
      simp [powerWire, List.replicate_succ]
    simp [e, value, ih, pow_succ, Nat.mul_comm]

/-- Concrete threshold output and paid gate bound, including initialization. -/
def thresholdW (num den L : ℕ) :=
  let a := num * L
  let H := a * (den + 1) + 1
  let one := powerWire a
  let out := capSearch H den one a (pad H []) (pad H one)
  (out.1, out.2 + 6 * H + 3)

/-- The threshold of the genuine stable top-list computation is reproduced
exactly even on equality, and every loop uses polynomially many real bit gates. -/
theorem thresholdW_spec (num den L : ℕ) :
    let a := num * L
    let H := a * (den + 1) + 1
    value (thresholdW num den L).1 = exactCap num den L ∧
      (thresholdW num den L).2 ≤ a * capPrice H den + 6 * H + 3 :=
  by
  intro a H
  let bits := powerWire a
  have v : value bits = 2 ^ a := (powerWire_spec a).2
  have depth : a < H := by dsimp [H]; rw [Nat.mul_add, Nat.mul_one]; omega
  have fit : (2 : ℕ) ^ a < 2 ^ H := Nat.pow_lt_pow_right (by decide : 1 < 2) depth
  have low : value (pad H []) = 0 := by simp [(pad_spec ..).2, value]
  have high : value (pad H bits) = 2 ^ a := by rw [(pad_spec ..).2, v, Nat.mod_eq_of_lt fit]
  have mast : ((2 : ℕ) ^ a) ^ den < 2 ^ H := by
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2); dsimp [H]; rw [Nat.mul_add, Nat.mul_one];
    omega
  have c :=
    capSearch_spec H den bits
      (by rw [show bits.length = a + 1 from (powerWire_spec ..).1]; omega) a (pad H [])
      (pad H bits) (pad_spec ..).1 (pad_spec ..).1 (by simp [low]) (by rw [high]; exact mast)
  refine ⟨?_, (Nat.add_le_add_right (Nat.add_le_add_right c.2 _) _)⟩
  simpa only [thresholdW, exactCap, low, high, v, bits, H, a] using c.1

end C200.Coding.InnerBits
