/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CapNative

/-! # Full-width table reads with explicit per-bit multiplexers for integer ranking -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Finset

/-- Open every output wire of one ROM word in parallel. Addresses select
among exactly 2^a rows, each of mathematical width H; high zeros are padded. -/
def wideROM (a H : ℕ) (t : Fin (2 ^ a) → List Bool) (address : List Bool) : List Bool × ℕ :=
  let out :=
    Vector.ofFn fun j : Fin H => wireRead a (fun i => (t i)[j.val]?.getD false) address
  (List.ofFn fun j : Fin H => out[j].1, ∑ j : Fin H, out[j].2)

/-- Exact stored word and a Boolean ROM budget, with no constant-time indexing
assumption. The vector is read under the exact valid address. -/
theorem wideROM_spec (a H : ℕ) (t : Fin (2 ^ a) → List Bool) (width : ∀ i, (t i).length = H)
    (q : List Bool) (fit : value q < 2 ^ a) :
    (wideROM a H t q).1 = t ⟨value q, fit⟩ ∧ (wideROM a H t q).2 ≤ H * (4 * 2 ^ a) :=
  by
  have eq (j : Fin H) := (wireRead_spec a (fun i => (t i)[j.val]?.getD false) q fit)
  constructor
  · apply List.ext_getElem
    · simp [wideROM, width]
    · intro i hi hr
      have z : i < H := by simpa [wideROM] using hi
      simpa [wideROM, List.getElem?_eq_getElem hr] using (eq ⟨i, z⟩).1
  · have c :=
      sum_le_sum (s := univ)
        (fun (j : Fin H) _ =>
          (Nat.le_add_right (wireRead a (fun i => (t i)[j.val]?.getD false) q).2 4).trans
            (eq j).2.le)
    simpa [wideROM] using c

/-- Mixed-radix native array application uses its actual packed charge wires,
not a supplied table oracle. -/
def fetchWord {L k : ℕ} (H : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (v : Bundle L k) :=
  let a := (k + 1) * L
  let table := fun i : Fin (2 ^ a) =>
    t ⟨i.val, by simpa [a, nativeAlphabet, pow_mul, Nat.mul_comm] using i.isLt⟩
  let z := wideROM a H table (flatten L (k + 1) v)
  (z.1, z.2 + 2 * a + 1)

/-- A query returns exactly the indexed integer field in the original table. -/
theorem fetchWord_spec {L k : ℕ} (H : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (width : ∀ i, (t i).length = H) (v : Bundle L k) :
    (fetchWord H t v).1 = t ((nativeAlphabet L k).index v) ∧
      (fetchWord H t v).2 ≤ H * (4 * (nativeAlphabet L k).size) + 2 * ((k + 1) * L) + 1 :=
  by
  let a := (k + 1) * L
  let table := fun i : Fin (2 ^ a) =>
    t ⟨i.val, by simpa [a, nativeAlphabet, pow_mul, Nat.mul_comm] using i.isLt⟩
  have same : 2 ^ a = (nativeAlphabet L k).size := by
    simp [a, nativeAlphabet, pow_mul, Nat.mul_comm]
  have f : value (flatten L (k + 1) v) < 2 ^ a := by
    rw [native_wire_index, same]
    exact Fin.isLt _
  have z := wideROM_spec a H table (fun i => width _) (flatten L (k + 1) v) f
  constructor
  · change (wideROM a H table _).1 = t _
    rw [z.1]
    exact congrArg t (Fin.ext (native_wire_index ..))
  · change (wideROM a H table _).2 + 2 * a + 1 ≤ _
    rw [← same]; omega

end C200.Coding.InnerBits
