/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TaggedROM

/-! # Dynamic-program predecessor access, from physical shift to a stored word -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Resource InnerScan Finset

/-- Compute a predecessor in the *original* physical recurrence, unpacking
the state address into limbs and repacking the shifted coordinate with bit
arithmetic; then read the selected word including its length-validity wires. -/
def routedFetch {R k p : ℕ} (L H i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (j : Fin R) (x : Sites p) (v : Vector (List Bool) (nativeAlphabet L k).size)
    (s : Fin (nativeAlphabet L k).size) : List Bool × ℕ :=
  let shift := offsetWire L i blank read j x
  let diff := diffW shift.1 ((nativeAlphabet L k).label s)
  let addr := flatten L (k + 1) diff.1
  let tape := fun h : Fin (2 ^ ((k + 1) * L)) =>
    v[h.val]'(by simpa [nativeAlphabet, pow_mul, Nat.mul_comm] using h.isLt)
  let q := exactROM ((k + 1) * L) H tape addr
  (q.1, shift.2 + diff.2 + 4 * ((k + 1) * L) + 1 + q.2)

/-- Complete uniform per-address manufacturing and access bound; the ROM
may read the entire state bank, instead of assuming random-access RAM. -/
def fetchFee (L k H : ℕ) :=
  offsetFee L k + (k + 1) * (9 * L + 1) + 4 * ((k + 1) * L) + 1 +
    (H * (8 * (nativeAlphabet L k).size + 2) + 3 * H + 1)

theorem routedFetch_spec {R k p : ℕ} (L H i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (x : Sites p)
    (v : Vector (List Bool) (nativeAlphabet L k).size)
    (width : ∀ s : Fin (nativeAlphabet L k).size, v[s].length ≤ H)
    (s : Fin (nativeAlphabet L k).size) :
    (routedFetch L H i blank read j x v s).1 =
        v[(nativeAlphabet L k).index
            ((nativeAlphabet L k).label s - scalarShift blank read site i j x)] ∧
      (routedFetch L H i blank read j x v s).2 ≤ fetchFee L k H :=
  by
  let off := offsetWire L i blank read j x
  let diff := diffW off.1 ((nativeAlphabet L k).label s)
  let addr := flatten L (k + 1) diff.1
  let K := (k + 1) * L
  have sz : 2 ^ K = (nativeAlphabet L k).size := by
    simp [K, nativeAlphabet, pow_mul, Nat.mul_comm]
  let t := fun h : Fin (2 ^ K) => v[h.val]'(by rw [← sz]; exact h.isLt)
  have os := offsetWire_spec L i ix blank read j x;
  have ds := diffW_spec off.1 ((nativeAlphabet L k).label s)
  have atAddr : value addr = ((nativeAlphabet L k).index diff.1).val := native_wire_index ..
  have ok : value addr < 2 ^ K := by rw [sz, atAddr]; exact Fin.isLt _
  have q := exactROM_spec K H t (fun b => width ⟨b.val, by rw [← sz]; exact b.isLt⟩) addr ok
  constructor
  · change (exactROM K H t addr).1 = _
    rw [q.1]; dsimp only [t];
    simp only [atAddr, show diff.1 = _ from ds.1, show off.1 = _ from os.1]; rfl
  · have qt := q.2; rw [sz] at qt
    exact
      Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add os.2 ds.2) _) _) qt
end C200.Coding.InnerBits
