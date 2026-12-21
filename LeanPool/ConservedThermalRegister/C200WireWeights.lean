/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ModWire

/-! # Actual signed physical coefficients by Boolean recurrence at native width -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3

/-- Roll the two consecutive printed weights modulo 2^h. A shift supplies
the factor four; only binary subtraction sees full-width operands. -/
def weightWires (h : ℕ) : ℕ → (List Bool × List Bool) × ℕ
  | 0 => ((pad h [], pad h [true]), 4 * h + 2)
  | n + 1 =>
    let p := weightWires h n
    let shifted := shiftMod h 2 p.1.1
    let z := minusMod h p.1.2 shifted
    ((p.1.2, z.1), p.2 + z.2 + 2 * h + 4)

/-- Every coefficient used in physical charge evaluation/peeling is its
true signed recurrence reduced into h wires, with a single linear pass in n. -/
theorem weightWires_spec (h n : ℕ) :
    let p := weightWires h n
    residue h p.1.1 = (F n : G h) ∧
      residue h p.1.2 = (F (n + 1) : G h) ∧
        p.1.1.length = h ∧ p.1.2.length = h ∧ p.2 ≤ 4 * h + 2 + n * (11 * h + 5) :=
  by
  induction n with
  | zero => simp only [weightWires, residue_pad, (pad_spec ..).1]; simp [residue, value, F]
  | succ n ih =>
    obtain ⟨a, b, al, bl, c⟩ := ih
    let p := weightWires h n
    let x := shiftMod h 2 p.1.1
    have sh := shiftMod_spec h 2 p.1.1
    have sub := minusMod_spec h p.1.2 x bl sh.2
    dsimp only [weightWires]
    refine ⟨b, ?_, bl, sub.2.1, ?_⟩
    · rw [sub.1, sh.1, b, a]; simp only [F, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring
    · have extra := sub.2.2
      change p.2 ≤ _ at c
      change p.2 + (minusMod h p.1.2 x).2 + 2 * h + 4 ≤ _
      rw [Nat.add_mul, one_mul]; omega

/-- Forward native global charge on a binary command, computed entirely by
bounded bit-wire recurrence and returning the actual work counter. -/
def packWires (h : ℕ) : (d : ℕ) → (Fin d → Bool) → List Bool × ℕ
  | 0, _ => (pad h [], 2 * h + 1)
  | n + 1, b =>
    let old := packWires h n (fun i => b i.castSucc)
    let w := weightWires h n
    let x := shiftMod h 1 old.1
    let next := if b (Fin.last n) then plusMod h x w.1.2 else (x, 0)
    (next.1, old.2 + w.2 + next.2 + 2 * h + 4)

/-- The original raw charge of *every* input, not a finite test vector.
At h=d this returns a literal register encoding of U3.addr. -/
theorem packWires_spec (h d : ℕ) (b : Fin d → Bool) :
    residue h (packWires h d b).1 = (raw d (fun i => bit (b i)) : G h) ∧
      (packWires h d b).1.length = h ∧
        (packWires h d b).2 ≤ 2 * h + 1 + d * ((d + 1) * (11 * h + 5) + 14 * h + 7) :=
  by
  induction d with
  | zero => simp only [packWires, residue_pad, (pad_spec ..).1]; simp [residue, value, raw]
  | succ n ih =>
    let old := packWires h n (fun i => b i.castSucc)
    let w := weightWires h n
    let x := shiftMod h 1 old.1
    have prev := ih (fun i => b i.castSucc)
    obtain ⟨_, weight, _, wl, cost⟩ := weightWires_spec h n
    have sh := shiftMod_spec h 1 old.1
    have add := plusMod_spec h x w.1.2 sh.2 wl
    have modx : residue h x = 2 * (raw n (fun i => bit (b i.castSucc)) : G h) := by
      rw [sh.1, pow_one, prev.1]
    have q1 := prev.2.2
    have q2 := add.2.2
    have q3 : w.2 ≤ 4 * h + 2 + n * (11 * h + 5) := cost
    have q4 : old.2 ≤ 2 * h + 1 + n * ((n + 1) * (11 * h + 5) + 14 * h + 7) := q1
    cases e : b (Fin.last n) <;>
        simp only [packWires, e, Bool.false_eq_true, ite_false, ite_true] <;>
      refine ⟨?_, ?_, ?_⟩
    · rw [modx]; simp [raw, e, bit]
    · exact sh.2
    · change old.2 + w.2 + 0 + 2 * h + 4 ≤ _; nlinarith only [q4, q3]
    · rw [add.1, modx, weight]; simp [raw, e, bit]
    · exact add.2.1
    · change old.2 + w.2 + (plusMod h x w.1.2).2 + 2 * h + 4 ≤ _; nlinarith only [q4, q3, q2]

end C200.Coding.InnerBits
