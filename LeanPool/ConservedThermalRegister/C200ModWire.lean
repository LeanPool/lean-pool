/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireAddress

/-! # Signed native modular operations realized as finite Boolean wires -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3

/-- The zero-padded low h wires. Unlike bare list.take this is exactly h bits. -/
def pad (h : ℕ) (a : List Bool) :=
  (a.take h) ++ List.replicate (h - (a.take h).length) false

private theorem zeroes (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

/-- Fixed-width register preserves exactly the native signed cyclic class. -/
theorem pad_spec (h : ℕ) (a : List Bool) :
    (pad h a).length = h ∧ value (pad h a) = value a % 2 ^ h :=
  by
  constructor
  · simp [pad]
  · simp [pad, value_append, zeroes, mask_value]

/-- Semantic interpretation of a bit array in the original periodic register. -/
def residue (h : ℕ) (a : List Bool) : G h :=
  (value a : G h)

theorem residue_pad (h : ℕ) (a : List Bool) : residue h (pad h a) = residue h a :=
  by
  unfold residue; rw [(pad_spec ..).2]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by simp [Nat.ModEq])

/-- Costed h-bit addition, exact on arbitrary signed representatives. -/
def plusMod (h : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let v := plus a b false
  (pad h v.1, v.2 + 2 * h + 1)

theorem plusMod_spec (h : ℕ) (a b : List Bool) (ha : a.length = h) (hb : b.length = h) :
    residue h (plusMod h a b).1 = residue h a + residue h b ∧
      (plusMod h a b).1.length = h ∧ (plusMod h a b).2 ≤ 8 * h + 1 :=
  by
  obtain ⟨v, _, c⟩ := plus_spec a b false
  refine ⟨?_, (pad_spec ..).1, ?_⟩
  · change residue h (pad h _) = _; rw [residue_pad]; simp [residue, v]
  · change (plus a b false).2 + 2 * h + 1 ≤ _; rw [c, ha, hb, max_self]; omega

/-- Subtract by inverting the second full-width operand and carrying in one.
The output works for unsigned or signed native coefficients without sign branching. -/
def minusMod (h : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let v := plus a (b.map (!·)) true
  (pad h v.1, v.2 + 3 * h + 1)

theorem minusMod_spec (h : ℕ) (a b : List Bool) (ha : a.length = h) (hb : b.length = h) :
    residue h (minusMod h a b).1 = residue h a - residue h b ∧
      (minusMod h a b).1.length = h ∧ (minusMod h a b).2 ≤ 9 * h + 1 :=
  by
  obtain ⟨v, _, c⟩ := plus_spec a (b.map (!·)) true
  refine ⟨?_, (pad_spec ..).1, ?_⟩
  · change residue h (pad h _) = _; rw [residue_pad]
    have nat := not_value b; rw [hb] at nat
    have ringeq := congrArg (fun t : ℕ => (t : G h)) nat
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at ringeq
    change ((value (plus a (b.map (!·)) true).1 : ℕ) : G h) = _
    rw [v]; simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_one, residue]
    linear_combination ringeq
  · change (plus a (b.map (!·)) true).2 + 3 * h + 1 ≤ _
    rw [c, List.length_map, ha, hb, max_self]; omega

/-- Output is low h Boolean wires of the actual bitwise product, so the
manuscript's integer move/charge multiplication is valid with either sign. -/
def timesMod (h : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let q := times a b;
  (pad h q.1, q.2 + 2 * h + 1)

theorem timesMod_spec (h : ℕ) (a b : List Bool) (ha : a.length = h) (hb : b.length = h) :
    residue h (timesMod h a b).1 = residue h a * residue h b ∧
      (timesMod h a b).1.length = h ∧
        (timesMod h a b).2 ≤ h * (6 * (3 * h) + 1) + 2 * h + 1 :=
  by
  refine ⟨?_, (pad_spec ..).1, ?_⟩
  · change residue h (pad h _) = _; rw [residue_pad];
    simp [residue, (times_value_width a b).1]
  · have cost := times_gates a b; rw [ha, hb] at cost
    change (times a b).2 + 2 * h + 1 ≤ _
    have eq : h + 2 * h = 3 * h := by omega
    rw [eq] at cost; omega

/-- Fixed left shift, zero-input padded/truncated to the native group width. -/
def shiftMod (h j : ℕ) (a : List Bool) :=
  pad h (List.replicate j false ++ a)

theorem shiftMod_spec (h j : ℕ) (a : List Bool) :
    residue h (shiftMod h j a) = (2 : G h) ^ j * residue h a ∧ (shiftMod h j a).length = h :=
  by
  refine ⟨?_, (pad_spec ..).1⟩
  unfold shiftMod; rw [residue_pad]; simp [residue, value_append, zeroes]

end C200.Coding.InnerBits
