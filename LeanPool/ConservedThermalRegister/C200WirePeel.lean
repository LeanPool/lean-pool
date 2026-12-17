/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireWeights

/-! # Division-free inversion of the actual whole-specimen observed charge -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3

/-- Inspect the low wire; falls back to zero for the empty input. -/
def lowBit (b : List Bool) :=
  b.headD false

private theorem parity_eq (b : List Bool) : value b % 2 = (lowBit b).toNat := by
  cases b with
  | nil => rfl
  | cons x xs => cases x <;> simp [value, lowBit]

/-- Exact quotient/remainder split at the copied low wire. -/
theorem tail_id (b : List Bool) : value b = (lowBit b).toNat + 2 * value b.tail := by
  cases b <;> rfl

/-- Agreement in the (n+1)-bit register also decides the parity of the
possibly negative *integer* charge in the previous source-level implementation. -/
theorem lowBit_eq {n : ℕ} {b : List Bool} {y : ℤ} (ok : residue (n + 1) b = (y : G (n + 1))) :
    lowBit b = lastBit y :=
  by
  have e : ((value b : ℤ) : G (n + 1)) = (y : G (n + 1)) := by simpa [residue] using ok
  obtain ⟨t, eq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e
  push_cast at eq
  have tw : (2 : ℤ) ∣ y - (value b : ℤ) := ⟨(2 : ℤ) ^ n * t, by rw [eq, pow_succ]; ring⟩
  have par := parity_eq b
  rcases tw with ⟨v, hv⟩
  cases bb : lowBit b <;> simp [bb] at par <;> simp [lastBit] <;> omega

/-- A right shift of an already even residual gives the correct smaller
cyclic charge, without signed unbounded integer division. -/
theorem tail_even {n : ℕ} {b : List Bool} {z : ℤ}
    (even : residue (n + 1) b = ((2 * z : ℤ) : G (n + 1))) : residue n b.tail = (z : G n) :=
  by
  have e : ((value b : ℤ) : G (n + 1)) = ((2 * z : ℤ) : G (n + 1)) := by
    simpa [residue] using even
  obtain ⟨t, eq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e
  push_cast at eq
  have eq' : 2 * z - (value b : ℤ) = 2 * ((2 : ℤ) ^ n * t) := by rw [eq, pow_succ]; ring
  have hpar := parity_eq b
  have hid := tail_id b
  have d : ((value b : ℤ)) = 2 * (value b.tail : ℤ) := by
    cases bb : lowBit b <;> simp [bb] at hpar hid <;> omega
  have ex : ((2 : ℕ) ^ n : ℤ) ∣ z - (value b.tail : ℤ) := ⟨t, by push_cast; omega⟩
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr ex

/-- Actual bit-only inverse. It extracts the low observed bit, subtracts
the printed odd weight only for a set bit, drops the now-zero low limb, and
recurses. Output is stored in original (rather than peeled) order. -/
def inverseWires : (d : ℕ) → List Bool → Vector Bool d × ℕ
  | 0, _ => (#v[], 0)
  | n + 1, b =>
    let y := pad (n + 1) b
    let bit0 := lowBit y
    let w := weightWires (n + 1) n
    let v := if bit0 then minusMod (n + 1) y w.1.2 else (y, 0)
    let tail := inverseWires n v.1.tail
    (tail.1.push bit0, tail.2 + w.2 + v.2 + 3 * (n + 1) + 3)

/-- Exact original raw bit string on every possible input, not just clean
or on-manifold observations. Cubic budget covers regenerating each coefficient. -/
theorem inverseWires_spec (d : ℕ) (b : List Bool) (z : ℤ) (ok : residue d b = (z : G d)) :
    (∀ j : Fin d, (inverseWires d b).1[j] = unpack d z j) ∧
      (inverseWires d b).2 ≤ 40 * (d + 1) ^ 3 :=
  by
  induction d generalizing b z with
  | zero => exact ⟨fun i => Fin.elim0 i, by simp [inverseWires]⟩
  | succ n ih =>
    let y := pad (n + 1) b
    let w := weightWires (n + 1) n
    let v := if lowBit y then minusMod (n + 1) y w.1.2 else (y, 0)
    have ys : residue (n + 1) y = (z : G (n + 1)) := ((residue_pad ..).trans ok)
    have bit_eq := lowBit_eq ys
    obtain ⟨_, wf, _, wl, wc⟩ := weightWires_spec (n + 1) n
    change residue (n + 1) w.1.2 = _ at wf
    have ms := minusMod_spec (n + 1) y w.1.2 (pad_spec ..).1 wl
    have vres : residue (n + 1) v.1 = ((2 * peel (F (n + 1)) z : ℤ) : G (n + 1)) :=
      by
      have e := peel_exact z n
      have el : 2 * peel (F (n + 1)) z = z - F (n + 1) * bit (lastBit z) := by linarith
      rw [el]
      cases t : lowBit y <;> simp [v, t, ← bit_eq, bit, ys, ms.1, wf]
    have vg : v.2 ≤ 9 * (n + 1) + 1 := by cases t : lowBit y <;> simp [v, t, ms.2.2]
    obtain ⟨step, time⟩ := ih v.1.tail (peel (F (n + 1)) z) (tail_even vres)
    constructor
    · intro j; refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [inverseWires, y, unpack] using bit_eq
      · simpa [inverseWires, unpack, y, w, v, adjacent_eq] using step i
    · change (inverseWires n v.1.tail).2 + w.2 + v.2 + 3 * (n + 1) + 3 ≤ _
      change w.2 ≤ _ at wc
      nlinarith only [time, wc, vg, sq_nonneg (n : ℤ)]

end C200.Coding.InnerBits
