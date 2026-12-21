/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PhysicalPost

/-! # Uniform native shift synthesis for physical DP address generation -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Resource InnerScan Finset

/-- Actual W_L(i) register, using the printed F recurrence and a bounded
left shift; no use of a large integral coefficient as an input oracle. -/
def shiftWeight (L i : ℕ) :=
  let f := weightWires L i
  (shiftMod L (L - (i + 1)) f.1.2, f.2 + (L - (i + 1)) + 2 * L + 1)

theorem shiftWeight_spec (L i : ℕ) :
    residue L (shiftWeight L i).1 = (U3.W L i : G L) ∧
      (shiftWeight L i).1.length = L ∧ (shiftWeight L i).2 ≤ 7 * L + 3 + i * (11 * L + 5) :=
  by
  obtain ⟨_, v, _, _, c⟩ := weightWires_spec L i
  have s := shiftMod_spec L (L - (i + 1)) (weightWires L i).1.2
  refine ⟨by simp [shiftWeight, s.1, v, U3.W], s.2, ?_⟩
  unfold shiftWeight; dsimp only; omega

/-- Recode a signed native site digit (zero, ±1, …, ±p) into a fixed L-bit
cyclic word. Only low bits and a two's-complement sign operation are used. -/
def siteWire {p : ℕ} (L : ℕ) : Sites p → List Bool × ℕ
  | none => (pad L [], 2 * L + 1)
  | some (i, true) => (lowCounter L (i.val + 1), 2 * L + 1)
  | some (i, false) =>
    let y := minusMod L (pad L []) (lowCounter L (i.val + 1));
    (y.1, y.2 + 4 * L + 2)

theorem siteWire_spec {p : ℕ} (L : ℕ) (x : Sites p) :
    residue L (siteWire L x).1 = (site x : G L) ∧
      (siteWire L x).1.length = L ∧ (siteWire L x).2 ≤ 13 * L + 3 :=
  by
  have zero : residue L (pad L []) = 0 := by rw [residue_pad]; simp [residue, value]
  cases x with
  | none =>
    refine ⟨by
    simpa only [siteWire, site, Int.cast_zero] using zero, (pad_spec ..).1, ?_⟩
    change 2 * L + 1 ≤ _; omega
  | some x =>
    obtain ⟨i, s⟩ := x; cases s
    · have z :=
        minusMod_spec L (pad L []) (lowCounter L (i.val + 1)) (pad_spec ..).1
          (lowCounter_spec ..).2
      refine
        ⟨by
          change residue L (minusMod L _ _).1 = _; rw [z.1, zero, (lowCounter_spec ..).1]
          simp [site], z.2.1, ?_⟩
      have c := z.2.2; unfold siteWire; dsimp only; omega
    · simp [siteWire, site, (lowCounter_spec ..).1, (lowCounter_spec ..).2]; omega

/-- Original multireport offset from a single digit, including the common
blank and cancellation at a coincident read coordinate. Equality of fixed
field labels is known at wiring time; the coefficient itself is calculated. -/
def offsetWire {R k p : ℕ} (L i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R) (j : Fin R)
    (x : Sites p) : Bundle L k × ℕ :=
  let a := shiftWeight L i;
  let b := siteWire L x
  let m := timesMod L a.1 b.1
  let yes := m.1;
  let no := pad L []
  let v :=
    Vector.ofFn fun r : Fin (k + 1) =>
      minusMod L (if j = blank then yes else no) (if j = read r then yes else no)
  (fun r => residue L v[r].1, a.2 + b.2 + m.2 + 2 * L + 1 + ∑ r : Fin (k + 1), v[r].2)

/-- One conservative fee independent of the digit's sign or of the physical
rotor locations, provided the recurrence index i≤L. -/
def offsetFee (L k : ℕ) :=
  (7 * L + 3 + L * (11 * L + 5)) + (13 * L + 3) + (L * (6 * (3 * L) + 1) + 2 * L + 1) +
        2 * L +
      1 +
    (k + 1) * (9 * L + 1)

theorem offsetWire_spec {R k p : ℕ} (L i : ℕ) (il : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (x : Sites p) :
    (offsetWire L i blank read j x).1 = scalarShift blank read site i j x ∧
      (offsetWire L i blank read j x).2 ≤ offsetFee L k :=
  by
  let a := shiftWeight L i; let b := siteWire L x; let m := timesMod L a.1 b.1
  have aw := shiftWeight_spec L i; have bw := siteWire_spec L x
  have mt := timesMod_spec L a.1 b.1 aw.2.1 bw.2.1
  have ml : residue L m.1 = (U3.W L i * site x : ℤ) := by
    rw [show residue L m.1 = residue L a.1 * residue L b.1 from mt.1, aw.1, bw.1]; simp
  let y := m.1; let n := pad L []
  have z : residue L n = 0 := by dsimp only [n]; rw [residue_pad]; simp [residue, value]
  have one (r : Fin (k + 1)) :=
    minusMod_spec L (if j = blank then y else n) (if j = read r then y else n)
      (by
        split <;>
          first
          | exact mt.2.1
          | exact (pad_spec ..).1)
      (by
        split <;>
          first
          | exact mt.2.1
          | exact (pad_spec ..).1)
  constructor
  · funext r
    simp only [offsetWire, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    change
      residue L (minusMod L (if j = blank then y else n) (if j = read r then y else n)).1 = _
    rw [(one r).1]; unfold scalarShift
    split_ifs <;> simp only [y, ml, z, Int.cast_zero]
  · have s := sum_le_sum (s := univ) (fun (r : Fin (k + 1)) _ => (one r).2.2)
    have a' : a.2 ≤ 7 * L + 3 + L * (11 * L + 5) :=
      aw.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ il) _)
    unfold offsetWire offsetFee; dsimp only
    simpa [a, b, m, y, n] using
      Nat.add_le_add
        (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a' bw.2.2) mt.2.2) _) _)
        s
end C200.Coding.InnerBits
