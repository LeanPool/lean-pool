/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RivalTableGates

/-! # Gate-costed lookups of the directed physical rival risk -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- One directed lookup on the complete native rival ROM, charging for the
actual cyclic subtraction and H-bit output; there is no unit-cost risk oracle. -/
def riskW {L : ℕ} (H : ℕ) (t : Fin (2 ^ L) → List Bool) (x y : G L) :=
  let d := minusMod L (inWord x) (inWord y)
  let q := wideROM L H t d.1
  (q.1, d.2 + q.2)

/-- Exact native unsigned representation of any modular difference. -/
theorem diffWordValue {L : ℕ} (x y : G L) :
    value (minusMod L (inWord x) (inWord y)).1 = (x - y).val :=
  by
  have s := minusMod_spec L (inWord x) (inWord y) (inWord_spec _).2 (inWord_spec _).2
  have f : value (minusMod L (inWord x) (inWord y)).1 < 2 ^ L :=
    (value_fits _).trans_eq (congrArg (fun j : ℕ => 2 ^ j) s.2.1)
  rw [(inWord_spec _).1, (inWord_spec _).1] at s
  have q := congrArg ZMod.val s.1
  simpa only [residue, ZMod.val_natCast_of_lt f] using q

theorem riskW_spec {L : ℕ} (H : ℕ) (t : Fin (2 ^ L) → List Bool)
    (width : ∀ i, (t i).length = H) (x y : G L) :
    (riskW H t x y).1 = t ⟨(x - y).val, (x - y).val_lt⟩ ∧
      (riskW H t x y).2 ≤ 9 * L + 1 + H * (4 * 2 ^ L) :=
  by
  have s := minusMod_spec L (inWord x) (inWord y) (inWord_spec _).2 (inWord_spec _).2
  have f : value (minusMod L (inWord x) (inWord y)).1 < 2 ^ L := by
    rw [diffWordValue]
    exact (x - y).val_lt
  have q := wideROM_spec L H t width (minusMod L (inWord x) (inWord y)).1 f
  exact ⟨q.1.trans (congrArg t (Fin.ext (diffWordValue x y))), Nat.add_le_add s.2.2 q.2⟩

/-- Sum a stored vector of previously metered bounded bit words; charge
each row once and include the Boolean accumulation. -/
def totalW (H n : ℕ) (f : Fin n → List Bool × ℕ) :=
  let rows := Vector.ofFn f
  sumIfW H n (fun i => rows[i].1) (fun i => (true, rows[i].2))

theorem totalW_spec (H n : ℕ) (pos : 0 < H) (f : Fin n → List Bool × ℕ)
    (width : ∀ i, (f i).1.length ≤ H) (B : ℕ) (price : ∀ i, (f i).2 ≤ B)
    (fit : (∑ i : Fin n, value (f i).1) < 2 ^ H) :
    value (totalW H n f).1 = (∑ i : Fin n, value (f i).1) ∧
      (totalW H n f).1.length = H ∧ (totalW H n f).2 ≤ n * (macPrice H + B) + 2 * H + 1 :=
  by
  simpa [totalW] using
    sumIfW_spec H n pos (fun i => (f i).1) (fun i => (true, (f i).2)) width B price
      (by simpa using fit)
end C200.Coding.InnerBits
