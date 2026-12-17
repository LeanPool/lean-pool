/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BitCompare

/-! # Invert the actual global register's binary charge without exhaustive search -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3

/-- Rolling adjacent manuscript weights; computing height d takes d signed
updates rather than two overlapping recursive evaluations at each height. -/
def adjacent : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 =>
    let s := adjacent n;
    (s.2, s.2 - 4 * s.1)

/-- The rolling calculation uses exactly the original signed recurrence. -/
theorem adjacent_eq (n : ℕ) : adjacent n = (F n, F (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [adjacent, ih]; rfl

/-- The terminal bit is determined by integer parity, regardless of sign. -/
def lastBit (y : ℤ) : Bool :=
  decide (y % 2 = 1)

/-- Decoding update for the remaining higher coordinates of a charge. -/
def peel (f y : ℤ) : ℤ :=
  (y - f * bit (lastBit y)) / 2

/-- With the original odd terminal weight, parity peeling is *exact* integer
division, not a rounded replacement for the manuscript charge. -/
theorem peel_exact (y : ℤ) (n : ℕ) :
    y = 2 * peel (F (n + 1)) y + F (n + 1) * bit (lastBit y) :=
  by
  have odd := F_odd n
  by_cases h : y % 2 = 1
  · simp [peel, lastBit, h, bit]; omega
  · simp [peel, lastBit, h, bit]; omega

/-- Recover an indexed binary word without invoking a noncomputable inverse
or performing any search over a global alphabet of size 2^d. -/
def unpack : (d : ℕ) → ℤ → Fin d → Bool
  | 0, _ => Fin.elim0
  | n + 1, y => Fin.snoc (unpack n (peel (adjacent n).2 y)) (lastBit y)

/-- The only discrepancy between the supplied integer and the recovered raw
word is a whole native period 2^d. -/
theorem unpack_remainder (d : ℕ) (y : ℤ) :
    ∃ q : ℤ, y = raw d (fun i => bit (unpack d y i)) + (2 : ℤ) ^ d * q := by
  induction d generalizing y with
  | zero => exact ⟨y, by simp [raw]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (peel (F (n + 1)) y)
    refine ⟨q, ?_⟩
    simp only [unpack, adjacent_eq, raw, Fin.snoc_castSucc, Fin.snoc_last, pow_succ]
    nlinarith only [peel_exact y n, hq]

/-- Pointwise equality with the original inverse, for every possible global
report, not merely generated words or a high-probability event. -/
theorem unpack_eq (d : ℕ) (g : G d) :
    unpack d (g.val : ℤ) = (C200.Entropy.Pulse.addressEquiv d).symm g :=
  by
  apply (addr_injective d)
  change ((raw d (fun i => bit (unpack d (g.val : ℤ) i)) : ℤ) : G d) = _
  rw [show addr ((C200.Entropy.Pulse.addressEquiv d).symm g) = g from
      (C200.Entropy.Pulse.addressEquiv d).apply_symm_apply g]
  obtain ⟨q, hq⟩ := unpack_remainder d (g.val : ℤ)
  calc
    _ = ((g.val : ℤ) : G d) :=
      by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      refine ⟨q, ?_⟩; push_cast; linarith
    _ = g := by simp

end C200.Coding.InnerBits
