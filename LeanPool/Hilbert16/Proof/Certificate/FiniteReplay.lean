/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Data.Fin.Tuple.Basic

/-! # Assembly of bounded blocks of finite certificates -/

@[expose] public section

namespace Hilbert16.Certificate

/-- Certified entries of a consecutive span, indexed locally from zero. -/
def CheckedSpan {N : ℕ} [NeZero N] (property : Fin N → Prop) (start count : ℕ) : Prop :=
  ∀ k : Fin count, property (Fin.ofNat N (start + k.val))

/-- Concatenation of checked spans with adjacent endpoints. -/
theorem CheckedSpan.append {N start first second : ℕ} [NeZero N] {property : Fin N → Prop}
    (left : CheckedSpan property start first)
    (right : CheckedSpan property (start + first) second) :
    CheckedSpan property start (first + second) := by
  intro k
  refine Fin.addCases (fun i ↦ left i) (fun j ↦ ?_) k
  simpa only [Fin.val_natAdd, Nat.add_assoc] using right j

/-- A span starting at zero and covering all entries certifies every index. -/
theorem CheckedSpan.complete {N : ℕ} [NeZero N] {property : Fin N → Prop}
    (full : CheckedSpan property 0 N) (index : Fin N) : property index := by
  simpa only [Nat.zero_add, Fin.ofNat_val_eq_self] using full index

end Hilbert16.Certificate
