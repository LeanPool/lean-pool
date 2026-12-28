/-
Copyright (c) 2026 Multipass AI, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Nelson
-/

module

/-!
# Shared definitions for `Gdd28`

These are the mathematical definitions in the upstream Palomar statement.
-/

@[expose] public section

namespace Gdd28

/-- `Is4GDD t s group blocks` asserts that `(group, blocks)` is an index-one
    group divisible design with block size `4` and group type `2^t 8^s` on
    `Fin (2 * t + 8 * s)`. -/
def Is4GDD (t s : Nat)
    (group : Fin (2 * t + 8 * s) → Fin (t + s))
    (blocks : List (List (Fin (2 * t + 8 * s)))) : Prop :=
  (∀ g : Fin (t + s),
    ((List.finRange (2 * t + 8 * s)).filter (fun x => group x == g)).length =
      if g.val < t then 2 else 8) ∧
  blocks.Nodup ∧
  (∀ b ∈ blocks, b.length = 4 ∧ b.Nodup) ∧
  (∀ x y : Fin (2 * t + 8 * s), x ≠ y →
    (blocks.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if group x = group y then 0 else 1)

/-- Existence of an index-one `4-GDD` of type `2^t 8^s`. -/
def Exists4GDD (t s : Nat) : Prop :=
  ∃ (group : Fin (2 * t + 8 * s) → Fin (t + s))
    (blocks : List (List (Fin (2 * t + 8 * s)))),
    Is4GDD t s group blocks

end Gdd28
