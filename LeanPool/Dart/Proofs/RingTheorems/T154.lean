/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000154 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000154`: "ring is simple socle on the right ===> ring is nonzero socle on the right".

Both properties are stated for the *left* socle per this repo's convention (`P98` and `P100`
both refer to the shared `socle` from `DartLean/Slop/Socle/Socle.lean`).  A simple module is by
definition nontrivial, so a socle that is simple as a module is in particular nonzero: via
`isSimpleModule_iff_isAtom` the socle is an atom of the ideal lattice, and atoms are `≠ ⊥`. -/
@[dart_ring_theorem]
theorem T154 : P98.left R → P100.left R := by
  dsimp [P98, P100, Ring.socle]
  intro h
  exact (isSimpleModule_iff_isAtom.mp h).1

end DartLean
