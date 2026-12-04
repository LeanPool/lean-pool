/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P126.Def

/-! # Database of Ring Theory logic entry 000319 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000319`: "ring is Schreier domain ===> ring is normal domain".

**Definitional, not mathematical, under our encoding.** `P126` (Schreier domain) is formalized
as `P127 R ∧ (every element is primal)` — i.e. Cohn's definition in the form "integrally
closed domain + pre-Schreier" — so the proof is the projection onto the first conjunct.

The substantive theorem in this area is Cohn's result that a *pre-Schreier*
domain (only the primality/Riesz-interpolation condition) is already integrally closed, which would
make integral closedness redundant in the definition of `P126`. That theorem is *not* what this
file proves; `P126` spells the primality condition out by hand. -/
@[dart_ring_theorem]
theorem T319 : P126 R → P127 R := by
  dsimp [P126, P127]
  rintro ⟨_, ⟨hcomm, hdom, hic⟩, -⟩
  exact ⟨hcomm, hdom, hic⟩

end DartLean
