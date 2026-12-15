/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000156 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000156`: "ring is essential socle on the right ===> ring is nonzero socle on the
right". Both properties are stated for the *left* socle per this repo's convention.

**DaRT's nontriviality convention.** If the implication is extended to all Lean rings,
the zero ring is a counterexample:

* The essential-socle predicate `P101.left` holds because there is no nonzero left ideal.
* The nonzero-socle predicate `P100.left` fails because there is no simple left ideal.

`P101.left 0` is true and `P100.left 0` is false. The explicit `[Nontrivial R]` premise
captures the DaRT scope in Lean.

Under `[Nontrivial R]` the rule is true and the proof is immediate: `⊤ = R` is a nonzero left
ideal, so essentiality of the socle gives `socle R ⊓ ⊤ = socle R ≠ ⊥`. -/
@[dart_ring_theorem]
theorem T156 [Nontrivial R] : P101.left R → P100.left R := by
  dsimp [P101, P100, IsEssential, Ring.socle]
  intro h hbot
  exact h ⊤ (by simp) (by rw [inf_top_eq, hbot])

end DartLean
