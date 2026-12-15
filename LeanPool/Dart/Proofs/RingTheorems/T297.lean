/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.RingTheorems.T404
public import LeanPool.Dart.Proofs.RingTheorems.T405

/-! # Database of Ring Theory logic entry 000297 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000297`: *"ring is Dedekind domain `===>` ring is Prufer domain."*

Both `P111` ("Dedekind domain") and `P112` ("Prüfer domain") are `SymmetricRingProperty`s
carrying DART side code `0`, so no sidedness is involved.

**Chain.** `T405` (`LOG_000405`) gives `P111 R ↔ P64.right R ∧ P153 R`, i.e. a Dedekind
domain is in particular "almost Dedekind" (`P153`). `T404` (`LOG_000404`) then turns "almost
Dedekind" directly into `P112` (Prüfer domain). Composing the forward direction of `T405` with
`T404` proves the rule; the Noetherian half (`P64.right`) produced by `T405` is simply
discarded. -/
@[dart_ring_theorem]
theorem T297 : P111 R → P112 R := fun h => T404 (T405.mp h).2

end DartLean
