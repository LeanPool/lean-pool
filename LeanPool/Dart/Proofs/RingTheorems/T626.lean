/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100028

/-! # `T626` — not right Artinian ⟹ infinite right composition length

DART `LOG_000626`: *"ring is not Artinian on the right ===> has composition length $\infty$ on the
right"* (`CITE_000738`: F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed.,
GTM 13, Springer (1992), pp. 136–137). This is one direction of `T100028` (an `↔`, whose converse
is not derivable from DaRT's base). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- DART `LOG_000626` (side codes `¬3 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T626 : ¬ P63.right R → Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  T100028_op.mp

end DartLean
