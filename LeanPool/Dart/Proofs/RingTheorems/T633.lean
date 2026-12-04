/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100029

/-! # `T633` — semiprime ⟹ prime radical zero

DART `LOG_000633`: *"ring is semiprime ===> has prime radical $\{0\}$"* (no citation). This is one
direction of `T100029` (an `↔`, whose converse is not derivable from DaRT's base). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- DART `LOG_000633` (side codes `0 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T633 : P11 R → (primeRadical R : Set R) = {0} :=
  T100029.mpr

end DartLean
