/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100032

/-! # `T630` — right uniform ⟹ right uniform dimension 1

DART `LOG_000630`: *"ring is uniform on the right ===> has uniform dimension 1 on the right"*
(`CITE_000739`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer (1999), Definition
(6.2) and the remark following it, p. 209). This is one direction of `T100032` (an `↔`, whose
converse is not derivable from DaRT's base). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- DART `LOG_000630` (side codes `3 ⟹ 3`): `T100032` for `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T630 : P105.right R → udim Rᵐᵒᵖ Rᵐᵒᵖ = 1 :=
  (T100032 (R := Rᵐᵒᵖ)).mp

end DartLean
