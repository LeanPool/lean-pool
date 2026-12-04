/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T622

/-! # `T623` — an orthogonally finite Baer ring has DCC on annihilators

DART `LOG_000623`: *"ring is orthogonally finite AND ring is Baer ===> ring is DCC annihilator on
the left and right"* (`CITE_000732`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189,
Springer (1999), Theorem (7.55), last sentence, p. 264).  The ACC half is `LOG_000622`
(`T622`); the left-handed proof `T622Aux.P90_left` is there.  The right side is the left side
for `Rᵐᵒᵖ`, as `P39` and `P7` are symmetric. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

open T622Aux in
/-- DART `LOG_000623`: *orthogonally finite ∧ Baer ⟹ DCC on left and right annihilators*. -/
@[dart_ring_theorem]
theorem T623 : P39 R ∧ P7 R → P90.left R ∧ P90.right R := fun ⟨horth, h7⟩ =>
  ⟨P90_left horth h7, P90_left ((P39.symmetric_iff R).mp horth) ((P7.symmetric_iff R).mp h7)⟩

end DartLean
