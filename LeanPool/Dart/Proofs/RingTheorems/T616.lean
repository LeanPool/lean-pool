/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Distributive.Arithmetical
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.RingProperties.P23.Def

/-! # `T616` — a local right distributive ring is right uniserial

DART `LOG_000616`: *"ring is local AND ring is distributive on the right ===> ring is uniserial
ring on the right"* (`CITE_000727`, `CITE_000728`: A. A. Tuganbaev, *Distributive Modules and
Related Topics*).  Side codes `3` are transcribed literally as `.right`.

Proof (left-handed, `P76_left_of_P23_of_P104_left`): the local half of Jensen's theorem,
`Arithmetical.total_of_isLocalRing`, which holds for left ideals of a noncommutative
local ring.  For `a, b`, distributivity splits `a ∈ Ra ⊓ (R(a+b) ⊔ Rb)` as `pa + ra` with
`pa ∈ R(a+b)`, `ra ∈ Rb`; one of `p`, `r`, `1 - p - r` is a unit, so `a ∈ Rb` or `a ∈ R(a+b)`.
Applying this twice shows `Ra`, `Rb` comparable, hence all left ideals are. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- Local ∧ left distributive ⟹ left uniserial. -/
theorem P76_left_of_P23_of_P104_left (h23 : P23 R) (h : P104.left R) : P76.left R := by
  have : IsLocalRing R := h23
  exact Arithmetical.total_of_isLocalRing h

/-- DART `LOG_000616`: *local ∧ right distributive ⟹ right uniserial*. -/
@[dart_ring_theorem]
theorem T616 : P23 R ∧ P104.right R → P76.right R := fun ⟨h23, h⟩ =>
  P76_left_of_P23_of_P104_left (R := Rᵐᵒᵖ) (P23.symmetric h23) h

end DartLean
