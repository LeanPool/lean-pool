/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P83.Def

/-! # Database of Ring Theory logic entry 000237 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000237` (`variety = 1`, `app = "ring"`, `active = true`):
*"ring is division ring `<==>` ring is co-Hopfian on the right AND ring is domain"*.

`PROP_000083` ("co-Hopfian") carries side code `3` and is recorded `symmetric: false`, so it is a
plain `RingProperty`; per this repo's left-handed convention the hypothesis is spelled
`P83.left R` rather than flipping to `Rᵐᵒᵖ`.  `PROP_000002` and `PROP_000008` are symmetric.

Both directions are elementary:

* `IsDivisionRing.toDivisionRing` makes `R` a `DivisionRing`, so `IsDomain R` is an instance; and
  if `x` has zero left annihilator then `x ≠ 0` (otherwise `1 * 0 = 0` would force `1 = 0`),
  hence `x` is a unit.
* Conversely, in a domain every nonzero `x` has zero left annihilator, so co-Hopfian-ness makes
  every nonzero element a unit; nontriviality comes from `IsDomain`. -/
@[dart_ring_theorem]
theorem T237 : P2 R ↔ P83.left R ∧ P8 R := by
  dsimp [P2, P8, P83]
  constructor
  · intro h
    let _ := h.toDivisionRing
    refine ⟨fun x hx ↦ isUnit_iff_ne_zero.mpr ?_, inferInstance⟩
    rintro rfl
    exact one_ne_zero (hx 1 (by simp))
  · rintro ⟨hco, hdom⟩
    refine ⟨inferInstance, fun a ha ↦ hco a ?_⟩
    intro y hy
    rcases mul_eq_zero.mp hy with h | h
    · exact h
    · exact absurd h ha

end DartLean
