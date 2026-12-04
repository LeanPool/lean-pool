/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P52.Def
public import LeanPool.Dart.Proofs.RingProperties.P53.Def

/-! # Database of Ring Theory logic entry 000133 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000133`: "ring is clean ===> ring is weakly clean".

`P52` (clean) says every `a` is `e + u` with `e` idempotent and `u` a unit; `P53`
(weakly clean) only asks for `a - e - u ∈ (1 - e) * R * a`. A clean decomposition
makes `a - e - u = 0`, so the witness `r = 0` works and the containment is trivial. -/
@[dart_ring_theorem]
theorem T133 : P52 R → P53 R := by
  dsimp [P52, P53]
  intro h a
  obtain ⟨e, u, he, hu, ha⟩ := h a
  exact ⟨e, u, 0, he, hu, by rw [ha]; simp⟩

end DartLean
