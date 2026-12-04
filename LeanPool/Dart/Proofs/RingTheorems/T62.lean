/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P7.Def
public import LeanPool.Dart.Proofs.RingProperties.P72.Def

/-! # Database of Ring Theory logic entry 000062 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000062`: "ring is Baer ===> ring is Rickart on the left and right".

`P7` (Baer) is a `SymmetricRingProperty`, so it is applied directly; `P72` (Rickart) is a plain
`RingProperty` and is read on the left. The proof is the trivial specialization of the Baer
condition from an arbitrary subset `X ⊆ R` to a singleton `{x}`: the left annihilator
`leftAnnihilator {x}` is definitionally the kernel of `r ↦ r * x`. Because the statement is
    generic in
`R`, the right-handed conclusion for a concrete ring follows by instantiating at `Rᵐᵒᵖ` (and `P7`
is symmetric, so the hypothesis transports). -/
@[dart_ring_theorem]
theorem T62 : P7 R → P72.left R ∧ P72.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P7, P72, RingProperty.left]
  intro h x
  obtain ⟨N, hN⟩ := h {x}
  refine ⟨N, ?_⟩
  have hker : leftAnnihilator ({x} : Set R) = LinearMap.ker (LinearMap.mulRight R x) := by
    ext y
    simp [mem_leftAnnihilator]
  rwa [hker] at hN

end DartLean
