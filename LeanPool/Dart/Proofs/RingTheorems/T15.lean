/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Proofs.RingProperties.P12.Def

/-! # Database of Ring Theory logic entry 000015 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000015`: a division ring is strongly regular (von Neumann regular and reduced).

`IsDivisionRing.toDivisionRing` upgrades the hypothesis to a genuine `DivisionRing R` whose
multiplication is the ambient one, after which `a = a * a⁻¹ * a` is `mul_inv_cancel₀` and
`IsReduced R` is inferred (via `DivisionRing.isDomain`). -/
@[dart_ring_theorem]
theorem T15 : P2 R → P12 R := by
  dsimp [P2, P12]
  intro h
  let _ := h.toDivisionRing
  refine ⟨fun a ↦ ⟨a⁻¹, ?_⟩, inferInstance⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [mul_inv_cancel₀ ha, one_mul]

end DartLean
