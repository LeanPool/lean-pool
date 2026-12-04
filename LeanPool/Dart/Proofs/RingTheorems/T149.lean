/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def
public import LeanPool.Dart.RingProperties.P40.Def

/-! # Database of Ring Theory logic entry 000149 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000149`: a ring is *strongly connected* (`P37`: its only idempotents are `0` and
`1`) iff it is *abelian* (`P40`: every idempotent is central) and *directly irreducible*
(`P38`: its only central idempotents are `0` and `1`).

Both directions are immediate from the definitions: `0` and `1` are central, so `P37 → P40`,
and `P37 → P38` is a weakening; conversely `P40` upgrades an arbitrary idempotent to a central
one, which `P38` then pins to `0` or `1`. -/
@[dart_ring_theorem]
theorem T149 : P37 R ↔ P40 R ∧ P38 R := by
  dsimp [P37, P38, P40]
  refine ⟨fun h ↦ ⟨fun e he x ↦ ?_, fun e he _ ↦ h e he⟩, fun ⟨habel, hdi⟩ e he ↦ ?_⟩
  · rcases h e he with rfl | rfl <;> simp
  · exact hdi e he (habel e he)

end DartLean
