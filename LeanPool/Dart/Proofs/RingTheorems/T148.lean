/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def

/-! # Database of Ring Theory logic entry 000148 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000148`: "ring is strongly connected ===> ring is orthogonally finite".

If the only idempotents of `R` are `0` and `1` (`P37`), then any family of *nonzero* orthogonal
idempotents is constantly `1`; but distinct members must multiply to `0`, forcing `1 = 0` and
hence contradicting nonzero-ness. So `R` admits no infinite orthogonal family of nonzero
idempotents (`P39`). -/
@[dart_ring_theorem]
theorem T148 : P37 R → P39 R := by
  dsimp [P37, P39]
  rintro h ⟨e, he, hne⟩
  have h0 : e 0 = 1 := (h _ (he.idem 0)).resolve_left (hne 0)
  have h1 : e 1 = 1 := (h _ (he.idem 1)).resolve_left (hne 1)
  have hz : e 0 * e 1 = 0 := he.ortho (by decide)
  rw [h0, h1, one_mul] at hz
  exact hne 0 (h0.trans hz)

end DartLean
