/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingTheorems.T50
public import LeanPool.Dart.RingTheorems.T52
public import LeanPool.Dart.Proofs.RingTheorems.T221

/-! # Database of Ring Theory logic entry 000600 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000600`: *"ring is principal ideal domain on the right `<==>` ring is Bezout domain
on the right AND ring is ACC principal on the right."*

**Citation.** `CITE_000411` = `PUB_000011` (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, Cambridge, 2006), Proposition 2.2.2, p. 111.

The rule is a consequence of DaRT's existing rules: a right PID is a domain that is a right PIR
(`T50`), a right PIR is exactly a right Bezout ring with ACC on principal right ideals (`T221`),
and a right Bezout domain is a right Bezout ring that is a domain (`T52`).

**Sides.** Every chiral atom carries side `3`, so all three are `.right`. -/
@[dart_ring_theorem]
theorem T600 : P65.right R ↔ P68.right R ∧ P88.right R := by
  have h8 : P8 Rᵐᵒᵖ ↔ P8 R := (SymmetricRingProperty.symmetric_iff' R P8).symm
  have h50 := T50 (R := Rᵐᵒᵖ)
  have h221 := T221 (R := Rᵐᵒᵖ)
  have h52 := T52 (R := R)
  simp only [RingProperty.right_iff_left_op] at h52 ⊢
  rw [h50, h221, h52, h8]
  tauto

end DartLean
