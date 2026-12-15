/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100375
public import LeanPool.Dart.Proofs.RingTheorems.T29
public import LeanPool.Dart.Proofs.RingTheorems.T30

/-! # Database of Ring Theory logic entry 000606 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000606`: *"ring is prime AND ring is finitely pseudo-Frobenius on the right `===>`
ring is Goldie on the left and right."*

**Citation.** `CITE_000715` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Corollary 3.16B,
    pp. 3.20–3.21.

**Proof.** A prime ring is semiprime (`T29`) and directly irreducible (`T30`), so `T100375`
(right FPF ∧ semiprime ∧ directly irreducible ⟹ prime and Goldie on both sides) applies.

**Sides.** DaRT's literal codes: hypothesis on side `3`, conclusion on side `1`. -/
@[dart_ring_theorem]
theorem T606 : P9 R ∧ P79.{u}.right R → P86.left R ∧ P86.right R := fun ⟨h9, h79⟩ =>
  (T100375 ⟨h79, T29 h9, T30 h9⟩).2

end DartLean
