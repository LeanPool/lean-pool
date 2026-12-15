/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100182
public import LeanPool.Dart.Proofs.RingTheorems.T100219
public import LeanPool.Dart.Proofs.RingTheorems.T37
public import LeanPool.Dart.Proofs.RingTheorems.T170

/-! # Database of Ring Theory logic entry 000607 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000607`: *"ring is strongly regular AND ring is finitely pseudo-Frobenius on the left
and right `<==>` ring is strongly regular AND ring is self-injective on the left and right."*

**Citation.** `CITE_000716` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Corollary 3.9B, p.
    3.13.

**Proof.** `⟹`: a strongly regular ring is von Neumann regular (`T37`), and a regular FPF ring
is self-injective on the same side (`T100219`).  `←`: a strongly regular ring is duo on both
sides (`T170`), and a self-injective duo ring is FPF on that side (`T100182`).

**Sides.** Every one-sided atom carries side `1`. -/
@[dart_ring_theorem]
theorem T607 : P12 R ∧ (P79.{u}.left R ∧ P79.{u}.right R) ↔
    P12 R ∧ (P80.left R ∧ P80.right R) := by
  refine and_congr_right_iff.mpr fun h12 => ?_
  have h12' : P12 Rᵐᵒᵖ := P12.symmetric h12
  constructor
  · rintro ⟨h79l, h79r⟩
    have h14 : P14 R := (T37.mp h12).2
    exact ⟨T100219 ⟨h14, h79l⟩, T100219 (R := Rᵐᵒᵖ) ⟨P14.symmetric h14, h79r⟩⟩
  · rintro ⟨h80l, h80r⟩
    have h84l : P84.left R := (RingProperty.left_iff_right_op R).2 (T170.mp h12').1
    exact ⟨T100182 ⟨h80l, h84l⟩, T100182 (R := Rᵐᵒᵖ) ⟨h80r, (T170.mp h12).1⟩⟩

end DartLean
