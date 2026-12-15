/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100105
public import LeanPool.Dart.RingTheorems.T161

/-! # Database of Ring Theory logic entry 000608 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000608`: *"ring is primitive on the right AND ring is finitely pseudo-Frobenius on
the right `===>` ring is semisimple."*

**Citation.** `CITE_000717` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Proposition 2.8,
    p. 2.9.

**Proof.** `T100105` gives simple Artinian, which is semisimple (`T161`).

**Sides.** Both hypotheses carry side `3`. -/
@[dart_ring_theorem]
theorem T608 : P74.right R ∧ P79.{u}.right R → P5 R := fun ⟨h74, h79⟩ =>
  T161 (T100105 ⟨h79, h74⟩)

end DartLean
