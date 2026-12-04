/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingTheorems.T95
public import LeanPool.Dart.Proofs.RingTheorems.T175
public import LeanPool.Dart.Proofs.RingTheorems.T205
public import LeanPool.Dart.Proofs.RingTheorems.T255

/-! # Database of Ring Theory logic entry 000251 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000251`: "ring is local AND ring is semiprimary ===> ring is Kasch on the left and
right".

`P23` (local) and `P20` (semiprimary) are `SymmetricRingProperty`s (DART side code `0`); `P81`
(Kasch) is a plain `RingProperty` and the conclusion carries DART side code `1` ("on the left and
right"), which this repo spells `P81.left R ∧ P81.right R`.

**Chain.** `T95` turns a local ring into a "top simple Artinian" ring (`R ⧸ J(R)` is simple
Artinian, `P30`); `T205` drops the Artinian conjunct to get "top simple" (`P29`); `T175`
repackages `P20 R ∧ P29 R` (semiprimary + top simple) as `P28 R` ("primary", Lam's definition);
and `T255` (a primary ring is Kasch on both sides) finishes.
-/
@[dart_ring_theorem]
theorem T251 : P23 R ∧ P20 R → P81.left R ∧ P81.right R := fun ⟨h23, h20⟩ =>
  T255 (T175.mpr ⟨h20, T205 (T95 h23)⟩)

end DartLean
