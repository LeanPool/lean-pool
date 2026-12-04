/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.RingTheorems.T100113

/-! # Database of Ring Theory logic entry 000599 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000599`: *"ring is commutative AND ring is domain AND ring is finitely
pseudo-Frobenius on the right `===>` ring is Prüfer domain."*

**Citation.** `CITE_000702` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture
Note Series 88, Cambridge, 1984), location "p I.3".

It is the `⟹` half of **`T100113`**, stated with a one-sided FPF hypothesis and the
conclusion as the packaged `PROP_000112`.

**Sides.** `PROP_000079` carries side `3`, so the hypothesis is `P79.right`.  `R` is commutative,
so this is equivalent to `P79.left` (`RingProperty.left_iff_right_of_isMulCommutative`). -/
@[dart_ring_theorem]
theorem T599 : P1 R ∧ P8 R ∧ P79.right R → P112 R := by
  rintro ⟨hcomm, hdom, h79⟩
  have h79l := (RingProperty.left_iff_right_of_isMulCommutative (P := P79) hcomm).mpr h79
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsDomain R := hdom
  exact ⟨hcomm, hdom, P71_left_of_P79_left (R := R) h79l⟩

end DartLean
