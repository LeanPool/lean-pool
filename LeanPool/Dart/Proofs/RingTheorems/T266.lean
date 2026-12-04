/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingTheorems.T76
public import LeanPool.Dart.Proofs.RingTheorems.T564

/-! # Database of Ring Theory logic entry 000266 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000266`: *"ring is Artinian on the left or right AND ring is commutative AND ring
is local AND ring is simple socle on the left or right `===>` ring is quasi-Frobenius."*

`PROP_000063` (Artinian) and `PROP_000098` (simple socle) both carry DART side code `4` ("on the
left or right"), formalized as `P63.left R ∨ P63.right R` and `P98.left R ∨ P98.right R`;
`PROP_000023` (local) and `PROP_000001` (commutative) carry side code `0` and are
`SymmetricRingProperty`s (`P23 R`, `P1 R`); the conclusion `PROP_000019` (quasi-Frobenius) is
also symmetric (`P19 R`).

**Commutativity collapses both disjunctions.** Once `P1 R` is in hand,
`RingProperty.left_iff_right_of_isMulCommutative` converts either disjunct of `P63.left R ∨
P63.right R` into *both* `P63.left R` and `P63.right R` (and likewise for `P98`), so the
two-sided hypotheses `T564` actually needs are available for free.

**The chain**, composing two already-formalized theorems:

1. `T564` (`LOG_000564`, over a two-sided Artinian local ring: simple socles on both sides `↔`
   Frobenius), used forwards with the (now two-sided) Artinian and simple-socle hypotheses plus
   locality, gives `P18 R`, i.e. `R` is Frobenius.
2. `T76` (`LOG_000076`, Frobenius `⟹` quasi-Frobenius — the first projection of DART's own
   definition of Frobenius) finishes. -/
@[dart_ring_theorem]
theorem T266 :
    (P63.left R ∨ P63.right R) ∧ P1 R ∧ P23 R ∧ (P98.left R ∨ P98.right R) → P19 R := by
  rintro ⟨hart, hcomm, hloc, hss⟩
  have hcommMul : IsMulCommutative R := hcomm
  have hartL : P63.left R :=
    hart.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr h
  have hartR : P63.right R := RingProperty.right_of_isMulCommutative hcommMul hartL
  have hssL : P98.left R :=
    hss.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr h
  have hssR : P98.right R := RingProperty.right_of_isMulCommutative hcommMul hssL
  have hfrob : P18 R := (T564 (R := R)).mp ⟨hloc, ⟨hartL, hartR⟩, hssL, hssR⟩ |>.2.2
  exact T76 hfrob

end DartLean
