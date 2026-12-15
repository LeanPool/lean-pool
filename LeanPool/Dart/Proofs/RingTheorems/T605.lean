/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.FPFQuotientDenoms
public import LeanPool.Dart.Proofs.RingProperties.P14.Def

/-! # Database of Ring Theory logic entry 000605 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Left-handed core of `T605`: a regular left FPF ring is right FPF. -/
theorem P79_right_of_P14_of_P79_left (hreg : P14 R) (hfpf : P79.{u}.left R) :
    P79.{u}.right R :=
  (FPFQuot.P79_right_of_P14_of_P79_left' hreg hfpf).2

/-- DART `LOG_000605`: *"ring is von Neumann regular AND ring is finitely pseudo-Frobenius on
the right `<==>` ring is von Neumann regular AND ring is finitely pseudo-Frobenius on the left."*

**Citation.** `CITE_000714` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Corollary 3.14B
(via Theorem 3.14A, Page; and Y. Utumi, *On rings of which any one-sided quotient rings are
two-sided*, Proc. AMS 14 (1963), Theorem 1.4).

**Proof.** `FPFQuot.P79_right_of_P14_of_P79_left'`
    (`DartLean/Slop/FPF/FPFQuotientDenoms.lean`): `R` is
left self-injective (`T100219`); a full abelian corner of `R` is strongly regular and
self-injective on both sides (Utumi 1963, `P80_iff_of_P12` in
    `DartLean/Slop/FPF/StronglyRegularFPF.lean`)
and right FPF; both properties return to `R` by Morita invariance (`MP1_P79`, `MP1_P80`).

**Sides.** The rule is `symmetric: true` and the two sides are DaRT's literal `3` and `2`. -/
@[dart_ring_theorem]
theorem T605 : P14 R ∧ P79.{u}.right R ↔ P14 R ∧ P79.{u}.left R :=
  and_congr_right_iff.mpr fun hreg => ⟨fun h =>
    (RingProperty.left_iff_right_op R).2
      (P79_right_of_P14_of_P79_left (R := Rᵐᵒᵖ) (P14.symmetric hreg) h),
    P79_right_of_P14_of_P79_left hreg⟩

end DartLean
