/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.FPFNonsingularQuotient
public import LeanPool.Dart.Proofs.RingProperties.P73.Def

/-! # Database of Ring Theory logic entry 000610 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000610`: *"ring is finitely pseudo-Frobenius on the right AND ring is nonsingular
on the right `===>` ring is nonsingular on the left."*

**Citation.** `CITE_000719` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Theorem 3.6
(due to S. Page).

**Proof** (left-handed core `FPFQ.isLeftNonsingular_op`, in
`DartLean/Slop/FPF/FPFNonsingularQuotient.lean`): with `Q` the maximal quotient ring (regular by
Johnson–Utumi), a nonzero `x` killing an essential one-sided ideal `H` gives an idempotent
`0 ≠ e ∈ Qx` with `eH = 0`; FPF yields `0 ≠ y ∈ B` with `y = e y` (a faithful module
`Be × B/K` argument replacing Page's trace-ideal step), and then `y r ∈ H` nonzero gives
`y r = e y r = 0`, a contradiction.

**Sides.** DaRT's literal side codes: hypotheses on side `3`, conclusion on side `2`; the mirror
is `T610_left`. -/
@[dart_ring_theorem]
theorem T610 : P79.{u}.right R ∧ P73.right R → P73.left R := fun ⟨h79, h73⟩ =>
  (RingProperty.left_iff_right_op R).2 (FPFQ.isLeftNonsingular_op (B := Rᵐᵒᵖ) h73 h79)

/-- The mirror of `T610`: left FPF ∧ left nonsingular ⟹ right nonsingular. -/
theorem T610_left : P79.{u}.left R ∧ P73.left R → P73.right R :=
  fun h => FPFQ.isLeftNonsingular_op h.2 h.1

end DartLean
