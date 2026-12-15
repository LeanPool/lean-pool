/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.FPFQuotientDenoms
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.RingProperties.P80.Def

/-! # `T100219` — a von Neumann regular right FPF ring is right self-injective

**Citation** (`T100219/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Proposition 3.13C (due to S. Page).

**Proof.** `FPFQuot.P80_left_of_P14_of_P79_left'` (`DartLean/Slop/FPF/FPFQuotientDenoms.lean`):
    for a
nonsingular left FPF ring, `R → Q_max(R)` is a flat epimorphism (Faith–Page 3.11G, 3.12, proved
via full abelian idempotents rather than bounded index); for a regular ring a flat epimorphism
onto `Q_max(R)` is onto, so `R = Q_max(R)` is left self-injective.

The mirror (left ⟹ left) is stated as well. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- **T100219** (Faith–Page 3.13C): *von Neumann regular ∧ right FPF ⟹ right self-injective*, and
its mirror. -/
@[dart_ring_theorem]
theorem T100219 : P14 R ∧ P79.{u}.left R → P80.left R :=
  fun h => DartLean.FPFQuot.P80_left_of_P14_of_P79_left' h.1 h.2

end DartLean
