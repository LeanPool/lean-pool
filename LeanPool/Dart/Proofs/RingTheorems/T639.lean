/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P176.SemiNoetherian

/-! # `T639` — a semiprimitive ring is semi-Noetherian on both sides

**Citation** (DaRT `CITE_000744`): R. C. Shock, *Dual generalizations of the Artinian and
Noetherian conditions*, Pacific J. Math. 54 (1974), no. 2, 227–235, **Proposition 2.2**
((3) ⟹ (1)): a module whose transfinite ("radical of the radical") radical vanishes is a Max
module, i.e. every nonzero submodule has a maximal submodule.  For `M = R_R` the first radical is
already `rad R_R = J(R)`, so `J(R) = 0` makes `R_R` a Max module — DaRT's right semi-Noetherian
(Shock's "Max ring" is DaRT's `PROP_000176`, not DaRT's max ring `PROP_000148`).

The Lean proof is the one-step case of Shock's argument, already in the tree as
`P176_of_jacobson_eq_bot`: for `0 ≠ x ∈ N` pick a maximal left ideal `𝔪 ∌ x`; then `N ⊓ 𝔪` is
maximal in `N`.  The right-hand side follows because `J` is left–right symmetric (`P6` is a
`SymmetricRingProperty`).  Stated with the conclusion on both sides; no `Nontrivial` needed. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- DART `LOG_000639` (side codes `0 ⟹ 1`): *semiprimitive ⟹ semi-Noetherian (left and right)*. -/
@[dart_ring_theorem]
theorem T639 : P6 R → P176.left R ∧ P176.right R := fun h =>
  ⟨P176_of_jacobson_eq_bot h, P176_of_jacobson_eq_bot (P6.symmetric h)⟩

end DartLean
