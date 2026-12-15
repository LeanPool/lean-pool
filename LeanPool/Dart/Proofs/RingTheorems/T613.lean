/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100312
public import LeanPool.Dart.Proofs.RingTheorems.T74

/-! # Database of Ring Theory logic entry 000613 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000613`: *"ring is Noetherian on the right AND ring is uniserial ring on the right
`===>` ring is duo on the right."*

**Citation.** `CITE_000722` = `PUB_000396` (H. H. Brungs, *Generalized discrete valuation
rings*, Canad. J. Math. 21 (1969)), Lemma 1, p. 1404.

**Proof.** A right uniserial ring is a right chain ring (`T74`), and a right Noetherian right
chain ring is right duo (`T100312`).

**Sides.** Every one-sided atom carries side `3`. -/
@[dart_ring_theorem]
theorem T613 : P64.right R ∧ P76.right R → P84.right R := fun ⟨h64, h76⟩ =>
  T100312 ⟨h64, T74 (R := Rᵐᵒᵖ) h76⟩

end DartLean
