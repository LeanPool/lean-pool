/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.RingProperties.P105.Def

/-! # Database of Ring Theory logic entry 000072 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000072`: "ring is uniserial ring on the right ===> ring is uniform on the right".

Both `PROP_000076` (uniserial) and `PROP_000105` (uniform) are recorded by DART with
`symmetric = false` and both occurrences in this rule are on the *same* side ("on the right"),
so per this repo's left-handed convention the rule is formalized as
`P76.left R → P105.left R`. The right-handed reading DART literally states is the
instantiation of this theorem at `R := Rᵐᵒᵖ` (`.right S` is by definition `.left Sᵐᵒᵖ`).

Mathematically the implication is immediate: if the (left) ideals of `R` are linearly ordered
and `I`, `J` are nonzero, then `I ⊓ J` is whichever of `I`, `J` is smaller, hence nonzero.
So every nonzero ideal is essential, i.e. `R` is uniform over itself.

**Extra hypothesis: `[Nontrivial R]`.** DART's rule as stated needs it and doesn't mention it.
`P76` (the ideals are linearly ordered) is satisfied *vacuously* by the zero ring — its ideal
lattice is a singleton — whereas `P105` bundles `Nontrivial R`, because a uniform module is by
definition nonzero (the zero module satisfies the pairwise-intersection condition vacuously but
is not uniform). So the zero ring is a genuine counterexample to the unrestricted implication
under these two formalizations. DART carries no zero-ring example, so this is a boundary case
its data never exercises rather than a substantive error; still, the implication is only true
for nonzero rings. -/
@[dart_ring_theorem]
theorem T72 [Nontrivial R] : P76.left R → P105.left R := by
  dsimp [P76, P105]
  intro hchain
  refine ⟨inferInstance, fun I J hI hJ hIJ => ?_⟩
  rcases hchain I J with hle | hle
  · exact hI (le_bot_iff.mp (hIJ ▸ le_inf le_rfl hle))
  · exact hJ (le_bot_iff.mp (hIJ ▸ le_inf hle le_rfl))

end DartLean
