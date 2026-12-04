/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def

/-! # Database of Ring Theory logic entry 000074 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000074`: "ring is uniserial ring on the right ⟹ ring is distributive on the
right".

Both `PROP_000076` (uniserial / chain ring: the one-sided ideals are linearly ordered) and
`PROP_000104` (the one-sided ideal lattice is distributive) are recorded by DART with
`symmetric = false` and are stated here on the *same* side, so this repo's left-handed
convention applies uniformly: the rule is formalized as `P76.left R → P104.left R`, over
Mathlib's `Ideal R` (the left-ideal lattice). The right-handed reading DART literally states is
this statement instantiated at `R := Rᵐᵒᵖ`, since `P.right S` is by definition `P.left Sᵐᵒᵖ`.

The proof is pure lattice theory: if the ideals form a
chain then for any `J, K` one of `J ≤ K`, `K ≤ J` holds; in the first case `J ⊔ K = K` and
`I ⊓ J ≤ I ⊓ K` so `(I ⊓ J) ⊔ (I ⊓ K) = I ⊓ K`, and symmetrically in the second. (Indeed every
totally ordered lattice is distributive.) -/
@[dart_ring_theorem]
theorem T74 : P76.left R → P104.left R := by
  dsimp [P76, P104]
  intro h I J K
  rcases h J K with hle | hle
  · rw [sup_eq_right.mpr hle, sup_eq_right.mpr (inf_le_inf_left I hle)]
  · rw [sup_eq_left.mpr hle, sup_eq_left.mpr (inf_le_inf_left I hle)]

end DartLean
