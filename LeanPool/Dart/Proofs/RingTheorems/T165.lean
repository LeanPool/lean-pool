/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P105.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def

/-! # Database of Ring Theory logic entry 000165 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000165`: *"ring is uniform on the right ===> ring is finite uniform dimension on the
right"*.

`P105` is uniformity of `R` as a module over itself, spelled as `Nontrivial R` together with "any
two nonzero (left) ideals meet nontrivially"; `P85` is finite uniform (Goldie) dimension, spelled
as "there is no `ℕ`-indexed family of nonzero left ideals whose sum is direct". Both are stated
left-handedly per this repo's convention, so this is `P105.left R → P85.left R`.

The proof only needs *two* members of the offending family: if `f : ℕ → Submodule R R` is an
independent family of nonzero left ideals, then `f 0` and `f 1` are disjoint
(`iSupIndep.pairwiseDisjoint`), i.e. `f 0 ⊓ f 1 = ⊥`, contradicting uniformity. (The uniform
dimension of a uniform module is in fact exactly `1`; here we only need that it is `< 2`.) -/
@[dart_ring_theorem]
theorem T165 : P105.left R → P85.left R := by
  dsimp [P105, P85]
  rintro ⟨-, huniform⟩ ⟨f, hne, hind⟩
  exact huniform (f 0) (f 1) (hne 0) (hne 1)
    (disjoint_iff.mp (hind.pairwiseDisjoint (by decide : (0 : ℕ) ≠ 1)))

end DartLean
