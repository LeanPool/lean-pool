/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P86.Def

/-! # Database of Ring Theory logic entry 000010 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000010`: "ring is Noetherian on the right ===> ring is Goldie on the right".

Both `P64` (Noetherian) and `P86` (Goldie) are plain `RingProperty`s, so per this repo's
left-handed convention the rule is stated as `P64.left R → P86.left R`: a left Noetherian ring is
left Goldie. DART's right-handed sentence is the instantiation at `Rᵐᵒᵖ`.

`P86.left R` is the conjunction of the two Goldie conditions, both on the left:

* **finite uniform dimension** (`P85`): there is no `ℕ`-indexed family of nonzero left ideals whose
  sum is direct. In a Noetherian module an independent family has only finitely many nonzero
  members (`Submodule.finite_ne_bot_of_iSupIndep`), while `{n : ℕ | f n ≠ ⊥} = Set.univ` is
  infinite.
* **ACC on left annihilators**: `WellFoundedGT` on the sub-poset of left ideals of the form
  `leftAnnihilator X`. Noetherian gives `WellFoundedGT (Submodule R R)` outright, and
  `Subtype.wellFoundedGT` restricts it to any sub-poset — the annihilator condition is not even
  used. -/
@[dart_ring_theorem]
theorem T10 : P64.left R → P86.left R := by
  dsimp [P64, P86, P85]
  intro h
  have hN : IsNoetherian R R := h
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hne, hind⟩
    have hfin := Submodule.finite_ne_bot_of_iSupIndep hind
    rw [Set.eq_univ_of_forall (s := {i | f i ≠ ⊥}) hne] at hfin
    exact Set.infinite_univ hfin
  · infer_instance

end DartLean
