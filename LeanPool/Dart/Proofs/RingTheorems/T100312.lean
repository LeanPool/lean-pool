/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Distributive.DistributiveMaxDuo

/-! # `T100312` — a right Noetherian right distributive ring is right duo

**Citation** (`T100312/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), 7.27(3), proof, p. 170: "right distributive right Noetherian rings are right
invariant" (= right duo), from 7.27(1)–(2).

The statement is exactly the entry (side `3 ∧ 3 ⟹ 3`), with its mirror `T100312_left`; no
generalization.  The proof is `DistributiveMaxDuo.P84_left_of_P64_left`: in a left Noetherian
ring every `F/H` (`H < F` left ideals) has a maximal submodule, and Tuganbaev's 7.27(1) argument
(via 3.47) then makes every left ideal two-sided. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- Mirror of `T100312` (left-handed form): *left Noetherian ∧ left distributive ⟹ left duo*. -/
theorem T100312_left : P64.left R ∧ P104.left R → P84.left R := fun h =>
  DistributiveMaxDuo.P84_left_of_P64_left h.2 h.1

/-- **T100312** (DaRT side codes `3 ∧ 3 ⟹ 3`): *right Noetherian ∧ right distributive ⟹ right
duo*. -/
@[dart_ring_theorem]
theorem T100312 : P64.right R ∧ P104.right R → P84.right R :=
  T100312_left (R := Rᵐᵒᵖ)

end DartLean
