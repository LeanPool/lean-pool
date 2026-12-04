/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension

/-! # Database of Ring Theory logic entry 100033 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is not finite uniform dimension on the left `<==>` has uniform dimension `∞` on the
left."*

**Why it is worth adding.** `DIM_000006` (uniform dimension) has only 14 recorded values in the
whole table, while 51 rings are recorded *not* of finite uniform dimension on the left and 57 on
the right — and **not one of them has a `DIM_000006` row**. The rule is consistent with the
table: the value `$\infty$` does not occur in the `DIM_000006` column, and all 14 existing values
sit on rings recorded *finite* uniform dimension.

**What there is to prove.** Under DaRT's own wording of `DIM_000006` — *"the maximum finite
number of uniform right ideals whose direct sum is an essential right ideal in `R`, or `∞` if no
such maximum exists"* — the rule is definitional, so the mathematical content is entirely in
pinning down what `= ∞` means. `udim R R` (`DartLean/Slop/ChainConditions/GoldieDimension.lean`)
    is the `ℕ∞`-valued
supremum of the lengths of independent families of nonzero left ideals, so `T100033` is
`udim_eq_top_iff`. Two more readings of `∞` are proved equivalent to `¬ P85.left R` below, which
is what makes the row safe to record:

* `T100033_forall_hasIndepChain` — *no maximum*: `R` contains independent families of nonzero
  left ideals of **every** finite length.
* `T100033_no_essential_uniform_sum` — *no value*: there is no finite direct sum of uniform left
  ideals that is essential in `R` at all, so DaRT's defining phrase denotes nothing finite.
  (`hasFiniteUniformDimension_of_isUniformSum` and `exists_isUniformSum_isEssential`.)

`P85.left R` is *definitionally* `HasFiniteUniformDimension R R`
(`DartLean/Slop/ChainConditions/UniformDimension.lean`), i.e. "no `ℕ`-indexed independent
family of nonzero left
ideals".

**Stated as an equivalence (`variety: 1`), and correctly so**, with no extra hypothesis.
**Sided on both ends** (`PROP_000085` is `symmetric: false` and so is `DIM_000006`), hence
`symmetric: false`: the engine supplies the right-handed rule, which is this statement for `Rᵐᵒᵖ`.

**No new content beyond DaRT's definitions**, deliberately: this row exists to let the engine
*use* a definition it currently only states in prose, in the same way **T100028**
(`DIM_000002 = ∞ ↔ ¬PROP_000063`) does for composition length. -/
@[dart_ring_theorem]
theorem T100033 : ¬ P85.left R ↔ udim R R = ⊤ :=
  udim_eq_top_iff.symm

/-- `T100033` with `udim R R = ⊤` unfolded: `R` has independent families of nonzero left ideals
of every finite length. -/
theorem T100033_forall_hasIndepChain :
    ¬ P85.left R ↔ ∀ n : ℕ, HasIndepChain n (⊤ : Submodule R R) := by
  refine ⟨fun h n => ?_, fun h => T100033.mpr (udim_eq_top_of_forall_hasIndepChain h)⟩
  obtain ⟨f, h0, hi⟩ := not_not.mp h
  exact hasIndepChain_top_of_iSupIndep h0 hi n

/-- The same equivalence against DART's own literal wording of `DIM_000006` (*"the maximum finite
number of uniform right ideals whose direct sum is an essential right ideal in `R`, or `∞` if no
such maximum exists"*): `PROP_000085` fails exactly when **no** finite direct sum of uniform left
ideals is essential in `R`, so the quantity DART describes has no finite value. See `T100033`. -/
theorem T100033_no_essential_uniform_sum :
    ¬ P85.left R ↔ ¬ ∃ (n : ℕ) (E : Submodule R R), IsUniformSum n E ∧ IsEssential E := by
  constructor
  · rintro h ⟨n, E, hE, hess⟩
    exact h (hasFiniteUniformDimension_of_isUniformSum hE hess)
  · intro h hfin
    exact h (exists_isUniformSum_isEssential hfin)

end DartLean
