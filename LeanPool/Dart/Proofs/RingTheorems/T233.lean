/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P75.Def
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Database of Ring Theory logic entry 000233 -/

@[expose] public section

universe u

namespace DartLean

namespace T233Aux

variable {R : Type u} [Ring R]

/-- A left V ring is semiprimitive: instantiate "every module has zero radical" at `M := R`.

This is the same one-liner as `DartLean.Slop.RingTheorems.T69.T69_of_left` (DART `LOG_000069`);
it is repeated here rather than imported so that `T233` does not depend on another `T<n>` file.
`Ring.jacobson R` is an `abbrev` for `Module.jacobson R R`, which is definitionally
`sInf {N : Submodule R R | IsCoatom N}`. -/
theorem T233_jacobson_eq_bot_of_vRing (h : P75.left R) : Ring.jacobson R = ⊥ := h R

/-- **The mathematical core of `LOG_000233`** (Utumi 1965 / Johnson): a left self-injective
ring whose Jacobson radical vanishes is von Neumann regular.

Both halves come from `DartLean/Slop/Annihilators/Singular.lean`:

1. **Utumi's theorem** (Lam, *Lectures on Modules and Rings*, 13.2(1)): for a left self-injective
   ring the left singular ideal is the Jacobson radical, `Z(_R R) = J(R)`. The inclusion needed
   here is `Z ⊆ J` (`mem_jacobson_of_isEssential_leftAnnihilator`), which with `hJ` upgrades
   `J(R) = 0` to *left nonsingularity* (`isLeftNonsingular_of_jacobson_eq_bot`).
2. **The Utumi core** (`exists_isEssential_leftAnnihilator_sub`): in a left self-injective ring,
   for every `a` there is `x` with `a - a * x * a` in the left singular ideal. By Zorn pick a
   left ideal `C` maximal disjoint from `l(a)`, so `l(a) ⊕ C` is essential; right multiplication
   by `a` is injective on `C`, and Baer's criterion inverts it by right multiplication by some
   `x`; then `l(a) ⊔ C` left-annihilates `a - a * x * a`.

Nonsingularity applied to (2) gives `a = a * x * a`. This is the same two-step argument as
`T219` ("nonsingular + self-injective ⟹ von Neumann regular"), with `hJ` supplying the
nonsingularity through Utumi's theorem rather than by hypothesis; note that `J(R) = 0` is
genuinely needed, since `ℤ/4` is self-injective with singular ideal `(2) ≠ 0`. -/
theorem T233_vonNeumannRegular_of_selfInjective_of_jacobson_eq_bot
    (hinj : Module.Injective R R) (hJ : Ring.jacobson R = ⊥) :
    IsVonNeumannRegular R := by
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_jacobson_eq_bot hinj hJ
  intro a
  obtain ⟨x, hx⟩ := exists_isEssential_leftAnnihilator_sub hinj a
  exact ⟨x, sub_eq_zero.mp (hns _ hx)⟩

end T233Aux

open T233Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000233` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is V ring on the left or right AND ring is self-injective on the left or right ⟹ ring is
von Neumann regular."*

Raw DART: `hyps = ring_deduced("has", 4, 75) AND ring_deduced("has", 4, 80)`,
`concs = ring_deduced("has", 0, 14)`. Side code `4` is "on the left **or** right", i.e. a genuine
*disjunction* of the two one-sided readings, on **each** of the two hypotheses independently — so
the mixed combinations (left V ring + right self-injective, and vice versa) are asserted too.
Neither `PROP_000075` (V ring) nor `PROP_000080` (self-injective) is symmetric, so both are plain
`RingProperty`s here and the hypotheses are spelled `P75.left R ∨ P75.right R` and
`P80.left R ∨ P80.right R`. The conclusion `PROP_000014` (von Neumann regular, side code `0`) is
symmetric.

## Why all four combinations collapse to one lemma

* A one-sided V ring is semiprimitive (`T233_jacobson_eq_bot_of_vRing`, = `LOG_000069`), and the
  Jacobson radical is left/right symmetric (`P6` is a `SymmetricRingProperty`; this repo proves
  the left/right agreement in `DartLean.RingProperties.P24.Def`). So *either* V-ring
  disjunct yields `Ring.jacobson R = ⊥`, an unhanded statement.
* Von Neumann regularity is likewise symmetric (`P14`). So the right self-injective branch is
  just `T233_vonNeumannRegular_of_selfInjective_of_jacobson_eq_bot` instantiated at `Rᵐᵒᵖ`
  (`P80.right R` is by definition `P80.left Rᵐᵒᵖ`), transported back by `P14.symmetric_iff`.

All the actual content is therefore the single mixed-free statement "self-injective +
`J(R) = 0` ⟹ von Neumann regular" — Utumi's theorem plus Johnson's — which is
`T233_vonNeumannRegular_of_selfInjective_of_jacobson_eq_bot`, proved on top of the singular-ideal
theory in `DartLean/Slop/Annihilators/Singular.lean`.

## Is the self-injectivity hypothesis needed?

**Yes** — DART's rule is not redundant. Being a V ring alone does *not* imply von Neumann
regularity: Cozzens (1970) constructed simple principal left-and-right ideal *domains* that are
left and right V rings; a domain is von Neumann regular only if it is a division ring, and these
are not. (Commutatively the two notions *do* coincide — that is `LOG_000172` / `T172` in this
repo — which is why the noncommutative counterexample has to be this exotic.) Conversely
self-injectivity alone is not enough either: `ℤ/4ℤ` is self-injective but not regular.

## Extra hypotheses

None beyond DART's. The statement below holds for an arbitrary `Ring R` — no commutativity, no
`Nontrivial`, no finiteness. The only deviation from DART's wording is the universe restriction
already baked into `P75`'s definition (see its docstring); since that restriction only *weakens*
the hypothesis, and the proof uses it solely at `M := R` (same universe as `R`), it costs nothing
here. -/
@[dart_ring_theorem]
theorem T233 : (P75.left R ∨ P75.right R) ∧ (P80.left R ∨ P80.right R) → P14 R := by
  rintro ⟨hV, hI⟩
  have hJ : Ring.jacobson R = ⊥ := by
    rcases hV with h | h
    · exact T233_jacobson_eq_bot_of_vRing h
    · exact (P6.symmetric_iff R).mpr (T233_jacobson_eq_bot_of_vRing (R := Rᵐᵒᵖ) h)
  dsimp [P14]
  rcases hI with h | h
  · exact T233_vonNeumannRegular_of_selfInjective_of_jacobson_eq_bot h hJ
  · refine (P14.symmetric_iff R).mpr ?_
    exact T233_vonNeumannRegular_of_selfInjective_of_jacobson_eq_bot (R := Rᵐᵒᵖ) h
      ((P6.symmetric_iff R).mp hJ)

end DartLean
