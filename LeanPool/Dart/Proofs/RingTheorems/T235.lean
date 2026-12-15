/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P83.Def
public import LeanPool.Dart.Proofs.Injectivity.PInjective
public import LeanPool.Dart.Proofs.Injectivity.UtumiDedekindFinite
public import LeanPool.Dart.Proofs.Injectivity.InjectiveHull

/-! # Database of Ring Theory logic entry 000235 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The one-sided half of DART `LOG_000235` (**Utumi's theorem**): a ring that is self-injective
on **both** sides satisfies "zero left annihilator ⟹ unit".

`P80.left R` is `Module.Injective R R` (`R` injective as a left module over itself) and
`P80.right R` is the same for `Rᵐᵒᵖ`, i.e. `R` injective as a right module over itself.
`P83.left R` is `∀ x, (∀ y, y * x = 0 → y = 0) → IsUnit x`.

Two ingredients, both in `DartLean/Slop/`:

* left self-injectivity makes `R` left P-injective, and over a left P-injective **Dedekind
  finite** ring an element with zero left annihilator is a unit
  (`isUnit_of_leftAnn_eq_bot`: Baer's criterion on the left ideal `R x` produces `c` with
  `x * c = 1`, and direct finiteness upgrades that to a two-sided inverse);
* Dedekind finiteness itself is **Utumi's theorem** — a left *and* right self-injective ring is
  left and right CS, hence directly finite (`isDedekindFiniteMonoid_of_isCSRing`).

Both hypotheses are genuinely needed; see the note on `T235`. -/
theorem T235_left (h₁ : P80.left R) (h₂ : P80.right R) : P83.left R := by
  dsimp [P80, P83] at h₁ h₂ ⊢
  have hdf : IsDedekindFiniteMonoid R :=
    isDedekindFiniteMonoid_of_isCSRing (isCSRing_of_injective h₁) (isCSRing_of_injective h₂)
  exact fun _ hx => isUnit_of_leftAnn_eq_bot hdf (pInjective_of_injective h₁) hx

/-- DART `LOG_000235`: self-injective on the left and right ⟹ co-Hopfian on the left and right.

Unlike most rules, DART tags **both** sides of this rule with side code `1`
("on the left and right"), not with a one-sided code, so the faithful formalization conjoins
`.left` and `.right` on each side rather than reading the rule left-handedly. That is not a
stylistic choice here: **the one-sided reading is false.** Let `V` be an infinite-dimensional
vector space over a division ring `D` and `E = End_D(V)`. `E` is von Neumann regular and
self-injective on exactly one side, and it is not Dedekind-finite (a shift operator `x` has
`x * c = 1 ≠ c * x`). Whichever side `E` is self-injective on, `E` or `Eᵐᵒᵖ` is left
self-injective and not Dedekind-finite; in it, the element `x` with `x * c = 1`, `c * x ≠ 1`
satisfies `∀ y, y * x = 0 → y = 0` (multiply by `c` on the right) but is not a unit. So
`P80.left R → P83.left R` fails, and DART's two-sided hypothesis is doing real work.

The two-sided statement is Utumi's theorem (a ring that is left *and* right self-injective is
Dedekind-finite), proved in `DartLean/Slop/Injectivity/UtumiDedekindFinite.lean` following Lam,
*Lectures on Modules and Rings*, Theorem (6.48)/Corollary (6.49).

Only `T235_left` carries content: the `.right` component is `T235_left` instantiated at `Rᵐᵒᵖ`,
with the hypotheses swapped and `P80.left R` transported to `P80.left Rᵐᵒᵖᵐᵒᵖ` by
`RingProperty.right_op_of_left`. -/
@[dart_ring_theorem]
theorem T235 : P80.left R ∧ P80.right R → P83.left R ∧ P83.right R := by
  rintro ⟨h₁, h₂⟩
  refine ⟨T235_left h₁ h₂, ?_⟩
  exact T235_left (R := Rᵐᵒᵖ) h₂ (RingProperty.right_op_of_left R h₁)

end DartLean
