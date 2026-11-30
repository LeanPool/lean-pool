/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The iterable analytic family invariant

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:family`,
lines 71–78. DAG node: `D02_AnalyticFamily`.

The forward and inverse families retain fixed finite lists of parameter-dependent segments.
Their coefficients are analytic near the closed parameter interval. The inverse is legal on
the forward image of the common positive compact interval. The base and its inverse have
separate, possibly shorter representations; in particular both may be empty in the seed.

Only the forward family and the short base representation are required to have exponent
product one, exactly as in the definition. The inverse exponent-product theorem is the
separate node `C09_InverseExponentProduct`; it is not an additional premise here.

All scalar functions are total Lean functions. Outside a neighborhood of the specified
parameter interval their values are irrelevant. A local analytic list of positive segments
can always be extended to such data: keep its coefficients where its coefficient and exponent
are positive and use the identity segment elsewhere. Positivity is open, so this preserves
the coefficients on a neighborhood of the closed interval and imposes no global analyticity.

Analyticity of the evaluated map, positivity of its spatial derivative and analyticity of its
first variation follow from the finite positive compositions. They are not extra assumptions.
The roots below are zeros of the actual parameter derivative, not of an independent function.
-/

@[expose] public section

namespace Hilbert16

/-- A fixed finite list of parameter-dependent positive-power segments.

Source: the word families with analytic coefficients in Definition `def:family`, lines 72–74.
The list order is traversal order, as for `PositiveWord`. Analyticity is imposed separately.
The empty list is available for zero-length representations (source §4.2, line 412).
-/
abbrev PositiveWordFamily := List (ℝ → PowerSegment)

namespace PositiveWordFamily

/-- Evaluate the parameter in each segment, retaining the given list representation.

Source: `W_ξ` and its inverse in Definition `def:family`, lines 72–74. Native `List.map`
preserves the length and order; this operation does not evaluate the spatial variable.
-/
def word (W : PositiveWordFamily) (ξ : ℝ) : PositiveWord :=
  W.map (fun s ↦ s ξ)

/-- Every scalar coefficient and exponent is real analytic near each point of `S`.

Source: the analytic coefficient clause of Definition `def:family`, line 74.
Mathlib's `AnalyticOnNhd` includes full neighborhoods at closed parameter endpoints.
No regularity condition is imposed on the positivity proof fields of the segments.
-/
def AnalyticOn (W : PositiveWordFamily) (S : Set ℝ) : Prop :=
  ∀ s ∈ W, AnalyticOnNhd ℝ (fun ξ ↦ (s ξ).a) S ∧
    AnalyticOnNhd ℝ (fun ξ ↦ (s ξ).c) S ∧
    AnalyticOnNhd ℝ (fun ξ ↦ (s ξ).nu) S

/-- The first variation `V(x) = ∂_ξ W_ξ(x)|_{ξ=0}`.

Source: Definition `def:family`, line 76. This is Mathlib's ordinary real derivative of
the actual word evaluation with respect to the parameter, with the spatial input fixed.
-/
noncomputable def firstVariation (W : PositiveWordFamily) (x : ℝ) : ℝ :=
  deriv (fun ξ ↦ (W.word ξ).eval x) 0

end PositiveWordFamily

/-- Witness data for membership in the source class `𝓕(n,b,M)`.

Source: Definition `def:family`, lines 71–78 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.

The common tube is `[lower, upper] ⊂ (0,∞)`. Both family lists have length at most `n`;
the two short base lists have length at most `b`. No equality of the four lengths is required.
`inverse_left` makes the inverse exact on the forward image: writing `y = W_ξ(x)` also
gives `W_ξ(inverse_ξ(y)) = y` and `inverse_ξ(y) ∈ [lower, upper]`. The same observation
applies to the short base inverse. Equality with the base is required only on the source tube.

The selected roots are strictly increasing, hence distinct, and lie strictly between the
endpoints. These are at least `M` roots, with no exclusion of additional roots. `M = 0`
is permitted, and then a singleton tube is permitted as well. For `M > 0`, the root fields
force a nonempty interior and exclude a constant zero variation through the nonzero derivative.

This structure asserts no existence theorem. `Nonempty (AnalyticFamily n b M)` asserts that
some such family exists; a term of the structure retains its words for the next compiler step.
-/
structure AnalyticFamily (n b M : ℕ) where
  /-- Left endpoint of the source positive compact tube (line 72). -/
  lower : ℝ
  /-- Right endpoint of the same tube (line 72). -/
  upper : ℝ
  /-- The entire closed tube has positive inputs (line 72). -/
  lower_pos : 0 < lower
  /-- The source tube is nonempty; singleton tubes are allowed when there are no roots. -/
  lower_le_upper : lower ≤ upper
  /-- Common parameter radius `ξ₀` (line 72). -/
  radius : ℝ
  /-- The parameter interval contains a neighborhood of zero (line 72). -/
  radius_pos : 0 < radius
  /-- The forward word family `W_ξ` (lines 72–74). -/
  forward : PositiveWordFamily
  /-- The separately represented exact inverse family (lines 72–74). -/
  inverse : PositiveWordFamily
  /-- Forward representation budget (line 72). -/
  forward_length : forward.length ≤ n
  /-- Inverse representation budget (line 72). -/
  inverse_length : inverse.length ≤ n
  /-- Analytic scalar coordinates of the forward family (line 74). -/
  forward_analytic : forward.AnalyticOn (Set.Icc (-radius) radius)
  /-- Analytic scalar coordinates of the inverse family (line 74). -/
  inverse_analytic : inverse.AnalyticOn (Set.Icc (-radius) radius)
  /-- Every forward prefix is positive on the common input tube (line 74). -/
  forward_legal : ∀ ξ : ℝ, |ξ| ≤ radius →
    (forward.word ξ).LegalOn (Set.Icc lower upper)
  /-- Every inverse prefix is positive on the corresponding moving image tube (line 74). -/
  inverse_legal : ∀ ξ : ℝ, |ξ| ≤ radius →
    (inverse.word ξ).LegalOn ((forward.word ξ).eval '' Set.Icc lower upper)
  /-- Exact inversion on the tube, hence both inverse identities on the tube and its image. -/
  inverse_left : ∀ ξ : ℝ, |ξ| ≤ radius → ∀ x ∈ Set.Icc lower upper,
    (inverse.word ξ).eval ((forward.word ξ).eval x) = x
  /-- The complete forward exponent product is one for every allowed parameter (line 74). -/
  forward_product : ∀ ξ : ℝ, |ξ| ≤ radius → (forward.word ξ).exponentProduct = 1
  /-- A short representation of `B = W_0` (line 75). -/
  base : PositiveWord
  /-- A short representation of its exact inverse (line 75). -/
  baseInverse : PositiveWord
  /-- Short forward base budget (line 75). -/
  base_length : base.length ≤ b
  /-- Short inverse base budget (line 75). -/
  baseInverse_length : baseInverse.length ≤ b
  /-- The short base represents the same map as the zero-parameter family (line 75). -/
  base_eq : ∀ x ∈ Set.Icc lower upper, base.eval x = (forward.word 0).eval x
  /-- Every prefix of the short base is positive on the input tube (line 75). -/
  base_legal : base.LegalOn (Set.Icc lower upper)
  /-- Every short inverse prefix is positive on the base image tube (line 75). -/
  baseInverse_legal : baseInverse.LegalOn (base.eval '' Set.Icc lower upper)
  /-- Exact inversion of the short base on the source tube (line 75). -/
  baseInverse_left : ∀ x ∈ Set.Icc lower upper, baseInverse.eval (base.eval x) = x
  /-- The short base has exponent product one (line 75). -/
  base_product : base.exponentProduct = 1
  /-- The chosen `M` simple zeros of the actual first variation (line 76). -/
  roots : Fin M → ℝ
  /-- The ordering `x₁ < ⋯ < x_M` from line 76, ensuring distinctness. -/
  roots_strictMono : StrictMono roots
  /-- Roots lie in the real interior of the common compact tube (line 76). -/
  roots_mem : ∀ i, roots i ∈ Set.Ioo lower upper
  /-- Each selected point is a zero of the parameter derivative (line 76). -/
  variation_zero : ∀ i, forward.firstVariation (roots i) = 0
  /-- Each selected zero is simple, using the spatial derivative of the variation (line 76). -/
  variation_simple : ∀ i, deriv forward.firstVariation (roots i) ≠ 0

end Hilbert16
