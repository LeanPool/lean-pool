/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P155.Def
public import LeanPool.Dart.Proofs.RingProperties.P156.Def

/-! # Database of Ring Theory logic entry 000421 -/

@[expose] public section

universe u

namespace DartLean

open Polynomial

variable {R : Type u} [Ring R]

/-- The one-sided core of `T421`: an Armendariz ring is left McCoy.

If `f * g = 0` with `f ≠ 0`, take `r := f.leadingCoeff ≠ 0`. The Armendariz condition kills every
product `f.coeff i * g.coeff j`, so in particular `r * g.coeff j = 0` for all `j`, i.e.
`C r * g = 0`. (Note `g ≠ 0` is not needed for this direction.) -/
theorem mcCoy_of_armendariz
    (h : ∀ f g : R[X], f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0) :
    ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ C r * g = 0 := by
  intro f g hf _ hfg
  refine ⟨f.leadingCoeff, leadingCoeff_ne_zero.mpr hf, ?_⟩
  ext n
  simpa [coeff_C_mul] using h f g hfg f.natDegree n

/-- DART `LOG_000421`: *"ring is Armendariz `===>` ring is McCoy on the left and right."*

**Handedness.** The conclusion `PROP_000156` (McCoy) carries side code `1` = "on the left **and**
right", so it is formalized as the conjunction `P156.left R ∧ P156.right R`. The hypothesis
`PROP_000155` (Armendariz) is a `SymmetricRingProperty`, which is what makes the two-sided
conclusion available: `P155.symmetric` transports the Armendariz condition to `Rᵐᵒᵖ`, and
`P156.right R` is by definition `P156.left Rᵐᵒᵖ`, so both conjuncts come from the same
one-sided lemma `mcCoy_of_armendariz`. -/
@[dart_ring_theorem]
theorem T421 : P155 R → P156.left R ∧ P156.right R := by
  intro h
  exact ⟨mcCoy_of_armendariz h, mcCoy_of_armendariz (P155.symmetric h)⟩

end DartLean
