/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P71.Def
public import LeanPool.Dart.Proofs.RingProperties.P87.Def

/-! # Database of Ring Theory logic entry 000060 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000060`: "ring is semihereditary on the right ===> ring is coherent on the right".

Per this repo's left-handed convention both sides are read on the left: every finitely generated
left ideal being projective (`P71`) implies every finitely generated left ideal is finitely
presented (`P87`). The content is the standard fact that a finitely generated projective module
is finitely presented (`Module.finitePresentation_of_projective`); the finite generation of the
ideal `I` as a submodule of `R` is upgraded to `Module.Finite R I` via `Submodule.fg_top`. -/
@[dart_ring_theorem]
theorem T60 : P71.left R → P87.left R := by
  dsimp [P71, P87, RingProperty.left]
  intro h I hI
  have _ : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have _ : Module.Projective R I := h I hI
  exact Module.finitePresentation_of_projective R I

end DartLean
