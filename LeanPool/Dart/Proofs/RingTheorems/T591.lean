/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.RingProperties.P71.Def
public import LeanPool.Dart.Proofs.RingProperties.P72.Def
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection

/-! # Database of Ring Theory logic entry 000591 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000591`: *"ring is Rickart on the left AND ring is Bezout on the left `===>` ring is
semihereditary on the left."*

All three properties carry DART side code `2` ("on the left") and all three are plain
`RingProperty`s, so the statement is uniformly `.left` (matching `T49`, `T60`, `T61`, `T204`,
`T227`); the right-handed version is this theorem instantiated at `R := Rᵐᵒᵖ`.

**Proof.** Let `I` be a finitely generated left ideal. Left Bezout (`P67`, `IsBezout`) makes it
principal, `I = R ∙ x`, i.e. `I` is the range of the left `R`-linear map
`LinearMap.mulRight R x : r ↦ r * x`. Left Rickart (`P72`) says the left annihilator of `x` —
which is exactly `ker (mulRight R x)` — has a complement `p` in the lattice of left ideals. Then
`I ≅ R ⧸ ker (mulRight R x) ≅ p` (first isomorphism theorem plus
`Submodule.quotientEquivOfIsCompl`), and `p` is a direct summand of the free module `R`, hence
projective; projectivity transports along the isomorphism to `I`.

The argument is entirely general (no finiteness, no commutativity, no nontriviality). -/
@[dart_ring_theorem]
theorem T591 : P72.left R ∧ P67.left R → P71.left R := by
  dsimp [P67, P71, P72]
  rintro ⟨hrick, hbez⟩ I hI
  obtain ⟨x, hx⟩ := IsBezout.isPrincipal_of_FG I hI
  obtain ⟨p, hp⟩ := hrick x
  have hrange : LinearMap.range (LinearMap.mulRight R x) = I := by
    rw [hx]
    ext y
    simp [LinearMap.mem_range, Submodule.mem_span_singleton, eq_comm]
  have e1 : (R ⧸ LinearMap.ker (LinearMap.mulRight R x)) ≃ₗ[R] p :=
    Submodule.quotientEquivOfIsCompl _ _ hp
  have e2 : (R ⧸ LinearMap.ker (LinearMap.mulRight R x)) ≃ₗ[R]
      LinearMap.range (LinearMap.mulRight R x) :=
    (LinearMap.mulRight R x).quotKerEquivRange
  have hpproj : Module.Projective R p :=
    Module.Projective.of_split (p.subtype) (Submodule.projectionOnto p _ hp.symm)
      (by ext y; simp [Submodule.projectionOnto_apply_left])
  have : Module.Projective R (LinearMap.range (LinearMap.mulRight R x)) :=
    Module.Projective.of_equiv (e2.symm.trans e1).symm
  rw [hrange] at this
  exact this

end DartLean
