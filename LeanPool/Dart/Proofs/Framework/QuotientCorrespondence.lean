/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The correspondence theorem / third isomorphism theorem for `TwoSidedIdeal`

For a two-sided ideal `I : TwoSidedIdeal R`, two-sided ideals of the quotient ring
`I.ringCon.Quotient` correspond to two-sided ideals of `R` containing `I`, and the resulting
"double quotient" is isomorphic to a single quotient of `R`. This is the general (noncommutative)
statement of the correspondence/third-isomorphism theorem, needed for any `MP4`-style argument
("passes to quotient rings") about a property that is itself defined by quantifying over proper
two-sided ideals and their quotients (e.g. `P16` "fully semiprime", `P17` "fully prime").

Mathlib's `Ideal.quotQuotEquivQuotSup`/`Ideal.quotientQuotientEquivQuotientOfLE`-style facts (in
`Mathlib/RingTheory/Ideal/Quotient/Operations.lean`) are `CommRing`-only (they go via `Ideal.sup`,
which needs commutativity to relate to the pulled-back ideal cleanly). We instead build the
isomorphism directly from the **first** isomorphism theorem (`RingHom.quotientKerEquivOfSurjective`,
which *is* stated for general `Ring`/`Semiring`) applied to the composite surjection
`R →+* I.ringCon.Quotient →+* I.ringCon.Quotient ⧸ K.asIdeal`, whose kernel computes directly to the
pulled-back ideal via `TwoSidedIdeal.comap`.
-/

@[expose] public section



universe u

namespace DartLean

namespace TwoSidedIdeal

variable {R : Type u} [Ring R]

/-- The `RingCon`-quotient `I.ringCon.Quotient` (used by `MP4`'s statement) agrees with the
ordinary `Ideal.Quotient` `R ⧸ I.asIdeal`: both are `R ⧸ RingHom.ker I.ringCon.mk'`, and that
kernel computes to `I.asIdeal` via `TwoSidedIdeal.ker_ringCon_mk'`. Useful for any `MP4` argument
about a property stated via `Ideal S`/`Ideal.Quotient` (e.g. `IsBezout`, or a distributive-ideal-
lattice condition) rather than via `TwoSidedIdeal`. -/
noncomputable def ringConQuotientRingEquiv (I : TwoSidedIdeal R) :
    I.ringCon.Quotient ≃+* R ⧸ I.asIdeal := by
  have hker : RingHom.ker I.ringCon.mk' = I.asIdeal := by
    ext x
    rw [RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal, ← TwoSidedIdeal.mem_ker,
      TwoSidedIdeal.ker_ringCon_mk']
  exact ((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective I.ringCon.mk'_surjective)).symm

/-- **Correspondence theorem, "proper pulls back to proper" direction.** For `I : TwoSidedIdeal R`
and a proper two-sided ideal `K` of the quotient ring `I.ringCon.Quotient`, the pullback of `K`
along the quotient map `I.ringCon.mk' : R →+* I.ringCon.Quotient` is again a proper two-sided ideal
of `R`. (It also contains `I`, since `TwoSidedIdeal.comap` of anything always contains the kernel
of the map — we don't need that fact separately here.) -/
theorem comap_mk'_ne_top {I : TwoSidedIdeal R} {K : TwoSidedIdeal I.ringCon.Quotient}
    (hK : K ≠ ⊤) : TwoSidedIdeal.comap I.ringCon.mk' K ≠ ⊤ := by
  intro hc
  refine hK (TwoSidedIdeal.eq_top K ?_)
  have h1 : (1 : R) ∈ TwoSidedIdeal.comap I.ringCon.mk' K := hc ▸ TwoSidedIdeal.mem_top _
  rw [TwoSidedIdeal.mem_comap] at h1
  simpa using h1

/-- **Third isomorphism theorem for two-sided ideals.** For `I : TwoSidedIdeal R` and `K` a
two-sided ideal of the quotient ring `S := I.ringCon.Quotient`, the double quotient `S ⧸ K.asIdeal`
is isomorphic to `R ⧸ I'.asIdeal`, where `I' := TwoSidedIdeal.comap I.ringCon.mk' K` is the
two-sided ideal of `R` that `K` pulls back to under the correspondence theorem. Proved via the
first isomorphism theorem applied to the composite surjection `R →+* S →+* S ⧸ K.asIdeal`, whose
kernel is exactly `I'.asIdeal`. -/
noncomputable def quotientQuotientEquiv (I : TwoSidedIdeal R) (K : TwoSidedIdeal
    I.ringCon.Quotient) :
    R ⧸ (TwoSidedIdeal.comap I.ringCon.mk' K).asIdeal ≃+* I.ringCon.Quotient ⧸ K.asIdeal := by
  have hgsurj : Function.Surjective ((Ideal.Quotient.mk K.asIdeal).comp I.ringCon.mk') :=
    Ideal.Quotient.mk_surjective.comp I.ringCon.mk'_surjective
  have hker : RingHom.ker ((Ideal.Quotient.mk K.asIdeal).comp I.ringCon.mk')
      = (TwoSidedIdeal.comap I.ringCon.mk' K).asIdeal := by
    ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_comap]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hgsurj)

end TwoSidedIdeal

end DartLean
