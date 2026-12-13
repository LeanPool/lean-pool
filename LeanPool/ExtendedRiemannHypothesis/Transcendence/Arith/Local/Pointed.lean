/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Local.Place

/-!
# Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

/-- The image of the local Galois group in the absolute Galois group of the number field. -/
def decompAt : Subgroup (GK K) := (resK K ι).range

/-- The image of local inertia in the absolute Galois group of the number field. -/
def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)

theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩

/-- An arithmetic Frobenius, once existence of Frobenius is proved. -/
def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)

theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩

theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩

theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed

instance : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact

theorem isClosed_inertiaAt : IsClosed (inertiaAt K ι : Set (GK K)) :=
  (((isClosed_inertia p).preimage continuous_subtype_val).isCompact.image
    (continuous_resK K ι)).isClosed

instance : CompactSpace (inertiaAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaAt K ι).isCompact

variable {K} [NumberField K] (v : FinPlace K)

/-- Fix a point over v. -/
def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose

@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec

/-- The decomposition subgroup for the chosen embedding at `v`. -/
abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)

/-- The inertia subgroup for the chosen embedding at `v`. -/
abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)

/-- An arithmetic Frobenius lift at the specified finite place. -/
abbrev arithFrob : GK K := arithFrobAt K (pointAt v)

end Arith

end OAI.NumberTheory.Transcendence
