/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Adele.Ideal
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.LocalGlobal

/-!
# Global norms and Galois groups

Diagonal compatibility for idele norms; norm by product over the group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

open scoped Classical in
lemma ideal_single_inf (v : InfinitePlace K) (x : (Place.inf v).Completionˣ) :
    ideal (single (.inf v) x) = 1 := by
  rw [ideal_eq_one, single_mem_level]
  simp

open scoped Classical in
lemma isOpen_ker_ideal :
    IsOpen ((ideal (K := K)).ker : Set (Idele K)) :=
  (ker_ideal (K := K)).symm ▸ isOpen_level ∅

open scoped Classical in
lemma isLocallyConstant_ideal : IsLocallyConstant (ideal (K := K)) := by
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hd : Tendsto (· / x) (𝓝 x) (𝓝 1) := by
    simpa using ((continuous_id'.div_const x).tendsto x)
  filter_upwards [hd (isOpen_ker_ideal.mem_nhds ideal.ker.one_mem)] with y hy
  change ideal (y / x) = 1 at hy
  rw [map_div, div_eq_one] at hy
  change ideal y ∈ s
  exact hy.symm ▸ (show ideal x ∈ s from hx)

open scoped Classical in
lemma isLocallyConstant_classMap : IsLocallyConstant (classMap (K := K)) :=
  (isLocallyConstant_ideal (K := K)).comp (ClassGroup.mk K)

variable (K) {L : Type*} [Field L] [NumberField L] [Algebra K L]

open scoped Classical in
lemma normMap_diag (y : Lˣ) :
    normMap (algebraMap K L) (diag y) = diag (Units.map (Algebra.norm K) y) :=
  ext (fun v => Place.prod_normMap v y)

variable [IsGalois K L]

open scoped Classical in
lemma map_normMap (y : Idele L) :
    map (algebraMap K L) (normMap (algebraMap K L) y) = ∏ g : Gal(L/K), g • y := by
  apply ext
  intro w
  rw [prod_apply]
  exact Place.mapUnits_prod_normMap (K := K) ⟨w, rfl⟩ (fun z => y z.val)

end Idele
end OAI.NumberTheory.Transcendence.Arith
