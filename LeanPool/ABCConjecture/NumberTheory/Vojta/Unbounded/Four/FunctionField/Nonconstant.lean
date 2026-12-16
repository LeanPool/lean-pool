/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.PlaceOrder
import Mathlib.NumberTheory.FunctionField

/-!
# Nonconstant functions on a curve
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open IntermediateField Module

variable {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
  {x y : F}

@[simp] theorem not_nonconstant_iff :
    ¬Nonconstant x ↔ ∃ a, algebraMap K F a = x := not_not

theorem nonconstant_iff_transcendental : Nonconstant x ↔ Transcendental K x := by
  rw [Transcendental, ← mem_algebraicClosure_iff,
    (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  rfl

theorem Nonconstant.transcendental (hx : Nonconstant x) : Transcendental K x :=
  nonconstant_iff_transcendental.mp hx

theorem Nonconstant.ne (hx : Nonconstant x) (a : K) : x ≠ algebraMap K F a :=
  fun h => hx ⟨a, h.symm⟩

theorem Nonconstant.ne_zero (hx : Nonconstant x) : x ≠ 0 := by simpa using hx.ne 0

theorem Nonconstant.sub_algebraMap (hx : Nonconstant x) (a : K) :
    Nonconstant (x - algebraMap K F a) := by
  rintro ⟨b, hb⟩
  exact hx ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

theorem Nonconstant.inv (hx : Nonconstant x) : Nonconstant x⁻¹ := by
  rintro ⟨a, ha⟩
  exact hx ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩


theorem nonconstant_map_iff (φ : F →ₐ[K] L) :
    Nonconstant (φ x) ↔ Nonconstant x := by
  refine not_congr (exists_congr fun a => ?_)
  rw [← φ.commutes]
  exact φ.injective.eq_iff

theorem Nonconstant.map (hx : Nonconstant x) (φ : F →ₐ[K] L) : Nonconstant (φ x) :=
  (nonconstant_map_iff φ).mpr hx

theorem Place.nonconstant_of_ord_ne (P : Place F) (h : P.ord x ≠ 0) :
    Nonconstant x := by
  rintro ⟨a, rfl⟩
  exact h (P.ord_algebraMap a)

variable [IsCurve F]

theorem exists_nonconstant (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ x : F, Nonconstant x := by
  obtain ⟨x, hx, -⟩ := IsCurve.exists_nonconstant_finite (F := F)
  exact ⟨x, hx⟩

theorem Nonconstant.finite (hx : Nonconstant x) : Module.Finite K⟮x⟯ F := by
  obtain ⟨y, hy, fin⟩ := IsCurve.exists_nonconstant_finite (F := F)
  let e := RatFunc.algEquivOfTranscendental y hy.transcendental
  let f := K⟮y⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr fin)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hx.transcendental

end OAI.NumberTheory.Vojta.Unbounded.Four
