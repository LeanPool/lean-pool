/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundProjection
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Cubic Ground Haar Law -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact atom of the image of a finite uniform measure. Counting fibers handles
finite torus kernels that are larger than their observed Haar restriction. -/
def projectedUniform {A B : Type*} (f : A → B) (y : B) : ℝ :=
  (Nat.card { x : A // f x = y } : ℝ) / (Nat.card A : ℝ)

/-- Every nonempty linear fiber is a translate of the kernel. -/
def linearFiberEquivKer {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F₂ A]
    [Module F₂ B] (f : A →ₗ[F₂] B) (y : B) (a : A) (ha : f a = y) :
    { x : A // f x = y } ≃ ↥(LinearMap.ker f)
    where
  toFun x := ⟨x.val - a, by rw [LinearMap.mem_ker, map_sub, x.property, ha, sub_self]⟩
  invFun k := ⟨k.val + a, by rw [map_add, LinearMap.mem_ker.mp k.property, ha, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val a)
  right_inv k := Subtype.ext (add_sub_cancel_right k.val a)

/-- Projection of a finite uniform linear law is uniform on the exact linear image. -/
theorem projectedUniform_linear {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F₂ A]
    [Module F₂ B] [Finite A] (f : A →ₗ[F₂] B) (y : B) :
    projectedUniform f y =
      if y ∈ LinearMap.range f then 1 / (Nat.card ↥(LinearMap.range f) : ℝ) else 0 :=
  by
  classical
  unfold projectedUniform
  by_cases hy : y ∈ LinearMap.range f
  · rw [ite_eq_left hy]
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
    have hF := Nat.card_congr (linearFiberEquivKer f y a ha)
    have hC := AddSubgroup.card_ker_mul_card_range f.toAddMonoidHom
    change Nat.card ↥(LinearMap.ker f) * Nat.card ↥(LinearMap.range f) = Nat.card A at hC
    have hpos : 0 < (Nat.card ↥(LinearMap.ker f) : ℝ) := by exact_mod_cast Nat.card_pos
    rw [hF, ← hC, Nat.cast_mul]
    rw [div_mul_eq_div_div, div_self hpos.ne']
  · let : IsEmpty { x : A // f x = y } :=
      ⟨fun x => hy (LinearMap.mem_range.mpr ⟨x.val, x.property⟩)⟩
    simp [hy]

/-- On any fixed finite observed set the exact periodic cubic kernel is distributed
as the native Haar restriction, for every sufficiently large 2^j−1 period.
This is the ground factor of the selected-state argument; thermal convergence
and independence from the correction must still be proved separately. -/
theorem torusGround_Haar_same_finite_law (O : Finset Site) (j : ℕ) (hj : j ≠ 0)
    (hLarge : (∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree) < 2 ^ j) :
    projectedUniform (torusGroundRead (2 ^ j - 1) O) = projectedUniform (haarGroundRead O) :=
  by
  have hjp : 1 < (2 : ℕ) ^ j := Nat.one_lt_pow (by omega) (by decide)
  let : NeZero ((2 : ℕ) ^ j - 1) := ⟨by omega⟩
  let : Finite (torusGroundSpace (2 ^ j - 1)) := inferInstance
  let : Finite (Module.Dual F₂ (labSpan (fun i : ↥O => siteM i.val) 1)) :=
    Module.finite_of_finite F₂
  funext y
  rw [projectedUniform_linear, projectedUniform_linear,
    torus_ground_projection_eq O j hj hLarge]

end
end U1.Chi
