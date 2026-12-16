/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerAverage
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! Cardinality after projection to a fixed quotient. Each finer
label is constant on the fibres of the projection. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {W H Q : Type} [Group W] [Group H] [CommGroup Q]
  {F G : Subgroup W} {π : W →* H} {f : W → Q} {x y : W}
  {X Y S : Finset W} {n m : ℕ}

open Classical in
/-- A map that describes a layer quotient and is multiplicative on the upper subgroup. -/
structure Layer (π : W →* H) (F G : Subgroup W) (f : W → Q) : Prop where
  down : G ≤ F
  low : π.ker ≤ G
  mul : ∀ {x y}, x ∈ F → y ∈ F → f (x * y) = f x * f y
  ker : ∀ {x}, x ∈ F → (f x = 1 ↔ x ∈ G)

namespace Layer
variable (p : Layer π F G f)
include p

open Classical in
theorem inv (hx : x ∈ F) : f x⁻¹ = (f x)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← p.mul (F.inv_mem hx) hx, inv_mul_cancel]
  exact (p.ker F.one_mem).mpr G.one_mem

open Classical in
theorem agree (hx : x ∈ F) (hy : y ∈ F) (e : π x = π y) : f x = f y := by
  have b : x * y⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
  have z := (p.ker (F.mul_mem hx (F.inv_mem hy))).mpr (p.low b)
  rwa [p.mul hx (F.inv_mem hy), p.inv hy, mul_inv_eq_one] at z

end Layer

variable [DecidableEq W] [DecidableEq Q] [DecidableEq H]

open Classical in
/-- The cardinality of the image of the finite set under the projection. -/
def mass (π : W →* H) (X : Finset W) := (X.image π).card
open Classical in
/-- The elements of a finite set that map to a given value. -/
def fibre (f : W → Q) (X : Finset W) (a : Q) := X.filter (fun x => f x = a)
open Classical in
/-- The projected mass of each fibre of the layer map. -/
def weight (π : W →* H) (f : W → Q) (X : Finset W) := fun a => mass π (fibre f X a)

open Classical in
omit [DecidableEq W] [DecidableEq Q] in
theorem mass_mono (π : W →* H) (h : X ⊆ Y) : mass π X ≤ mass π Y :=
  card_le_card (image_mono _ h)

open Classical in
omit [DecidableEq Q] in
theorem mass_left (π : W →* H) (x : W) (X : Finset W) :
    mass π ({x} * X) = mass π X := by
  rw [mass, image_mul, image_singleton, card_singleton_mul]
  rfl

open Classical in
omit [DecidableEq Q] in
theorem mass_right (π : W →* H) (X : Finset W) (x : W) :
    mass π (X * {x}) = mass π X := by
  rw [mass, image_mul, image_singleton, card_mul_singleton]
  rfl

open Classical in
omit [CommGroup Q] [DecidableEq W] in
theorem weight_pos (π : W →* H) (f : W → Q) (X : Finset W) {a} (h : a ∈ X.image f) :
    0 < weight π f X a := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨π x, mem_image_of_mem _ (mem_filter.mpr ⟨hx, rfl⟩)⟩

open Classical in
omit [DecidableEq W] in
theorem Layer.sum (p : Layer π F G f) (s : (X : Set W) ⊆ F) :
    ∑ a ∈ X.image f, weight π f X a = mass π X := by
  let t := fun a => (fibre f X a).image π
  have dis : (↑(X.image f) : Set Q).PairwiseDisjoint t := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro w hw hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨y, hy, e⟩ := mem_image.mp hv
    obtain ⟨r, rfl⟩ := mem_filter.mp hx
    obtain ⟨q, rfl⟩ := mem_filter.mp hy
    exact ne (p.agree (s r) (s q) e.symm)
  have eq : (X.image f).biUnion t = X.image π := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, _, h⟩ := mem_biUnion.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_filter.mp hx).1
    intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨f x, mem_image_of_mem _ hx, mem_image_of_mem _ (mem_filter.mpr ⟨hx,
        rfl⟩)⟩
  exact (card_biUnion dis).symm.trans (congrArg card eq)

end BGT.Layers
