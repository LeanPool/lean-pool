/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Price.Geometry.Base

/-! # Computing with generators

Realize lattice and Minkowski operations via finite sets of sites.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

open scoped Classical in
lemma hull_union (s t : Finset Plane) : hull (s ∪ t) = hull s ⊔ hull t := by
  simp only [hull_eq_sup, Finset.sup_union]

open scoped Classical in
lemma hull_image_smul (r : ℝ) (s : Finset Plane) :
    hull (s.image (r • ·)) = r • hull s := by
  apply SetLike.ext'
  rw [coe_hull, Finset.coe_image, coe_smul, coe_hull, ← convexHull_smul]
  rw [Set.smul_set_insert, smul_zero]
  rfl

open scoped Classical in
lemma coe_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s : Set Plane) = convexHull ℝ (s : Set Plane) := by
  rw [coe_hull, Set.insert_eq_of_mem hs]

open scoped Classical in
lemma hull_add (s t : Finset Plane) (hs : 0 ∈ s) (ht : 0 ∈ t) :
    hull (s + t) = hull s + hull t := by
  have h : 0 ∈ s + t := by simpa using Finset.add_mem_add hs ht
  apply SetLike.ext'
  rw [coe_hull_of_zero_mem h, Finset.coe_add, convexHull_add,
    coe_add, coe_hull_of_zero_mem hs, coe_hull_of_zero_mem ht]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
