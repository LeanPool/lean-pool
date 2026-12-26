/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Orbit32Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! All complementary subspaces arise by translating the columns.
Affine permutations of the point set give equivalences of these subspaces. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
noncomputable section

open scoped Classical in
theorem expand (x : Point) : (∑ i, x i • unitAt i) = x := by
  funext j
  simp [Finset.sum_apply, unitAt]

open scoped Classical in
theorem row_mem (r : Rows) (t : Point) (i : Fin 10) : row r t i ∈ shifted r t :=
  Submodule.subset_span (Set.mem_range_self i)

open scoped Classical in
theorem parent_mem (r : Rows) (i : Fin 11) : r i ∈ parent r :=
  Submodule.subset_span (Set.mem_range_self i)

open scoped Classical in
theorem shifted_extension (r : Rows) (h : r 0 = ones) (t : Point) :
    extension (shifted r t) = parent r := by
  have hone : ones ∈ parent r := h ▸ parent_mem r 0
  apply le_antisymm
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hone))
    rintro _ ⟨i,rfl⟩
    exact (parent r).add_mem (parent_mem _ _) ((parent r).smul_mem _ hone)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => rw [h]; exact ones_mem_extension _
    | succ j =>
      have a := le_extension _ (row_mem r t j)
      have b := (extension (shifted r t)).smul_mem (t j) (ones_mem_extension _)
      have e := (extension (shifted r t)).sub_mem a b
      rwa [row,add_sub_cancel_right] at e

open scoped Classical in
theorem shifted_complement (r : Rows) (hr : Good r) (t : Point) :
    IsComplement (parent r) (shifted r t) := by
  have e := shifted_extension r hr.1 t
  refine ⟨(disjoint_line_iff _).mpr ?_,e⟩
  intro h
  rw [extension_eq_self _ h] at e
  have k : Module.finrank B (shifted r t) ≤ Fintype.card (Fin 10) :=
    finrank_range_le_card (R := B) (row r t)
  rw [e, hr.2.2, Fintype.card_fin] at k
  omega

theorem shifted_spec (r : Rows) (hr : Good r) (t : Point) :
    Allowed (shifted r t) ∧ Module.finrank B (shifted r t) = 10 :=
  complement_spec _ hr.2.1 hr.2.2 _ (shifted_complement r hr t)

open scoped Classical in
theorem complement_parameter (r : Rows) (hr : Good r) (E : Space 32)
    (he : IsComplement (parent r) E) : ∃ t : Point, shifted r t = E := by
  have pick (i : Fin 10) : ∃ b : B, r i.succ + b • ones ∈ E :=
    (he.unique_scalar (parent_mem r i.succ)).exists
  choose t ht using pick
  refine ⟨t, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ht i
  · exact (shifted_spec r hr t).2.trans (complement_spec _ hr.2.1 hr.2.2 E he).2.symm

open scoped Classical in
theorem parameter_injective (r : Rows) (hr : Good r) : Function.Injective (shifted r) := by
  intro t u h
  funext i
  have ht : row r t i ∈ shifted r u := h ▸ row_mem r t i
  exact scalar_unique (shifted_complement r hr u).avoids (x := r i.succ) ht (row_mem r u i)

theorem row_value (r : Rows) (t : Point) (i : Fin 10) (j : Fin 32) :
    row r t i j = (column r j + t) i := by
  change r i.succ j + t i * 1 = r i.succ j + t i
  rw [mul_one]

open scoped Classical in
theorem linear_combination (r : Rows) (t : Point) (f : Point →ₗ[B] B) :
    (fun j => f (column r j + t)) ∈ shifted r t := by
  have e : (fun j => f (column r j + t)) = ∑ i, f (unitAt i) • row r t i := by
    funext j
    calc
      f (column r j + t) = f (∑ i, (column r j + t) i • unitAt i) := by rw [expand]
      _ = ∑ i, (column r j + t) i * f (unitAt i) := by rw [map_sum]; simp [smul_eq_mul]
      _ = _ := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, row_value, mul_comm]
  rw [e]
  exact (shifted r t).sum_mem (fun i _ => (shifted r t).smul_mem _ (row_mem r t i))

open scoped Classical in
/-- The linear part need not be certified invertible separately. The inclusion
of translated row spaces is an equality because both have dimension ten. -/
theorem affine_step (r : Rows) (hr : Good r) (p : Equiv.Perm (Fin 32))
    (L : Point →ₗ[B] Point) (b : Point)
    (h : ∀ j, column r (p j) = L (column r j) + b) (t : Point) :
    Equivalent (shifted r t) (shifted r (L t + b)) := by
  let F := shifted r (L t + b)
  let E := shifted r t
  have le : F ≤ E.comap (pull p).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change pull p (row r (L t + b) i) ∈ E
    let f : Point →ₗ[B] B := (LinearMap.proj i).comp L
    have e : pull p (row r (L t + b) i) = fun j => f (column r j + t) := by
      funext j
      change row r (L t + b) i (p j) = L (column r j + t) i
      rw [row_value, h, map_add]
      have cancel : b + b = 0 := by
        funext k
        exact (show ∀ a : B, a+a = 0 by decide) (b k)
      rw [add_add_add_comm, cancel, add_zero]
    rw [e]
    exact linear_combination r t f
  have sub := Submodule.map_le_iff_le_comap.mpr le
  have eq : F.map (pull p).toLinearMap = E := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    have ce : Equivalent F (F.map (pull p).toLinearMap) := ⟨p,mem_map_pull p F⟩
    exact ce.finrank.symm.trans ((shifted_spec r hr (L t + b)).2.trans (shifted_spec r hr t).2.symm)
  apply Equivalent.symm
  refine ⟨p, fun w => ?_⟩
  change w ∈ F ↔ pull p w ∈ E
  rw [← eq]
  exact mem_map_pull p F w

end
end LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
