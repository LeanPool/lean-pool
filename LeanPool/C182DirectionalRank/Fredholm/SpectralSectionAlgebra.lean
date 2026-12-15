/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Basic

/-! Exact mixed finite-section expansion for a signed diagonal spectral defect.
The two finite truncations live in different, unrelated bases. -/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped BigOperators ComplexConjugate Matrix
namespace C182Fredholm
variable {I J R : Type*}

theorem det_one_add_principal [Fintype J] [DecidableEq J] [CommRing R]
    (M : Matrix J J R) :
    (1 + M).det = ∑ t : Finset J, (M.submatrix (Subtype.val : t → J) Subtype.val).det := by
  classical
  let D := (Matrix.detRowAlternating : (J → R) [⋀^J]→ₗ[R] R)
  rw [add_comm]
  change D ((fun i => M i) + (fun i => (1 : Matrix J J R) i)) = _
  rw [D.map_add_univ]
  exact sum_congr rfl fun t _ => Matrix.det_piecewise_one_eq_submatrix_det M t

theorem sum_subsets_subtype [AddCommMonoid R] (F : Finset I) (f : Finset I → R) :
    (∑ t : Finset F, f (t.map (Function.Embedding.subtype _))) = ∑ t ∈ F.powerset, f t := by
  classical
  refine sum_bij (fun t _ => t.map (Function.Embedding.subtype _)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t _
    apply mem_powerset.mpr
    rintro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.prop
  · intro t _ t' _ he
    exact map_injective _ he
  · intro t ht
    exact ⟨t.subtype (· ∈ F), mem_univ _, subtype_map_of_mem (fun _ h => mem_powerset.mp ht h)⟩

/-- The Gram entry of columns `i` and `k` of the finite observation array. -/
def projEntry [Fintype J] (a : J → I → ℂ) (i k : I) : ℂ :=
  ∑ j, conj (a j i) * a j k

/-- The principal Gram minor on the selected column set `t`. -/
def projMinor [Fintype J] [DecidableEq I] (a : J → I → ℂ) (t : Finset I) :=
  (Matrix.of fun i k : t => projEntry a i.val k.val).det

/-- The observation-space defect matrix formed by summing weights `d i` over `F`. -/
def truncatedDefect (a : J → I → ℂ) (d : I → ℂ) (F : Finset I) : Matrix J J ℂ :=
  Matrix.of fun j k => ∑ i ∈ F, a j i * d i * conj (a k i)

theorem truncated_section_det [Fintype J] [DecidableEq J] [DecidableEq I]
    (a : J → I → ℂ) (d : I → ℂ) (F : Finset I) :
    (1 + truncatedDefect a d F).det =
      ∑ t ∈ F.powerset, (∏ i ∈ t, d i) * projMinor a t := by
  classical
  let A : Matrix J F ℂ := Matrix.of fun j i => a j i.val
  let C : Matrix F J ℂ := Matrix.of fun i k => d i.val * conj (a k i.val)
  have hAC : truncatedDefect a d F = A * C := by
    ext j k
    change (∑ i ∈ F, a j i * d i * conj (a k i)) = ∑ i : F, a j i.val * (d i.val * conj (a k i.val))
    rw [Finset.sum_coe_sort F (fun i => a j i * (d i * conj (a k i)))]
    simp only [mul_assoc]
  have hCA (i k : F) : (C * A) i k = d i.val * projEntry a i.val k.val := by
    simp [C,A, Matrix.mul_apply, projEntry, Finset.mul_sum, mul_assoc]
  rw [hAC, Matrix.det_one_add_mul_comm, det_one_add_principal, ← sum_subsets_subtype]
  refine sum_congr rfl fun t _ => ?_
  let emb : F ↪ I := Function.Embedding.subtype _
  let e := t.equivMap emb
  have reidx : (Matrix.of fun i k : t => projEntry a i.val.val k.val.val).det = projMinor a (t.map
      emb) := by
    exact Matrix.det_submatrix_equiv_self e (Matrix.of fun i k : t.map emb => projEntry a i.val
        k.val)
  calc
    _ = (∏ i : t, d i.val.val) * (Matrix.of fun i k : t => projEntry a i.val.val
        k.val.val).det := by
      rw [← Matrix.det_mul_column]
      congr 1
      ext i k
      exact hCA i.val k.val
    _ = _ := by
      rw [reidx, Finset.prod_map, Finset.prod_coe_sort t (fun i : F => d i.val)]
      rfl

end C182Fredholm
