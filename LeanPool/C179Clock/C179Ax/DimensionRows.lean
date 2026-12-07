/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis

/-! # Dimension Rows

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.DimensionRows
open Finset Submodule Module
variable {k F ι J : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι] [Fintype J]
local notation "j" => algebraMap k F

/-- The ambient velocity need not be k-valued: if it annihilates n rows in k^r
and is nonzero, r≤n leaves a dependence already defined over k. -/
theorem row_relation_of_annihilator (ω : ι → J → k) (v : J → F)
    (hr : Fintype.card J ≤ Fintype.card ι) (moving : ∃ l, v l ≠ 0)
    (kill : ∀ i, ∑ l, v l * j (ω i l) = 0) :
    ∃ a : ι → k, (∃ i,a i≠0) ∧ ∀ m,∑ i,a i*ω i m=0 := by
  classical
  let L : (J → k) →ₗ[k] F := {
    toFun := fun w => ∑ l, v l*j (w l)
    map_add' := fun x y => by simp [mul_add,sum_add_distrib]
    map_smul' := fun t x => by
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def,mul_sum]
      apply sum_congr rfl; intro l _
      ring }
  have notInd : ¬ LinearIndependent k ω := by
    intro hi
    let S := span k (Set.range ω)
    have Sdim : finrank k S=Fintype.card ι := finrank_span_eq_card hi
    have top : S=⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le S) (by
      rw [Sdim,Module.finrank_pi]
      exact hr))
    have ker : S ≤ LinearMap.ker L := span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact kill i)
    obtain ⟨l,hl⟩ := moving
    let e : J→k := Pi.single l 1
    have h := ker (show e∈S by rw [top]; trivial)
    change ∑ t,v t*j (e t)=0 at h
    exact hl (by simpa [e,Pi.single_apply,apply_ite] using h)
  obtain ⟨a,h,i,hi⟩ := Fintype.not_linearIndependent_iff.mp notInd
  exact ⟨a,⟨i,hi⟩,fun m => by simpa [Finset.sum_apply,Pi.smul_apply] using congrFun h m⟩

end C179Ax.DimensionRows
