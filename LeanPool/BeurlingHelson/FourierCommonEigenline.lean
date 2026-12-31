/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Common eigenlines of commuting endomorphisms -/

@[expose] public section
namespace FourierBank
noncomputable section
open Module Module.End
namespace FourierCommonEigenline
variable {I V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem common_eigenline_in_invariant (T : I → End ℂ V)
    (hcomm : ∀ i j, Commute (T i) (T j))
    (P : Submodule ℂ V) (hP : P ≠ ⊥)
    (hinv : ∀ i x, x ∈ P → T i x ∈ P) :
    ∃ v∈P,v≠0 ∧ ∀ i,∃ a:ℂ,T i v=a•v := by
  classical
  let Good (n : ℕ) : Prop := ∃ Q : Submodule ℂ V,Q≤P ∧ Q≠⊥ ∧
    (∀ i x,x∈Q→T i x∈Q) ∧ finrank ℂ Q=n
  have hgood : ∃ n,Good n := ⟨finrank ℂ P,P,le_rfl,hP,hinv,rfl⟩
  obtain ⟨Q,hQP,hQ,hQi,hQdim⟩:=Nat.find_spec hgood
  let : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hQ
  obtain ⟨v,hv,hv0⟩:=Q.exists_mem_ne_zero_of_ne_bot hQ
  refine ⟨v,hQP hv,hv0,?_⟩
  intro i
  let Ti : End ℂ Q := (T i).restrict (hQi i)
  obtain ⟨a,ha⟩:=Ti.exists_eigenvalue
  obtain ⟨z,hz⟩:=ha.exists_hasEigenvector
  let R : Submodule ℂ V := Q ⊓ (T i).eigenspace a
  have hR : R≠⊥ := by
    apply (Submodule.ne_bot_iff R).mpr
    refine ⟨z.val,⟨z.property,?_⟩,?_⟩
    · apply mem_eigenspace_iff.mpr
      exact congrArg Subtype.val (mem_eigenspace_iff.mp hz.1)
    · intro h
      apply hz.2
      exact Subtype.ext h
  have hRi (j : I) (x : V) (hx:x∈R) : T j x∈R := by
    refine ⟨hQi j x hx.1,mem_eigenspace_iff.mpr ?_⟩
    have H := congrArg (fun f:End ℂ V=>f x) (hcomm i j).eq
    change T i (T j x)=T j (T i x) at H
    rw [H,mem_eigenspace_iff.mp hx.2,map_smul]
  have hRQ : R≤Q:=inf_le_left
  have hd : finrank ℂ Q≤finrank ℂ R := by
    rw [hQdim]
    exact Nat.find_min' hgood ⟨R,hRQ.trans hQP,hR,hRi,rfl⟩
  have heq : R=Q := Submodule.eq_of_le_of_finrank_le hRQ hd
  have hmem : v∈R := heq.symm ▸ hv
  exact ⟨a,mem_eigenspace_iff.mp hmem.2⟩
section Isometry
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
open scoped InnerProductSpace
/-- A commuting family of complex-linear isometries has a common eigenvector
moved by any specified member that is not the identity. No simultaneous
triangularization or spectral decomposition is assumed. -/
theorem common_eigenline_moved
    (U : I → W →ₗᵢ[ℂ] W)
    (hcomm : ∀ i j, Commute (U i).toLinearMap (U j).toLinearMap)
    (a : I) (hmoved : ∃ z, U a z ≠ z) :
    ∃ v:W,v≠0 ∧ U a v≠v ∧ ∀ i,∃ α:ℂ,U i v=α•v := by
  let T : I→End ℂ W := fun i=>(U i).toLinearMap
  let S : End ℂ W := T a-1
  let P := S.range
  have hP : P≠⊥ := by
    obtain ⟨z,hz⟩:=hmoved
    apply (Submodule.ne_bot_iff P).mpr
    refine ⟨S z,⟨z,rfl⟩,?_⟩
    change U a z-z≠0
    exact sub_ne_zero.mpr hz
  have hInv (i:I) (y:W) (hy:y∈P) : T i y∈P := by
    obtain ⟨z,rfl⟩:=hy
    refine ⟨T i z,?_⟩
    have H:=congrArg (fun f:End ℂ W=>f z) (hcomm a i).eq
    change T a (T i z)=T i (T a z) at H
    change T a (T i z)-T i z=T i (T a z-z)
    rw [H,map_sub]
  obtain ⟨v,hv,hv0,he⟩:=common_eigenline_in_invariant T hcomm P hP hInv
  refine ⟨v,hv0,?_,he⟩
  intro Hfix
  obtain ⟨z,hz⟩:=hv
  change U a z-z=v at hz
  have hin : ⟪v,v⟫_ℂ=0 := by
    calc
      ⟪v,v⟫_ℂ=⟪U a z-z,v⟫_ℂ := by rw [hz]
      _=⟪U a z,v⟫_ℂ-⟪z,v⟫_ℂ := inner_sub_left _ _ _
      _=0 := by
        have H := LinearIsometry.inner_map_map (U a) z v
        rw [Hfix] at H
        rw [H,sub_self]
  exact hv0 (inner_self_eq_zero.mp hin)
end Isometry
end FourierCommonEigenline

end
end FourierBank
