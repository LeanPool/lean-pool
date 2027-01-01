/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Maximal

/-! # Openness of the parameterized endpoint map -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}


local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] {x : X} {U : Set X} {r a t : ℝ}
variable [FiniteDimensional ℝ P] {α : P} {u : X} {Q : Submodule ℝ X}
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T J
open VectorField
variable (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))

local notation "B" => (P × X) × X
variable {ψ : ((P × X) × X) → X} {s : ℝ}

omit [Fintype ι] in
theorem endpoint (g : ContDiffAt ℝ ∞ ψ ((α, x), u))
    (h : (mfderiv J J (fun w => ψ ((α, x), w)) u).IsInvertible) :
    𝓝 ((α,x),ψ ((α,x),u)) ≤ map (fun z : B => (z.1,ψ z)) (𝓝 ((α,x),u)) := by
  let z := ((α,x),u)
  let F : B → B := fun y => (y.1,ψ y)
  have f : ContDiffAt ℝ ∞ F z := contDiffAt_fst.prodMk g
  let L := fderiv ℝ ψ z
  have d : HasFDerivAt F ((ContinuousLinearMap.fst ℝ (P × X) X).prod L) z :=
    hasFDerivAt_fst.prodMk (g.differentiableAt (by simp)).hasFDerivAt
  have q : HasFDerivAt (fun w => ψ ((α,x),w)) (L.comp (ContinuousLinearMap.inr ℝ (P × X) X)) u :=
    (g.differentiableAt (by simp)).hasFDerivAt.comp (f:=fun w => ((α,x),w)) u
      ((hasFDerivAt_const (𝕜:=ℝ) (α,x) u).prodMk (hasFDerivAt_id _))
  rw [mfderiv_eq_fderiv, q.fderiv] at h
  have injectiveSlice : Function.Injective (L.comp (ContinuousLinearMap.inr ℝ (P × X) X)) :=
    h.injective
  let M := (ContinuousLinearMap.fst ℝ (P × X) X).prod L
  have j : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ e
    have a : v = 0 := congrArg Prod.fst e
    subst v
    have b : w = 0 := injectiveSlice (by rw [map_zero]; exact congrArg Prod.snd e)
    rw [b]
    rfl
  have i : Function.Bijective M := ⟨j,(LinearMap.injective_iff_surjective (f:=M.toLinearMap)).mp j⟩
  let R := (LinearEquiv.ofBijective M.toLinearMap i).toContinuousLinearEquiv
  let _ := FiniteDimensional.completeSpace ℝ (B)
  exact (f.hasStrictFDerivAt (show HasFDerivAt F (R : B →L[ℝ] B) z from d)
    (by simp)).map_nhds_eq_of_equiv.ge
end
end LiYau.Varying
