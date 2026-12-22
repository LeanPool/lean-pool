/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.StepBracket

/-! # Full bracket rank on the zero-radius fiber -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ}

open Bochner
variable [Fintype ι]
local notation "H" => (ι → ℝ)
local notation "D" => (ι → ℝ) × E
local notation "K" => 𝓘(ℝ,(ι → ℝ) × E)

variable [FiniteDimensional ℝ E]

theorem limit_rank (b : StepTwo V x) :
    BracketRank (liftFields V (x,0)) 0 := by
  classical
  let S := Submodule.span ℝ (range (fun w => coordinateWord (liftFields V (x,0)) w 0))
  let R : E →ₗ[ℝ] (D) := LinearMap.inr ℝ (H) E
  have a : ⊤ ≤ S.comap R := by
    let family (i : ι ⊕ (ι × ι)) : E := (Sum.elim V (brackets V) i).val x
    have m : Submodule.span ℝ (range family) = (⊤ : Submodule ℝ E) := b
    refine (le_of_eq m.symm).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    rcases i with j|⟨j,k⟩
    · have h : coordinateWord (liftFields V (x,0)) (.leaf (.inr j)) 0 =
          -(R (coordinateWord V (.leaf j) x)) := by
        change ((0:ℝ) • (Pi.single j 1 : ι → ℝ),-coordinateWord V (.leaf j) x) =
          -((0:H),coordinateWord V (.leaf j) x)
        simp
      exact S.neg_mem_iff.mp (Submodule.subset_span ⟨_,h⟩)
    exact Submodule.subset_span ⟨_,limit_bracket V x j k⟩
  have e (i : ι) : ((Pi.single i 1 : ι → ℝ),(0:E)) ∈ S := by
    refine Submodule.subset_span ⟨.leaf (.inl i),?_⟩
    simp only [at_zero,map_zero]
  apply bracketRank_iff.mpr
  change S = ⊤
  apply top_unique
  rintro ⟨z,t⟩ _
  have g : (0,t) ∈ S := a (show t ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)
  have f : (z,(0:E)) ∈ S := by
    have j := S.sum_mem (t:=Finset.univ) (fun i _ => S.smul_mem (z i) (e i))
    convert j using 1
    ext i
    · simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    simp [Prod.snd_sum]
  simpa using S.add_mem f g
end
end LiYau.Varying
