/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedNatural

/-! # Full bracket rank of the lifted system at the identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}
variable {β : Type*} [Fintype β] {w : β → Word ι}
local notation "P" => (β → ℝ)
local notation "J" => 𝓘(ℝ,β → ℝ)

namespace BasisWords
variable (b : BasisWords V w)
include b
variable (d : DegreeOne V (Homeomorph.refl (κ → ℝ)) (anisotropic σ))
include d
variable (j : ∀ i, 0 < σ i)
include j


omit b [Fintype ι] in
theorem origin (w : β → Word ι) (y : Z) (t : ℝ) :
    endpoint V w σ y t 0 = y := by
  ext i
  rw [endpoint,solve_step (field_triangular d j w 0)]
  simp

omit j [Fintype ι] in
theorem identity (h : P) : b.change 0 h 1 = h := by
  apply sub_eq_zero.mp
  change b.rest 0 h = 0
  ext i
  rw [b.rest_apply d]
  simp [twist]

omit [Fintype ι] in
theorem model_word (u : Word ι) :
    field V w (coordinateWord b.model u 0) = coordinateWord V u := by
  ext1 y
  have g := related_word (b.projection d j y) u 0
  rw [b.formula d j,b.identity d,origin d j] at g
  exact g

omit [Fintype ι] in
theorem model_basis (i : β) :
    coordinateWord b.model (w i) 0 = Pi.basisFun ℝ β i := by
  classical
  apply b.injective
  rw [b.model_word d j]
  simp [field,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply]

omit [Fintype ι] in
theorem rank : BracketRank b.model 0 := by
  apply bracketRank_iff.mpr
  change Submodule.span ℝ (range (fun u => coordinateWord b.model u 0)) = ⊤
  apply top_unique
  rw [← (Pi.basisFun ℝ β).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← b.model_basis d j]
  exact Submodule.subset_span (mem_range_self (w i))

end BasisWords

end Graded

end
end LiYau.VectorForm
