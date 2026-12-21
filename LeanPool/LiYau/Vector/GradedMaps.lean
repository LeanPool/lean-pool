/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedRank

/-! # Scaled projections from the same lifted system at every center -/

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


omit [Fintype ι] in
theorem maps (y : Z) (a : ℝ) (p : 0 < a) :
    ∃ φ : P → Z, ScaledMap b.model V φ a ∧ φ 0 = y := by
  let G := anisotropic (degrees w) a p
  let H := endpoint V w σ y 1
  have g : Scales b.model G a := b.scales d a p
  have k : ScaledMap b.model V H 1 := b.projection d j y
  refine ⟨H ∘ G,⟨k.smooth.comp g.smooth,?_⟩,by simp [H,origin d j]⟩
  intro i x
  rw [mfderiv_comp _ ((k.smooth _).mdifferentiableAt (by simp))
    ((g.smooth _).mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,g.push,
    map_smul,k.push,one_smul]
  rfl

omit d j [Fintype ι] [Fintype β] in
theorem nonempty [Finite β] [Nonempty κ] (r : BracketRank V 0) : Nonempty β := by
  let _ := Fintype.ofFinite β
  by_contra! h
  have e (u : Word ι) : coordinateWord V u = 0 := by
    rw [← b.recover u]
    simp [field,Fintype.linearCombination_apply]
  have g : Submodule.span ℝ (range (fun u => coordinateWord V u 0)) = ⊤ :=
    bracketRank_iff.mp r
  have l : (⊤ : Submodule ℝ Z) ≤ ⊥ := by
    rw [← g]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    dsimp only
    rw [e]
    exact Submodule.zero_mem _
  exact top_ne_bot (le_antisymm l bot_le)

end BasisWords

end Graded

end
end LiYau.VectorForm
