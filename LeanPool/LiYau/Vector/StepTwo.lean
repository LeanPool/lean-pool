/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.CDKernel

/-! # Step two and transverse symmetries -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] [Fintype α] {V : ι → Field I X} {Z : α → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
local notation "Y" => horizontal
variable [FiniteDimensional ℝ E]
namespace Bochner

/-- The pairwise Lie brackets of the horizontal fields. -/
def brackets (V : ι → Field I X) (p : ι × ι) := lie (V p.1) (V p.2)

/-- The horizontal fields and their pairwise brackets span the tangent space at `x`. -/
def StepTwo (V : ι → Field I X) (x : X) :=
  FullRank (Sum.elim V (brackets V)) x

/-- Each auxiliary field commutes with the entire corrected operator. -/
def Symmetries (V : ι → Field I X) (A : ι → X → ℝ) (Z : α → Field I X) :=
  ∀ k, ∀ f : X → ℝ, CMDiff ∞ f → Y (Z k) (laplace V A f) = laplace V A (Y (Z k) f)

/-- The sum of horizontal energies of the derivatives along the auxiliary fields. -/
def mixed (V : ι → Field I X) (Z : α → Field I X) (f : X → ℝ) (x : X) :=
  ∑ k, horizontalPair V (Y (Z k) f) (Y (Z k) f) x

omit [FiniteDimensional ℝ E] in
theorem mixed_nonneg (V : ι → Field I X) (Z : α → Field I X) (f : X → ℝ) (x : X) :
    0 ≤ mixed V Z f x :=
  Finset.sum_nonneg fun _ _ => pair_pos _ _ _

omit [FiniteDimensional ℝ E] in
theorem combined (V : ι → Field I X) (Z : α → Field I X) (f : X → ℝ) (x : X) :
    horizontalPair (Sum.elim V Z) f f x =
      horizontalPair V f f x + horizontalPair Z f f x := by
  simp [horizontalPair,Fintype.sum_sum_type]

omit [Fintype ι] in
theorem StepTwo.bracket (b : StepTwo V x) : BracketRank V x := by
  apply bracketRank_iff.mpr
  apply top_unique
  rw [← show Submodule.span ℝ (range (fun i => (Sum.elim V (brackets V) i).val x)) = ⊤ from b]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact ⟨.leaf i,rfl⟩
  | inr p => exact ⟨.bracket (.leaf p.1) (.leaf p.2),rfl⟩

end Bochner
end
end LiYau.VectorForm
