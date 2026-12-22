/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Differential
public import LeanPool.LiYau.Group.CoreShift
public import LeanPool.LiYau.Group.Symmetry

/-! # Closure of the horizontal energy on compactly supported smooth functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}

/-- The defining conditions on the smooth core of the closed horizontal form. -/
structure HorizontalForm (D : FormData μ F) (V : ι → GroupLieAlgebra I X) : Prop where
  mem : ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → ∃ a, ⇑(D.j a) =ᵐ[μ] f
  dense : Dense {a : F | ∃ f : X → ℝ, CMDiff ∞ f ∧ HasCompactSupport f ∧ ⇑(D.j a) =ᵐ[μ] f}
  energy : ∀ {f g : X → ℝ} {a b : F}, CMDiff ∞ f → HasCompactSupport f →
    CMDiff ∞ g → HasCompactSupport g → ⇑(D.j a) =ᵐ[μ] f → ⇑(D.j b) =ᵐ[μ] g →
    D.energy a b = ∫ x, horizontalPair V f g x ∂μ

namespace HorizontalForm
variable (B : HorizontalForm D V) [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
include B

include h in
theorem left : LeftForm D := by
  apply leftForm_of_dense (h:=h) B.dense
  rintro z a ⟨f,c,k,e⟩
  have i : CMDiff ∞ (f ∘ (z * ·)) := c.comp contMDiff_mul_left
  have j : HasCompactSupport (f ∘ (z * ·)) := k.comp_homeomorph (Homeomorph.mulLeft z)
  obtain ⟨b,r⟩ := B.mem _ i j
  refine ⟨b,Lp.ext (r.trans ?_),le_of_eq ?_⟩
  · exact ((leftL2_rep z _).trans
      ((measurePreserving_mul_left μ z).quasiMeasurePreserving.ae e)).symm
  rw [B.energy i j i j r r,B.energy c k c k e e,← integral_mul_left_eq_self
    (horizontalPair V f f) z]
  apply integral_congr_ae
  filter_upwards with x
  simp only [horizontalPair,horizontal_shift _ c]

theorem leftKernel [μ.IsOpenPosMeasure] (K : h.Kernel p) : LeftKernel p :=
  K.left_iff.mpr (B.left (h:=h))

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
