/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.MixedAbsorb
public import LeanPool.LiYau.Vector.StepVertical

/-! # Generalized curvature-dimension from step two and transverse symmetries -/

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
variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  [CompactSpace X] (s : SmoothDensity I μ ν) (b : ∀ x, StepTwo V x)
include s b
variable (z : ∀ x, FullRank (Sum.elim V Z) x)
include z

theorem step_cd (a : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (r : Symmetries V A Z) :
    let D := (squares V).calculus s (squares Z)
    D.Commutes ∧ ∃ R ρ κ : ℝ, 0 < ρ ∧ 0 ≤ κ ∧ D.CD R ρ κ (8 * (Fintype.card ι + 1 : ℝ)) := by
  intro D
  have v := fun i => (a i).1
  constructor
  · intro f c
    change (squares V).pair f ((squares Z).pair f f) = (squares Z).pair f ((squares V).pair f f)
    simp only [squares_pair]
    exact r.pair v c
  obtain ⟨R,K,h,u⟩ := mixed_bound s b z v
  obtain ⟨B,l⟩ := trace_bound V v
  obtain ⟨C,p,w⟩ := vertical_control s b Z
  refine ⟨R+B/4+1/4,1/(4*C),K,by positivity,h,?_⟩
  intro f c x t j
  have d (W : ι → Field I X) : CMDiff ∞ (horizontalPair W f f) :=
    ContMDiff.sum fun i _ => (smooth _ c).mul (smooth _ c)
  have e : CMDiff ∞ (horizontalPair Z f f) :=
    ContMDiff.sum fun i _ => (smooth _ c).mul (smooth _ c)
  simp only [D,Curvature.Calculus.iter,DiffusionSymbol.calculus,squares_pair,
    squares_operator s c a,squares_operator s (d V) a,squares_operator s e a,r.vertical c]
  have m : laplace V A f x ^ 2 / (8 * (Fintype.card ι + 1 : ℝ)) ≤
      (hessian V f x + B * horizontalPair V f f x)/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [l f x]
  have n : 1/(4*C) * horizontalPair Z f f x ≤
      (horizontalPair V f f x + hessian V f x)/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [w x f c]
  linarith [u f c x t j]

end Bochner
end
end LiYau.VectorForm
