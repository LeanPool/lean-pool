/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CarnotGroup

/-! # Carnot Li–Yau and H.-Q. Li estimates with constants depending only on homogeneous dimension -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

namespace Stratification
variable {s : ℕ} (G : Stratification V s) [SimplyConnectedSpace X]
include G


omit [MeasurableSpace X] [BorelSpace X] in
theorem local_cylinder (o : IsOpen J) (p : IsOpen U)
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (d : ∀ s ∈ J, ∀ y ∈ U, timeD u s y =
      ∑ i, horizontal (V i) (horizontal (V i) (u s)) y)
    {R : ℝ} (hR : 0 < R) (k : (Icc (t - R ^ 2) t ×ˢ {y | duration V y x
      ≤ R}) ⊆ J ×ˢ U) (n : ∀ z ∈ (Icc (t - R ^ 2) t ×ˢ {y | duration V y x ≤ R}), 0 < u z.1 z.2) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta G.dimension * timeD (fun r => log ∘ u r) t x ≤
      dimensionC G.dimension / R^2 := by
  obtain ⟨D,e⟩ := G.grading
  rw [← e]
  exact D.generated_local G.hormander.generates o p c d hR k n

theorem estimates (μ : Measure X) [μ.IsHaarMeasure] :
    let Q := G.dimension
    let : MetricSpace X := G.hormander.generates.metric
    Estimates μ V (4 * dimensionC Q) 0 (dimensionDelta Q) := by
  obtain ⟨D,e⟩ := G.grading
  rw [← e]
  exact D.generated_kernel G.hormander.generates μ

theorem gradient (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := G.hormander.generates.metric
    Hormander.GradientEstimate μ V (fun _ => homogeneousCost G.dimension) := by
  have b := G.hormander.generates.control
  obtain ⟨D,e⟩ := G.grading
  have k := D.first
  have j := D.smooth
  have l := D.inverse
  let T := D.T
  have v := D.volume μ
  rw [e] at v
  intro
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  have k' : Scales V T.toMulEquiv 2 := k
  have z (x : X) : dist (T x) 1 = 2*dist x 1 := by
    have g : dist (T x) (T 1) = 2 * dist x 1 :=
      k'.distance j l (by norm_num) a.metric x 1
    rwa [map_one] at g
  have d := dilation_doubling z v
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) a.metric
  have q : (1:ℝ) ≤ 2^G.dimension := one_le_pow₀ (by norm_num)
  obtain ⟨p,H,s⟩ := global_gradient a.metric μ q (fun r _ => d r)
  refine ⟨p,H,s,?_⟩
  rintro t i f ⟨v,u⟩
  exact H.group_gradient _ (B.leftKernel H) m q (fun r _ => d r) i u

end Stratification
end Horizontal
end
end LiYau
