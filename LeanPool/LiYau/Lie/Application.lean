/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Solutions
public import LeanPool.LiYau.Group.Complete
public import LeanPool.LiYau.Lie.Intrinsic
public import LeanPool.LiYau.Lie.Endpoint

/-! # Pointwise Li–Yau from the differential equation and horizontal geometry -/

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
variable [IsIsometricSMul X X] {R c : ℝ} (A : HorizontalMetric V)
include A

theorem kernel_LY (μ : Measure X) [μ.IsHaarMeasure] (hc : 1 ≤ c)
    (Dbl : VolumeBound μ R c) (hR : 0 < R) :
    ∃ p, (dirichlet μ V).Kernel p ∧
      (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p
        (localGroupA hc) (localGroupA hc/R^2) (localGroupDelta hc) := by
  let : CompleteSpace X := complete_left X
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) A
  have Z := B.left (h:=dirichlet μ V)
  exact ⟨_,Z.isKernel _ m hc Dbl hR,Z.kernel_LY _ m hc Dbl hR⟩

theorem Solution.local_LY (s : Solution μ V J U u) (o : IsOpen J) (p : IsOpen U)
    (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (hR : 0 < R)
    (k : cyl t x R ⊆ J ×ˢ U) (n : ∀ z ∈ cyl t x R, 0 < u z.1 z.2) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      localGroupDelta hc * timeD (fun r => log ∘ u r) t x ≤ localGroupA hc / 4 / R^2 := by
  let : CompleteSpace X := complete_left X
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) A
  obtain ⟨_,H,_⟩ := kernel_LY A μ hc Dbl hR
  have j : (t,x) ∈ cyl t x R :=
    ⟨right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)),mem_closedBall_self hR.le⟩
  have e := k j
  have y := B.local_LY _ H m hc Dbl hR (s.localSol o p k) n
    (Filter.Eventually.mono (p.mem_nhds e.2) fun _ i => slice (s.1 t e.1 _ i))
  have b : timeD (fun r => log ∘ u r) t x = timeD u t x / u t x :=
    ((timeD_has (s.1 t e.1 x e.2)).log (n _ j).ne').deriv
  rw [b,localGroupA,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact y

theorem Solution.dimension_LY (s : Solution μ V J U u) (o : IsOpen J) (p : IsOpen U)
    {Q : ℕ} {T : X → X} (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ) (hR : 0 < R)
    (k : cyl t x R ⊆ J ×ˢ U) (n : ∀ z ∈ cyl t x R, 0 < u z.1 z.2) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta Q * timeD (fun r => log ∘ u r) t x ≤ dimensionC Q / R^2 := by
  have y := s.local_LY A o p (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (dilation_doubling l v R)
    hR k n
  rw [localGroupA,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at y
  exact y

end Horizontal
end
end LiYau
