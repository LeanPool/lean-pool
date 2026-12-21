/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ControlLY
public import LeanPool.LiYau.Group.Power

/-! # The quantitative Lie group conclusions under geometric volume assumptions -/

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
variable {R c : ℝ} (A : ControlDistance V)
include A

omit A in
/-- The combined kernel, weak-solution, and smooth-solution Li–Yau estimates for the invariant
form. -/
def Estimates (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) : Prop :=
  KernelEstimate μ V a b δ ∧ WeakEstimate μ V a b δ ∧
    ∀ T : ℝ, ∀ u, Solution μ V (Ioo 0 T) univ u →
      (∀ r ∈ Ioo 0 T, ∀ x, 0 < u r x) →
      ∀ t ∈ Ioo 0 T, ∀ x, horizontalPair V (log ∘ u t) (log ∘ u t) x -
        δ * timeD (fun r => log ∘ u r) t x ≤ b + a/t

theorem ControlDistance.estimates (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (hR : 0 < R) :
    Estimates μ V (localGroupA hc) (localGroupA hc/R^2) (localGroupDelta hc) := by
  let : IsIsometricSMul X X := A.isometric
  have q := kernel_LY A.metric μ hc Dbl hR
  exact ⟨q,(A.weak_iff hc Dbl hR (localGroupA_pos hc)
    (div_nonneg (localGroupA_pos hc).le (sq_nonneg _))
    (zero_lt_one.trans_le (localGroupDelta_one hc))).mp q,
    fun _ _ s n _ i => s.strip_LY A.metric n hc Dbl hR i⟩

theorem ControlDistance.estimates_zero (hc : 1 ≤ c) (Dbl : ∀ r > 0, VolumeBound μ r c) :
    Estimates μ V (localGroupA hc) 0 (localGroupDelta hc) := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) A.metric
  obtain ⟨p,H,_⟩ := kernel_LY A.metric μ hc (Dbl 1 one_pos) one_pos
  have L : KernelEstimate μ V (localGroupA hc) 0 (localGroupDelta hc) := by
    refine ⟨p,H,(H.LY_all_scales _ _ m (localGroupA_pos hc)).mp ?_⟩
    exact fun r hr => H.group_local_LY _ (B.leftKernel H) m hc (Dbl r hr) hr
  refine ⟨L,(A.weak_iff hc (Dbl 1 one_pos) one_pos (localGroupA_pos hc) le_rfl
    (zero_lt_one.trans_le (localGroupDelta_one hc))).mp L,fun _ _ s n t i x => ?_⟩
  rw [zero_add]
  exact s.global_LY A.metric n hc Dbl i x

theorem ControlDistance.dimension {Q : ℕ} {T : X → X}
    (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ) :
    Estimates μ V (4 * dimensionC Q) 0 (dimensionDelta Q) := by
  let : IsIsometricSMul X X := A.isometric
  exact A.estimates_zero (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (fun r _ => dilation_doubling l v r)

theorem ControlDistance.small_volume {d : ℝ} (l : PowerVolume μ (𝓝[>] (0 : ℝ)) d) :
    ∃ a b δ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧ Estimates μ V a b δ := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) A.metric)
  obtain ⟨R,p,c,hc,Dbl⟩ := l.small
  exact ⟨_,_,_,localGroupA_pos hc,div_nonneg (localGroupA_pos hc).le (sq_nonneg _),
    localGroupDelta_one hc,A.estimates hc Dbl p⟩

theorem ControlDistance.power_volume {d D : ℝ} (l : PowerVolume μ (𝓝[>] (0 : ℝ)) d)
    (g : PowerVolume μ atTop D) :
    ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) A.metric)
  obtain ⟨R,p,c,hc,Dbl⟩ := l.small
  obtain ⟨C,q,w⟩ := g.large p hc Dbl
  exact ⟨_,_,localGroupA_pos q,localGroupDelta_one q,A.estimates_zero q w⟩

end Horizontal
end
end LiYau
