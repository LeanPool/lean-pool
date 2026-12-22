/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Strip
public import LeanPool.LiYau.Lie.ControlMetric
public import LeanPool.LiYau.Lie.Gradient
public import LeanPool.LiYau.Form.WeakIffLY
public import LeanPool.LiYau.Form.EntropyRate

/-! # Li–Yau for the subunit metric, including entropy and doubling converses -/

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
/-- Existence of a heat kernel with the stated Li–Yau constants. -/
def KernelEstimate (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) : Prop :=
  ∃ p, (dirichlet μ V).Kernel p ∧
    (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p a b δ

omit A in
/-- The corresponding intrinsic Li–Yau estimate for weak solutions. -/
def WeakEstimate (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) : Prop :=
  (dirichlet μ V).WeakLY ((identify μ V).dominant (dirichlet μ V)) a b δ

variable {a b δ : ℝ}

theorem ControlDistance.weak_iff (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ) :
    KernelEstimate μ V a b δ ↔ WeakEstimate μ V a b δ := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) A.metric
  constructor
  · rintro ⟨p,K,L⟩
    exact (K.weak_LY_iff _ m ha hb hd).mp L
  intro q
  obtain ⟨p,K,_⟩ := kernel_LY A.metric μ hc Dbl hR
  exact ⟨p,K,K.of_weak_LY _ q⟩

theorem ControlDistance.entropy (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ)
    (L : KernelEstimate μ V a b δ) :
    0 ≤ entropyRate μ 1 ∧ (entropyRate μ 1)^2 ≤ b := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  obtain ⟨p,K,l⟩ := L
  exact K.entropy_sq _ _ ((identify μ V).intrinsic (dirichlet μ V) A.metric) ha hb hd l 1

theorem ControlDistance.polynomial (ha : 0 < a) (hd : 0 < δ) (L : KernelEstimate μ V a 0 δ) :
    PolynomialGrowth μ 1 := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  obtain ⟨p,K,l⟩ := L
  exact K.polynomial _ _ ((identify μ V).intrinsic (dirichlet μ V) A.metric) ha hd l 1

theorem ControlDistance.doubling_iff (μ : Measure X) [μ.IsHaarMeasure] :
    (∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) ↔
      ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ KernelEstimate μ V a 0 δ := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) A.metric
  constructor
  · rintro ⟨c,hc,Dbl⟩
    obtain ⟨p,K,_⟩ := kernel_LY A.metric μ hc (Dbl 1 one_pos) one_pos
    exact ⟨_,_,groupA_pos hc,groupDelta_one hc,p,K,K.group_LY _ (B.leftKernel K) m hc Dbl⟩
  rintro ⟨a,δ,ha,hd,p,K,L⟩
  let C := vg a δ (thetaA a) 2 (2 * √a)
  refine ⟨max 1 C,le_max_left _ _,fun r hr x s hs j => ?_⟩
  have l := (K.LY_all_scales _ _ m ha).mpr L r hr
  exact ((K.LY_to_doubling_wbe _ _ m ha (zero_lt_one.trans_le hd) hr l).1 x s hs j).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) _)

end Horizontal
end
end LiYau
