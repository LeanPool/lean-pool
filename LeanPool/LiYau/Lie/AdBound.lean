/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdTravel
public import LeanPool.LiYau.Lie.GroupGrowth

/-! # Polynomial growth bounds the full adjoint action in the control metric -/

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
namespace Horizontal
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
local notation "T" => tangentSpaceCastModel I (1:X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem ControlDistance.polynomial_ad (A : ControlDistance V) (p : PolynomialGrowth μ 1) :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ x : X, ‖Ad I x‖ ≤ C * (1 + dist x 1)^d := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) A.metric)
  obtain ⟨C,d,hC,hd,h⟩ := polynomial_quotient I p
  obtain ⟨B,hB,b⟩ := ad_speed V
  let L := B * (C * (2:ℝ)^d)^2
  have lp : 0 < L := by unfold L; positivity
  refine ⟨‖Ad I (1:X)‖ + L,d+d+1,by positivity,by positivity,fun x => ?_⟩
  let r := 1 + dist x 1
  have u : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have rp : 0 < r := zero_lt_one.trans_le u
  have q : ∃ t, Travel V 1 x t ∧ t < r := by
    by_contra! a
    have e : r ≤ dist 1 x := (A _ _).2 (fun t m => a t m)
    rw [dist_comm] at e
    unfold r at e
    linarith
  obtain ⟨t,j,k⟩ := q
  let M := B * (C * (2*r)^d)^2
  have m : 0 ≤ M := by unfold M; positivity
  have z : ‖Ad I x‖ ≤ ‖Ad I (1:X)‖ + M*r := by
    refine (j.ad_norm (R:=r) A m ?_ (by simpa using k.le)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left k.le m))
    intro y hy a ha
    have w : ‖(adjointDerivative I X).comp (Ad I y)‖ ≤ C * (2*r)^d :=
      (h y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith) hd) hC.le)
    exact (b y a ha).trans (mul_le_mul_of_nonneg_left (by gcongr) hB.le)
  have e : M*r = L*r^(d+d+1) := by
    unfold L M
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.rpow_add (by positivity : 0 < r),Real.rpow_add (by positivity : 0 < r),Real.rpow_one]
    ring
  rw [e] at z
  rw [add_mul]
  exact z.trans (add_le_add (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_rpow u (by positivity))) le_rfl)

theorem Hormander.polynomial_ad [PreconnectedSpace X] (h : Hormander V) (μ : Measure X)
    [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 →
      ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ x : X, ‖Ad I x‖ ≤ C * (1 + dist x 1)^d := by
  have a := h.generates.control
  intro
  have b : ControlDistance V := a
  exact b.polynomial_ad

end Horizontal
end
end LiYau
