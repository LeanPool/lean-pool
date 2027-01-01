/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import LeanPool.LiYau.Vector.Distribution
public import LeanPool.LiYau.Vector.Bump

/-! # Local adjoint coefficients agree on overlaps -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable {A B : X → ℝ} {U W : Set X}

/-- The local formal-adjoint relation on smooth tests supported in an open set. -/
structure AdjointOn (μ : Measure X) (v : Field I X) (U : Set X) (A : X → ℝ) : Prop where
  smooth : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ,ℝ) ∞ A x
  parts : ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    (∫ x, horizontal v f x ∂μ) = ∫ x, A x * f x ∂μ

omit [BorelSpace X] in
theorem AdjointOn.continuous (h : AdjointOn μ v U A) : ContinuousOn A U :=
  fun _ hx => (h.smooth _ hx).continuousAt.continuousWithinAt

variable [IsLocallyFiniteMeasure μ]

theorem AdjointOn.integrable (h : AdjointOn μ v U A)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) (s : tsupport f ⊆ U) :
    Integrable (fun x => A x * f x) μ := by
  have C : Continuous (A * f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases j : x ∈ tsupport f
    · exact (h.smooth _ (s j)).continuousAt.mul (c x).continuousAt
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp j] with y hy
    simp [hy]
  exact C.integrable_of_hasCompactSupport k.mul_left

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem AdjointOn.overlap [μ.IsOpenPosMeasure] (h : AdjointOn μ v U A)
    (j : AdjointOn μ v W B) (o : IsOpen U) (l : IsOpen W) : EqOn A B (U ∩ W) := by
  have C := h.continuous.mono (inter_subset_left (s:=U) (t:=W))
  have D := j.continuous.mono (inter_subset_right (s:=U) (t:=W))
  have p := o.inter l
  have r : ∀ᵐ x ∂μ, x ∈ U ∩ W → (A-B) x = 0 := by
    apply p.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((C.sub D).locallyIntegrableOn p.measurableSet)
    intro f c k s
    have a := s.trans inter_subset_left
    have b := s.trans inter_subset_right
    simp only [smul_eq_mul,Pi.sub_apply]
    simp_rw [mul_comm (f _),sub_mul]
    rw [integral_sub (h.integrable c k a) (j.integrable c k b),
      ← h.parts f c k a,← j.parts f c k b,sub_self]
  apply Measure.eqOn_of_ae_eq (μ:=μ) _ C D (by rw [p.interior_eq]; exact subset_closure)
  rw [EventuallyEq,ae_restrict_iff' p.measurableSet]
  exact r.mono fun x hx i => sub_eq_zero.mp (hx i)

end VectorForm
end
end LiYau
