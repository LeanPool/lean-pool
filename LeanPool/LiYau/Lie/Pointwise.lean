/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.GammaSmooth

/-! # Pointwise horizontal inequalities from almost everywhere bounds -/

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
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B

theorem pointwise [μ.IsOpenPosMeasure] {U : Set X}
    (j : U ∈ 𝓝 x) (a : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y)
    (b : ContinuousAt g x) (q : ∀ᵐ y ∂μ.restrict U, h.localGamma d f y ≤ g y) :
    horizontalPair V f f x ≤ g x := by
  obtain ⟨K,hK,kK⟩ := exists_compact_mem_nhds x
  obtain ⟨r,hr,k⟩ := nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem (Filter.inter_mem j a) kK)
  obtain ⟨φ,c,_,s,l⟩ := exists_contMDiff_support_eq_eq_one_iff I
    (isOpen_ball (x:=x) (ε:=r)) (isClosed_closedBall (x:=x) (ε:=r/2))
    (closedBall_subset_ball (half_lt_self hr))
  have p : tsupport φ ⊆ closedBall x r := by rw [tsupport,s]; exact closure_ball_subset_closedBall
  have m : HasCompactSupport φ :=
    hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hz => (k (p hz)).2)
  have i : CMDiff ∞ (φ*f) := by
    intro y
    by_cases u : y ∈ tsupport φ
    · exact (c y).mul (k (p u)).1.2
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp u] with z hz
    simp [hz]
  let O := ball x (r/2)
  have o : IsOpen O := isOpen_ball
  have w : x ∈ O := mem_ball_self (half_pos hr)
  have e : EqOn f (φ*f) O := by
    intro y hy
    rw [Pi.mul_apply,(l y).mp (ball_subset_closedBall hy),one_mul]
  have L := h.localGamma_local d o (f:=f) (g:=φ*f) (c:=0)
    (Eventually.of_forall fun y hy => by rw [e hy,add_zero])
  have u : O ⊆ U := fun y hy => (k (ball_subset_closedBall
    (ball_subset_ball (half_lt_self hr).le hy))).1.1
  have t : ∀ᵐ y ∂μ.restrict O, horizontalPair V (φ*f) (φ*f) y ≤ g y := by
    filter_upwards [L,ae_restrict_of_ae (B.gamma_core d i m.mul_right),
      ae_restrict_of_ae_restrict_of_subset u q] with y hy hz hw
    rwa [← hz,← hy]
  have E' : f =ᶠ[𝓝 x] φ*f := Filter.mem_of_superset (o.mem_nhds w) (fun _ hw => e hw)
  simp only [horizontalPair,horizontal_congr _ E']
  by_contra! n
  have z := (b.eventually_lt (horizontalPair_continuous V i i).continuousAt n).and
    (eventually_mem_set.mpr (o.mem_nhds w))
  obtain ⟨δ,hδ,hz⟩ := Metric.eventually_nhds_iff.mp z
  have p' := (ae_restrict_iff' o.measurableSet).mp t
  have A : μ (ball x δ) = 0 := measure_mono_null (fun y hy =>
    show ¬(y ∈ O → horizontalPair V (φ*f) (φ*f) y ≤ g y) from
      fun H => (hz hy).1.not_ge (H (hz hy).2)) (ae_iff.mp p')
  exact (measure_ball_pos μ x hδ).ne' A

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
