/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Metric
public import LeanPool.LiYau.Symbol.Operator

/-! # The positive generator is minus the density divergence on smooth tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

theorem generator (A : DiffusionSymbol I X) (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    (A.form μ).Laplacian f (A.operator s f) := by
  let u : A.Test μ := (⟨f,c,k⟩ : ↥(A.tests μ))
  obtain ⟨B,h,b,_,_,j⟩ := u.parts s isOpen_univ (subset_univ _)
  have e : A.operator s f = -B := by
    funext x
    apply A.op_local s isOpen_univ (mem_univ x) c h
    intro g d l _
    let v : A.Test μ := (⟨g,d,l⟩ : ↥(A.tests μ))
    change (∫ x, A.pair u.val v.val x ∂μ) = _
    rw [← u.energy_eq v,j]
    apply integral_congr_ae
    filter_upwards [v.ae] with y hy
    rw [hy]
    rfl
  have m := h.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) b
  rw [e]
  refine ⟨u,-m.toLp _,u.ae,?_,u,rfl,fun a => ?_⟩
  · filter_upwards [Lp.coeFn_neg (m.toLp _),m.coeFn_toLp] with y hy hz
    rw [hy,Pi.neg_apply,Pi.neg_apply,hz]
  rw [neg_neg,j,real_inner_comm,VectorForm.pairing m.coeFn_toLp]

omit [IsLocallyFiniteMeasure μ] in
theorem op_congr (A : DiffusionSymbol I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g)
    (e : f =ᶠ[𝓝 x] g) : A.operator s f x = A.operator s g x := by
  obtain ⟨U,l,o,i⟩ := _root_.mem_nhds_iff.mp e
  rw [← neg_neg (A.operator s g x)]
  apply A.op_local s o i c (A.op_smooth s d).neg
  intro b r k j
  refine Eq.trans ?_ ((A.op_adjoint s d).2 _ r k)
  apply integral_congr_ae
  filter_upwards with y
  by_cases a : y ∈ tsupport b
  · have t : f =ᶠ[𝓝 y] g := (o.eventually_mem (j a)).mono fun _ hz => l hz
    rw [A.pair_comm]
    change VectorForm.horizontal (A.grad r) f y = A.pair g b y
    rw [VectorForm.horizontal_congr _ t,A.pair_comm]
    rfl
  exact (off (A.grad c) a).trans (off (A.grad d) a).symm

end DiffusionSymbol
end
end LiYau
