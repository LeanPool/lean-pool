/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.InvariantRank
public import LeanPool.LiYau.Haar.Smooth
public import LeanPool.LiYau.Vector.BracketJoint
public import LeanPool.LiYau.Lie.Polynomial

/-! # Smooth weak solutions and heat kernels for the invariant form -/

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
variable {J : Set ℝ} {U W : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

omit [Fintype ι] in
theorem invariant_adjoint (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (i : ι) : VectorForm.Adjoint μ (invariant V i) (fun _ => -haarDiv μ (V i)) := by
  refine ⟨continuous_const,fun f c k => ?_⟩
  rw [integral_const_mul]
  exact haarDiv_spec _ _ c k

variable [PreconnectedSpace X] (h : Hormander V)
include h
namespace Hormander

theorem weak_regular [Nontrivial X] (μ : Measure X) [μ.IsHaarMeasure] :
    VectorForm.WeakRegular μ (invariant V) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let ν := (Measure.addHaar : Measure E)
  have m := HaarChart.smooth I μ ν
  exact (m.bracket_hypoelliptic h.bracket_rank).weak_regular
    (fun i => (m.correction_spec (invariant V) i).2)

variable {p : ℝ → X → X → ℝ} (K : (dirichlet μ V).Kernel p)
include K

theorem smooth_kernel : VectorForm.SmoothKernel I p := by
  rcases subsingleton_or_nontrivial X with i|i
  · intro t j x y
    have d := half_pos j
    have l := half_pos d
    have a := (dirichlet μ V).heat_smooth (K.row (t/2/2) y)
    have b : ContDiffAt ℝ ∞ (fun w : ℝ => inner ℝ (K.row (t/2) x)
        ((dirichlet μ V).heat (w-t/2-t/2/2) (K.row (t/2/2) y))) t :=
      contDiffAt_const.inner ℝ ((a.contDiffAt (isOpen_Ioi.mem_nhds
        (show t - t / 2 - t / 2 / 2 ∈ Ioi 0 by rw [mem_Ioi]; linarith))).comp t
        (f := fun w => w - t / 2 - t / 2 / 2)
        (g := fun r => (dirichlet μ V).heat r (K.row (t / 2 / 2) y))
          ((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const))
    apply (b.contMDiffAt.comp (t,x,y) contMDiffAt_fst).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,x,y)).eventually
      (lt_mem_nhds (show t/2+t/2/2 < t by linarith))] with z hz
    dsimp only [Function.comp_apply]
    have w : 0 < z.1-t/2-t/2/2 := by change t/2+t/2/2 < z.1 at hz; linarith
    rw [K.heat_row l w,K.row_inner d (add_pos l w),add_sub_cancel,add_sub_cancel,
      Subsingleton.elim z.2.1 x,Subsingleton.elim z.2.2 y]
  exact (h.weak_regular μ).smooth_kernel (invariant_adjoint μ V) K

theorem kernel_solution (x : X) (T : ℝ) :
    Solution μ V (Ioo 0 T) univ (fun s => p s x) := by
  have q := (h.smooth_kernel K).rows
  refine ⟨fun s j y _ => (q x s j.1 y).self_of_nhds,?_⟩
  intro s j y _
  have e := congrFun (VectorForm.kernel_equation (invariant_adjoint μ V) K q x j.1) y
  simp only [VectorForm.laplace,neg_mul,sub_neg_eq_add] at e
  exact e

end Hormander

end Horizontal
end
end LiYau
