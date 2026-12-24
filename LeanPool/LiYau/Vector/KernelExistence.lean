/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Evaluation

/-! # A strictly positive heat kernel from smooth semigroup outputs -/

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
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable [I.Boundaryless]
include B

omit [SigmaFinite μ] [I.Boundaryless] in
theorem evaluation_nonzero (R : EvaluationRows (hV)) (j : 0 < t) (x : X) :
    R.row t x ≠ 0 := by
  obtain ⟨f,c,k,_,_,n⟩ := bump I (isCompact_singleton (x:=x)) isOpen_univ (subset_univ _)
  have p : 0 < f x := by rw [show f x = 1 from (n x (mem_singleton _)).self_of_nhds]; exact one_pos
  obtain ⟨a,v,e,r,l⟩ := generator V A B c k
  have q : HasCompactSupport (laplace V A f) := by
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro y hy
    by_contra z
    have d (i : ι) : horizontal (V i) (horizontal (V i) f) y = 0 :=
      off _ (fun h => z (closure_minimal (s:=Function.support (horizontal (V i) f))
        (fun _ hw => by_contra fun m => hw (off (V i) m)) (isClosed_tsupport f) h))
    exact hy (by simp [laplace,off _ z,d])
  obtain ⟨C,m⟩ := q.exists_bound_of_continuous (laplace_continuous B c)
  apply R.row_ne_of_barrier j x c.continuous p e l (le_max_right C 0)
  filter_upwards [Lp.coeFn_neg v,r] with y hy hz
  rw [hy,Pi.neg_apply,hz]
  exact (neg_le_abs _).trans ((m _).trans (le_max_left _ _))

theorem kernel_exists [CompleteSpace X] (e : SubunitDistance V)
    (s : ∀ t > 0, ∀ v, ∃ f : X → ℝ, CMDiff ∞ f ∧ ⇑((hV).heat t v) =ᵐ[μ] f) :
    ∃ p, FormData.IsDirichlet.Kernel (hV) p := by
  let : GeodesicSpace X := (hV).intrinsic_geodesic dV (e.intrinsic D)
  obtain ⟨R⟩ := smooth_evaluation B e s
  exact ⟨_,R.isKernel (fun _ j => evaluation_nonzero B R j)⟩

end VectorForm
end
end LiYau
