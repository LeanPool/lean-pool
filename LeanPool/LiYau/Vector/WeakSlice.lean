/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Weak
public import LeanPool.LiYau.Vector.Laplacian
public import LeanPool.LiYau.Form.ClassSlice

/-! # Recovering the classical generator on a smooth weak time slice -/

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
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

omit [SigmaFinite μ] in
theorem slice_generator (c : CMDiff ∞ f) (k : HasCompactSupport f)
    {a b : Space μ V} (e : ⇑((form μ V).j a) =ᵐ[μ] f)
    (j : ⇑((form μ V).j b) =ᵐ[μ] g) (l : Continuous g) (o : IsOpen O)
    (q : ∀ φ, (form μ V).Test O φ →
      (form μ V).mass φ b + (form μ V).energy a φ = 0) :
    EqOn g (laplace V A f) O := by
  obtain ⟨a₀,v,e₀,r,w,i,h⟩ := generator V A B c k
  have E' : ⇑((form μ V).j w) =ᵐ[μ] f := by
    rwa [i]
  have m : w = a := (hV).injective (Lp.ext (E'.trans e.symm))
  subst w
  have z : ∀ᵐ y ∂μ.restrict O, ((form μ V).j b - v) y = 0 := by
    apply (hV).test_separate o
    intro φ hφ
    obtain ⟨_,_,p,K,m,n,y⟩ := hφ
    have d := q φ ⟨K,m,n,p.mono fun x hx hy => hx.trans (y x hy)⟩
    change inner ℝ ((form μ V).j φ) ((form μ V).j b) + _ = 0 at d
    rw [h,inner_neg_left,real_inner_comm] at d
    rw [inner_sub_left,sub_eq_add_neg]
    exact d
  refine Measure.eqOn_of_ae_eq (μ:=μ) ?_ l.continuousOn (laplace_continuous B c).continuousOn
    (by rw [o.interior_eq]; exact subset_closure)
  filter_upwards [z,ae_restrict_of_ae j,ae_restrict_of_ae r,
    ae_restrict_of_ae (Lp.coeFn_sub ((form μ V).j b) v)] with y hy hz ht hs
  rwa [hs,Pi.sub_apply,hz,ht,sub_eq_zero] at hy

end VectorForm
end
end LiYau
