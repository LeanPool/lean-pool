/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelSmooth
public import LeanPool.LiYau.Form.CoreRate

/-! # Testing the compact decay rate on smooth data -/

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
variable (K : FormData.IsDirichlet.Kernel (dirichlet μ V (adjointsOf B)) p)
include B K
variable [I.Boundaryless]
variable [CompactSpace X]
open Kernel

omit B K in
/-- Rates of exponential decay for the smooth-data horizontal heat-gradient estimate. -/
def smoothRates (V : ι → Field I X) (μ : Measure X) (p : ℝ → X → X → ℝ) : Set ℝ :=
  {r | ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
    ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
      C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ}

omit [I.Boundaryless] in
theorem smooth_rates_of_pair (q : ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
    CMDiff ∞ (fun z => ∫ y, p t z y * f y ∂μ)) : smoothRates V μ p = (hV).formRates dV p := by
  symm
  ext r
  constructor
  · rintro ⟨C,c,b⟩
    refine ⟨C,c,fun t ht f l x => ?_⟩
    obtain ⟨a,n⟩ := smooth_mem μ V l (HasCompactSupport.of_compactSpace _)
    have e : ⇑((form μ V).j a) =ᵐ[μ] f := n none
    have j := q t ht f l
    have u : horizontalNorm V f =ᵐ[μ] fun y => √((hV).localGamma dV f y) := by
      filter_upwards [gamma_smooth D l] with y hy
      rw [hy]; rfl
    have z := (K.real_rate_iff (hV) dV ht e (mul_nonneg c (exp_pos (-(r*t))).le)).mpr
      (b t ht f ⟨a,e⟩)
    have w : ∀ᵐ x ∂μ, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
      filter_upwards [gamma_smooth D j,z] with y i v
      rw [i] at v
      refine v.trans_eq (congrArg (C * exp (-(r*t)) * ·) ?_)
      apply integral_congr_ae
      filter_upwards [u] with z hz
      rw [hz]
    have h := K.pair_continuous ht (((hV).formSlope_rep dV e).trans u.symm)
    exact closure_minimal Subset.rfl (isClosed_le (horizontalNorm_continuous V j)
      (continuous_const.mul h)) (Measure.dense_of_ae w x)
  rintro ⟨C,c,b⟩
  refine ⟨C,c,?_⟩
  rintro t ht f ⟨a,e⟩
  apply (K.real_rate_iff (hV) dV ht e (mul_nonneg c (exp_pos _).le)).mp
  have l : Dense {v : Space μ V | v.val ∈ core μ V} := by
    intro w
    obtain ⟨u,i,k⟩ := seq w
    exact mem_closure_of_tendsto k (Eventually.of_forall i)
  refine K.gradient_dense (hV) dV ht l ?_ e
  rintro v ⟨g,i,k,n⟩
  have j : ⇑((form μ V).j v) =ᵐ[μ] g := n none
  apply (K.real_gradient_iff (hV) dV ht j).mpr
  filter_upwards [gamma_smooth D (q t ht g i)] with x w
  rw [w]
  refine (b t ht g i x).trans_eq (congrArg (C * exp (-(r*t)) * ·) ?_)
  apply integral_congr_ae
  filter_upwards [gamma_smooth D i] with y hy
  rw [hy];rfl

theorem smooth_rates (q : SmoothKernel I p) : smoothRates V μ p = (hV).formRates dV p :=
  smooth_rates_of_pair B K (fun _ ht _ l => q.heat ht l.continuous)

end VectorForm
end
end LiYau
