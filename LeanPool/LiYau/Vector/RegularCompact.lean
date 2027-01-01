/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.RegularSolution
public import LeanPool.LiYau.Vector.Compact

/-! # Compact manifold theorem without an assumed heat kernel -/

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

/-- Simultaneous kernel and solution conclusions, including pointwise versions. -/
def Estimates (p : ℝ → X → X → ℝ) (δ M : ℝ) :=
  FormData.IsDirichlet.Kernel (hV) p ∧ (hV).HasLY dV p M 0 δ ∧
  (∀ t > 0, ∀ x y, LogBound V (fun s => p s x) t y δ M) ∧
  (∀ T > 0, ∀ u, (form μ V).PositiveWeak T u → ∃ w, (hV).SolutionLY dV T M 0 δ u w ∧
    Caloric V A w (Ioo 0 T ×ˢ univ) ∧ ∀ t ∈ Ioo 0 T, ∀ x, LogBound V w t x δ M) ∧
  ∀ T > 0, ∀ u, Caloric V A u (Ioo 0 T ×ˢ univ) → (∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x) →
    ∀ t ∈ Ioo 0 T, ∀ x, LogBound V u t x δ M

omit [I.Boundaryless] in
theorem WeakRegular.estimates (q : WeakRegular μ V) (K : FormData.IsDirichlet.Kernel (hV) p)
    (b : (hV).HasLY dV p M 0 δ)
    (w : ∀ T > 0, ∀ u, (form μ V).PositiveWeak T u →
      ∃ v, (hV).SolutionLY dV T M 0 δ u v) : Estimates B p δ M := by
  refine ⟨K,b,fun _ j => kernel_pointwise B K (q.rows B K) b j,?_,?_⟩
  · intro T j u h
    obtain ⟨v,l⟩ := w _ j _ h
    exact ⟨v,l,q.solution B j h l⟩
  intro T j u h r t i
  obtain ⟨v,l⟩ := w _ j _ (h.positive B r)
  exact h.of_version B l i

theorem WeakRegular.compact [CompactSpace X] [Nontrivial X] (q : WeakRegular μ V)
    (e : SubunitDistance V) (l : LocalInterior V A) :
    ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
      ∃ r : ℝ, IsLeast (form μ V).positiveSpectrum r ∧
        IsGreatest ((hV).formRates dV p) r ∧ IsGreatest (smoothRates V μ p) r := by
  obtain ⟨p,K,s⟩ := q.kernel B e
  obtain ⟨⟨δ,M,j,k,b,w⟩,r,i,u⟩ := compact_weak B K s e l
  refine ⟨p,δ,M,j,k,q.estimates B K b (fun T _ => w T),r,i,u,?_⟩
  have E' := smooth_rates_of_pair B K (fun t ht f c =>
    q.pair B K ht (c.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  rwa [E']

end VectorForm
end
end LiYau
