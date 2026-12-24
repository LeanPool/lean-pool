/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakDistributional
public import LeanPool.LiYau.Vector.WeakRegularity

/-! # Reducing weak regularity to distributional parabolic hypoellipticity -/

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

/-- The external regularity input from the Hörmander hypoellipticity theorem
(Hörmander 1967, Theorem 1.1, applied to the parabolic operator as in the
manuscript, Section on local estimates for Hörmander operators). This is only
the zero right-hand side, locally square-integrable case, on open strips.
Its application under bracket generation is not proved here. -/
def Hypoelliptic (μ : Measure X) (V : ι → Field I X) (A : ι → X → ℝ) :=
  ∀ T > 0, ∀ u, Distributional μ V A T u →
    ∃ w : ℝ → X → ℝ,
      (∀ᵐ z ∂((volume : Measure ℝ).prod μ), z.1 ∈ Ioo 0 T → w z.1 z.2 = u z.1 z.2) ∧
      ∀ z ∈ Ioo 0 T ×ˢ (univ : Set X), ContMDiffAt P S ∞ w.uncurry z

omit [μ.IsOpenPosMeasure] in
theorem Hypoelliptic.weak_regular (q : Hypoelliptic μ V A) : WeakRegular μ V := by
  intro T p u h
  obtain ⟨w,r,b⟩ := q _ p _ (weak_distributional B p h)
  refine ⟨w,?_,?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod r] with t ht i
    exact ht.mono fun _ hy => hy i
  intro s j y
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (s,y) ∈ Ioo 0 T ×ˢ (univ : Set X) from ⟨j,mem_univ _⟩)] with z hz
  exact b z hz

end VectorForm
end
end LiYau
