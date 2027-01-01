/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.RegularCut
public import LeanPool.LiYau.Vector.OpenRegular
public import LeanPool.LiYau.Vector.PathPositive

/-! # Pointwise local Li–Yau estimates for representatives of integrated weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R r b δ M α C : ℝ} {u w : ℝ → X → ℝ} {x y z : X} {D : Set (ℝ × X)}
  {γ : ℝ → X} {a : ι → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
  [IsLocallyFiniteMeasure μ]

/-- Compact sets admit uniform local Li–Yau estimates for the positive smooth representatives
of weak solutions. -/
def LocalWeakEstimate (μ : Measure X) (V : ι → Field I X)
    (A : ι → X → ℝ) :=
  ∀ K : Set X, IsCompact K → ∃ r M δ : ℝ, 0 < r ∧ 0 < M ∧ 1 ≤ δ ∧
    ∀ L : Set ℝ, IsOpen L → ∀ U : Set X, IsOpen U → ∀ u, (form μ V).Weak L U u →
      FormData.Positive μ (L ×ˢ U) u →
      ∃ v : ℝ → X → ℝ, (∀ᵐ z ∂((volume : Measure ℝ).prod μ),
        z ∈ L ×ˢ U → v z.1 z.2 = u z.1 z.2) ∧ Caloric V A v (L ×ˢ U) ∧
        (form μ V).RegularOn L U v (dt v) ∧
        (∀ w : ℝ → X → ℝ, (∀ᵐ z ∂((volume : Measure ℝ).prod μ),
          z ∈ L ×ˢ U → w z.1 z.2 = u z.1 z.2) →
          ContinuousOn w.uncurry (L ×ˢ U) → EqOn w.uncurry v.uncurry (L ×ˢ U)) ∧
        (∀ z ∈ L ×ˢ U, 0 < v z.1 z.2) ∧
        ∀ x ∈ K, ∀ t R, 0 < R → R ≤ r → cyl t x R ⊆ L ×ˢ U → PointLY V v t x R δ M

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
variable [I.Boundaryless] [μ.IsOpenPosMeasure] [Nontrivial E]

theorem SmoothDensity.local_weak (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (l : ∀ x, BracketRank V x) (g : ControlDistance V) (d₀ : SubunitDistance V)
    (q : LocalEstimate V A) :
    LocalWeakEstimate μ V A := by
  intro K k
  obtain ⟨r,M,δ,i,j,m,d⟩ := q _ k
  refine ⟨r,M,δ,i,j,m,?_⟩
  intro L o U a u w n
  obtain ⟨v,e,c,y⟩ := h.caloric_on b a (fun x _ => l x) o w
  have p := (q.comparison g).positive c (μ:=μ) (by
    filter_upwards [n,e] with z h r t
    rw [r t];exact h t) (o.prod a)
  exact ⟨v,e,c,c.regular (fun i => (b i).2) d₀ o a,y,p,fun x k t R y z f =>
    (d x k t R y z).2 _ (c.mono f) (fun u i => p _ (f i))⟩

end
end LiYau.VectorForm
