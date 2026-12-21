/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantEllipticSymbolData
public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolAverage
public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolCovariance
public import LeanPool.AtiyahSinger.Analysis.EquivariantGradedGraphCutoffIndex
public import LeanPool.AtiyahSinger.Analysis.EquivariantNativeHermitianSupport
public import LeanPool.AtiyahSinger.Analysis.EquivariantNativeTensorIndex
public import LeanPool.AtiyahSinger.Analysis.EquivariantSmoothIndexOrder
public import LeanPool.AtiyahSinger.Analysis.GradedBundleOperator
public import LeanPool.AtiyahSinger.Analysis.GradedCutoffAverageKClass
public import LeanPool.AtiyahSinger.Analysis.GradedProductCutoffAveragePrincipal
public import LeanPool.AtiyahSinger.Analysis.GradedProductCutoffPrincipal
public import LeanPool.AtiyahSinger.Analysis.GradedTensorCutoffApproximation
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Geometry.CotangentProduct
public import LeanPool.AtiyahSinger.Geometry.EquivariantNativeSum
public import LeanPool.AtiyahSinger.Topology.EquivariantDifferentGroupProduct

/-!
# The original external product on actual homogeneous realizations

Public module ID: M0525.

The same native graded graph, its sufficiently small four-block cutoff, and
that cutoff's actual averaged principal symbol give the product formula.
The support comparison uses the original Hermitian exterior of the same
factor symbols and the canonical cotangent splitting.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

universe u

private theorem fin_cases_one {α : Fin 2 → Sort u} (a : α 0)
    (b : (i : Fin 1) → α i.succ) : Fin.cases (motive := α) a b 1 = b 0 := rfl

private theorem prod_group_toMonoid {G H : Type*} [Group G] [Group H] :
    (@Prod.instGroup G H inferInstance inferInstance).toMonoid =
      @Prod.instMonoid G H inferInstance inferInstance := rfl

private theorem prod_group_toMulOneClass {G H : Type*} [Group G] [Group H] :
    (@Prod.instGroup G H inferInstance inferInstance).toMulOneClass =
      @Prod.instMulOneClass G H inferInstance inferInstance := rfl

private theorem prod_monoid_toMulOneClass {G H : Type*} [Monoid G] [Monoid H] :
    (@Prod.instMonoid G H inferInstance inferInstance).toMulOneClass =
      @Prod.instMulOneClass G H inferInstance inferInstance := rfl

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff TensorProduct

private theorem equivariantIndex_eq_of_averaged_symbol {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [MulAction G M] [ContinuousSMul G M]
    [ContMDiffSMul 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
    (S T : SmoothFiniteComplexBundle (n := n) M)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
      EquivariantStructure G S.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
      EquivariantStructure G T.Fiber)
    (hσ : σ.IsSmooth (n := n) (r := S.rank) 𝓘(ℝ, V))
    (hτ : τ.IsSmooth (n := n) (r := T.rank) 𝓘(ℝ, V))
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (K : PseudodifferentialOperator (n := n) (r := S.rank) (q := T.rank) S.Fiber T.Fiber μ 1)
    (b : homogeneousGlobalSymbolSpace (n := n) (r := S.rank) (q := T.rank)
      S.Fiber T.Fiber 1)
    (hb : IsEllipticGlobalSymbol S.Fiber T.Fiber b.val)
    (hbEq : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, V) σ τ g b.val x ξ = b.val x ξ)
    (hbPrincipal : ∀ C : QuantizationPresentation (n := n) (r := S.rank) (q := T.rank)
        S.Fiber T.Fiber,
      (K.average 𝓘(ℝ, V) σ τ hσ hτ).principalSymbol = globalPrincipalSymbolClass
        S.Fiber T.Fiber 1 (C.regularizedSymbol 1 b.val b.property.1 b.property.2))
    (hKell : (K.average 𝓘(ℝ, V) σ τ hσ hτ).IsElliptic)
    (index : RepresentationGrothendieckGroup G)
    (hIndex : (K.average 𝓘(ℝ, V) σ τ hσ hτ).smoothEquivariantAnalyticIndex
      𝓘(ℝ, V) σ τ hσ hτ (K.isEquivariant_average 𝓘(ℝ, V) σ τ hσ hτ) hKell = index) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, V)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, V)
    ∀ a : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)),
      equivariantHomogeneousSymbolKClass 𝓘(ℝ, V) σ τ 1 b hb hbEq = a →
      equivariantAnalyticIndexMap (VG := V) (G := G) (M := M) a = index := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, V)
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, V)
  intro a hclass
  let C : QuantizationPresentation (n := n) (r := S.rank) (q := T.rank) S.Fiber T.Fiber :=
    Classical.choice (nonempty_quantizationPresentation (E := S.Fiber) (F := T.Fiber))
  have hEval := equivariantAnalyticIndexMap_eq_smooth_of_homogeneous_universe σ τ hσ hτ μ
    (K.average 𝓘(ℝ, V) σ τ hσ hτ) (K.isEquivariant_average 𝓘(ℝ, V) σ τ hσ hτ)
    C b (hbPrincipal C) hb hbEq
  exact (congrArg (equivariantAnalyticIndexMap (VG := V) (G := G) (M := M)) hclass.symm).trans
    (hEval.trans hIndex)

private def IsInvariantNativeMetric {d : ℕ} {M G : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G M] [ContinuousSMul G M]
    (A : SmoothFiniteComplexBundle (n := d) M)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      EquivariantStructure G A.Fiber)
    (h : SmoothHermitianMetric (n := d) (r := A.rank) A.Fiber) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
  ∀ (a : G) (x : M) (u v : A.Fiber x),
    h.pairing (a • x) (σ.linearMap a x u) (σ.linearMap a x v) = h.pairing x u v

private theorem isInvariantNativeMetric_finTwo {d : ℕ} {M G : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G M] [ContinuousSMul G M]
    (A : Fin 2 → SmoothFiniteComplexBundle (n := d) M)
    (σ : ∀ i, letI := modelTopology (EuclideanSpace ℂ (Fin (A i).rank)) (A i).Fiber
      EquivariantStructure G (A i).Fiber)
    (h : ∀ i, SmoothHermitianMetric (n := d) (r := (A i).rank) (A i).Fiber)
    (h₀ : IsInvariantNativeMetric (A 0) (σ 0) (h 0))
    (h₁ : IsInvariantNativeMetric (A 1) (σ 1) (h 1)) :
    ∀ i, IsInvariantNativeMetric (A i) (σ i) (h i) :=
  Fin.cases (motive := fun i ↦ IsInvariantNativeMetric (A i) (σ i) (h i))
    h₀ (Fin.cases h₁ (fun i ↦ Fin.elim0 i))

private structure EquivariantMetricSum
    {d : ℕ} {M G V : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ChartedSpace V G] [MulAction G M] [ContinuousSMul G M]
    (A B : SmoothFiniteComplexBundle (n := d) M)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      EquivariantStructure G A.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
      EquivariantStructure G B.Fiber) where
  bundle : SmoothFiniteComplexBundle (n := d) M
  action : letI := modelTopology (EuclideanSpace ℂ (Fin bundle.rank)) bundle.Fiber
    EquivariantStructure G bundle.Fiber
  action_smooth : action.IsSmooth (n := d) (r := bundle.rank) 𝓘(ℝ, V)
  comparison :
    letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
    letI := sumTopology (E := A.Fiber) (F := B.Fiber)
    letI := modelTopology (EuclideanSpace ℂ (Fin bundle.rank)) bundle.Fiber
    Iso (A.Fiber ×ᵇ B.Fiber) bundle.Fiber
  equivariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
    letI := sumTopology (E := A.Fiber) (F := B.Fiber)
    letI := modelTopology (EuclideanSpace ℂ (Fin bundle.rank)) bundle.Fiber
    comparison.IsEquivariant (σ.sum τ) action
  left_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
    letI := sumTopology (E := A.Fiber) (F := B.Fiber)
    letI := modelTopology (EuclideanSpace ℂ (Fin bundle.rank)) bundle.Fiber
    IsSmoothBundleMap (n := d) (r := A.rank) (q := bundle.rank)
      (fun x ↦ (comparison.linearEquiv x).toLinearMap.comp
        (LinearMap.inl ℂ (A.Fiber x) (B.Fiber x)))
  right_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
    letI := sumTopology (E := A.Fiber) (F := B.Fiber)
    letI := modelTopology (EuclideanSpace ℂ (Fin bundle.rank)) bundle.Fiber
    IsSmoothBundleMap (n := d) (r := B.rank) (q := bundle.rank)
      (fun x ↦ (comparison.linearEquiv x).toLinearMap.comp
        (LinearMap.inr ℂ (A.Fiber x) (B.Fiber x)))
  metric : SmoothHermitianMetric (n := d) (r := bundle.rank) bundle.Fiber
  metric_invariant : IsInvariantNativeMetric bundle action metric

private def HasEquivariantMetricSumGraphRadius {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [ContMDiffSMul 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G X]
    (μ : Measure X) [IsSmoothPositiveMeasure (n := d) μ]
    (A₀₀ A₁₁ A₁₀ A₀₁ : SmoothFiniteComplexBundle (n := d) X)
    (θ₀₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
      EquivariantStructure G A₀₀.Fiber)
    (θ₁₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
      EquivariantStructure G A₁₁.Fiber)
    (θ₁₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
      EquivariantStructure G A₁₀.Fiber)
    (θ₀₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
      EquivariantStructure G A₀₁.Fiber)
    (hθ₀₀ : θ₀₀.IsSmooth (n := d) (r := A₀₀.rank) 𝓘(ℝ, V))
    (hθ₁₁ : θ₁₁.IsSmooth (n := d) (r := A₁₁.rank) 𝓘(ℝ, V))
    (hθ₁₀ : θ₁₀.IsSmooth (n := d) (r := A₁₀.rank) 𝓘(ℝ, V))
    (hθ₀₁ : θ₀₁.IsSmooth (n := d) (r := A₀₁.rank) 𝓘(ℝ, V))
    (even : EquivariantMetricSum A₀₀ A₁₁ (V := V) θ₀₀ θ₁₁)
    (odd : EquivariantMetricSum A₁₀ A₀₁ (V := V) θ₁₀ θ₀₁) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
    letI := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
    letI := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
    letI := modelTopology (EuclideanSpace ℂ (Fin even.bundle.rank)) even.bundle.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin odd.bundle.rank)) odd.bundle.Fiber
    let A : Fin 2 → SmoothFiniteComplexBundle (n := d) X := ![A₀₀, A₁₁]
    let B : Fin 2 → SmoothFiniteComplexBundle (n := d) X := ![A₁₀, A₀₁]
    let α : (i : Fin 2) →
        letI := modelTopology (EuclideanSpace ℂ (Fin (A i).rank)) (A i).Fiber
        EquivariantStructure G (A i).Fiber := Fin.cases θ₀₀ (Fin.cases θ₁₁ (fun i ↦ Fin.elim0 i))
    let β : (i : Fin 2) →
        letI := modelTopology (EuclideanSpace ℂ (Fin (B i).rank)) (B i).Fiber
        EquivariantStructure G (B i).Fiber := Fin.cases θ₁₀ (Fin.cases θ₀₁ (fun i ↦ Fin.elim0 i))
    let hα (i : Fin 2) : (α i).IsSmooth (n := d) (r := (A i).rank) 𝓘(ℝ, V) :=
      Fin.cases hθ₀₀ (Fin.cases hθ₁₁ (fun j ↦ Fin.elim0 j)) i
    let hβ (i : Fin 2) : (β i).IsSmooth (n := d) (r := (B i).rank) 𝓘(ℝ, V) :=
      Fin.cases hθ₁₀ (Fin.cases hθ₀₁ (fun j ↦ Fin.elim0 j)) i
    ∀ (hs : (i : Fin 2) → SmoothHermitianMetric (n := d) (r := (A i).rank) (A i).Fiber)
      (ht : (i : Fin 2) → SmoothHermitianMetric (n := d) (r := (B i).rank) (B i).Fiber)
      (hsInv : ∀ i, IsInvariantNativeMetric (A i) (α i) (hs i))
      (htInv : ∀ i, IsInvariantNativeMetric (B i) (β i) (ht i))
      (hμ : ∀ g : G, Measure.map (fun x : X ↦ g • x) μ = μ),
      let radius := exists_radius_smoothEquivariantAnalyticIndex_average_eq_at_graph_index
        (μ := μ) 𝓘(ℝ, V) even.bundle odd.bundle A B α hα β hβ
        even.action even.action_smooth odd.action odd.action_smooth hs hsInv ht htInv
        even.metric even.metric_invariant odd.metric odd.metric_invariant hμ
        even.comparison.linearEquiv even.left_smooth even.right_smooth
        (fun g x v ↦ by
          dsimp only [A, α, Fin.cases_zero, fin_cases_one,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact even.equivariant g x v)
        odd.comparison.linearEquiv odd.left_smooth odd.right_smooth
        (fun g x v ↦ by
          dsimp only [B, β, Fin.cases_zero, fin_cases_one,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact odd.equivariant g x v)
      type_of% radius

private theorem equivariantMetricSum_graphRadius {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [ContMDiffSMul 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G X]
    (μ : Measure X) [IsSmoothPositiveMeasure (n := d) μ]
    (A₀₀ A₁₁ A₁₀ A₀₁ : SmoothFiniteComplexBundle (n := d) X)
    (θ₀₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
      EquivariantStructure G A₀₀.Fiber)
    (θ₁₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
      EquivariantStructure G A₁₁.Fiber)
    (θ₁₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
      EquivariantStructure G A₁₀.Fiber)
    (θ₀₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
      EquivariantStructure G A₀₁.Fiber)
    (hθ₀₀ : θ₀₀.IsSmooth (n := d) (r := A₀₀.rank) 𝓘(ℝ, V))
    (hθ₁₁ : θ₁₁.IsSmooth (n := d) (r := A₁₁.rank) 𝓘(ℝ, V))
    (hθ₁₀ : θ₁₀.IsSmooth (n := d) (r := A₁₀.rank) 𝓘(ℝ, V))
    (hθ₀₁ : θ₀₁.IsSmooth (n := d) (r := A₀₁.rank) 𝓘(ℝ, V))
    (even : EquivariantMetricSum A₀₀ A₁₁ (V := V) θ₀₀ θ₁₁)
    (odd : EquivariantMetricSum A₁₀ A₀₁ (V := V) θ₁₀ θ₀₁) :
    HasEquivariantMetricSumGraphRadius (V := V) μ A₀₀ A₁₁ A₁₀ A₀₁
      θ₀₀ θ₁₁ θ₁₀ θ₀₁ hθ₀₀ hθ₁₁ hθ₁₀ hθ₀₁ even odd := by
  delta HasEquivariantMetricSumGraphRadius
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
  let := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
  let := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
  let := modelTopology (EuclideanSpace ℂ (Fin even.bundle.rank)) even.bundle.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin odd.bundle.rank)) odd.bundle.Fiber
  intro A B α β hα hβ hs ht hsInv htInv hμ radius
  exact radius

private def HasEquivariantMetricSumRadiusFromNative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [ContMDiffSMul 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G X]
    (μ : Measure X) [IsSmoothPositiveMeasure (n := d) μ]
    (A₀₀ A₁₁ A₁₀ A₀₁ : SmoothFiniteComplexBundle (n := d) X)
    (θ₀₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
      EquivariantStructure G A₀₀.Fiber)
    (θ₁₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
      EquivariantStructure G A₁₁.Fiber)
    (θ₁₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
      EquivariantStructure G A₁₀.Fiber)
    (θ₀₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
      EquivariantStructure G A₀₁.Fiber)
    (even : EquivariantMetricSum A₀₀ A₁₁ (V := V) θ₀₀ θ₁₁)
    (odd : EquivariantMetricSum A₁₀ A₀₁ (V := V) θ₁₀ θ₀₁)
    (t₀ : SmoothHermitianMetric (n := d) (r := A₁₀.rank) A₁₀.Fiber)
    (t₁ : SmoothHermitianMetric (n := d) (r := A₀₁.rank) A₀₁.Fiber)
    (extension : ∀ (C₀ : SmoothBundlePresentation (n := d) (r := A₀₀.rank) A₀₀.Fiber)
      (C₁ : SmoothBundlePresentation (n := d) (r := A₁₁.rank) A₁₁.Fiber),
      WithLp 2 (C₀.SobolevSpace 1 × C₁.SobolevSpace 1) →L[ℂ]
        WithLp 2 (t₀.L2SectionSpace μ × t₁.L2SectionSpace μ))
    (index : RepresentationGrothendieckGroup G)
    : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
  letI := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
  letI := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
  letI := modelTopology (EuclideanSpace ℂ (Fin even.bundle.rank)) even.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin odd.bundle.rank)) odd.bundle.Fiber
  let A : Fin 2 → SmoothFiniteComplexBundle (n := d) X := ![A₀₀, A₁₁]
  let B : Fin 2 → SmoothFiniteComplexBundle (n := d) X := ![A₁₀, A₀₁]
  let ht : (i : Fin 2) → SmoothHermitianMetric (n := d) (r := (B i).rank) (B i).Fiber :=
      Fin.cases t₀ (Fin.cases t₁ (fun i ↦ Fin.elim0 i))
  exact ∀ (R : (i : Fin 2) → SmoothBundlePresentation (n := d) (r := (A i).rank) (A i).Fiber)
      (L : (i : Fin 2) → SmoothBundlePresentation (n := d) (r := (B i).rank) (B i).Fiber)
      (_AS : SmoothBundlePresentation (n := d) (r := even.bundle.rank) even.bundle.Fiber)
      (_AT : SmoothBundlePresentation (n := d) (r := odd.bundle.rank) odd.bundle.Fiber),
      HasGradedAverageIndexRadius (μ := μ) 𝓘(ℝ, V) even.bundle odd.bundle A B
        even.action even.action_smooth odd.action odd.action_smooth ht
        even.comparison.linearEquiv even.left_smooth even.right_smooth
        odd.comparison.linearEquiv odd.left_smooth odd.right_smooth R L
        (extension (R 0) (R 1)) index

private theorem equivariantMetricSum_graphRadius_of_native {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [ContMDiffSMul 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G X]
    (μ : Measure X) [IsSmoothPositiveMeasure (n := d) μ]
    (A₀₀ A₁₁ A₁₀ A₀₁ : SmoothFiniteComplexBundle (n := d) X)
    (θ₀₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
      EquivariantStructure G A₀₀.Fiber)
    (θ₁₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
      EquivariantStructure G A₁₁.Fiber)
    (θ₁₀ : letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
      EquivariantStructure G A₁₀.Fiber)
    (θ₀₁ : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
      EquivariantStructure G A₀₁.Fiber)
    (hθ₀₀ : θ₀₀.IsSmooth (n := d) (r := A₀₀.rank) 𝓘(ℝ, V))
    (hθ₁₁ : θ₁₁.IsSmooth (n := d) (r := A₁₁.rank) 𝓘(ℝ, V))
    (hθ₁₀ : θ₁₀.IsSmooth (n := d) (r := A₁₀.rank) 𝓘(ℝ, V))
    (hθ₀₁ : θ₀₁.IsSmooth (n := d) (r := A₀₁.rank) 𝓘(ℝ, V))
    (even : EquivariantMetricSum A₀₀ A₁₁ (V := V) θ₀₀ θ₁₁)
    (odd : EquivariantMetricSum A₁₀ A₀₁ (V := V) θ₁₀ θ₀₁)
    (s₀ : SmoothHermitianMetric (n := d) (r := A₀₀.rank) A₀₀.Fiber)
    (s₁ : SmoothHermitianMetric (n := d) (r := A₁₁.rank) A₁₁.Fiber)
    (t₀ : SmoothHermitianMetric (n := d) (r := A₁₀.rank) A₁₀.Fiber)
    (t₁ : SmoothHermitianMetric (n := d) (r := A₀₁.rank) A₀₁.Fiber)
    (hs₀ : IsInvariantNativeMetric A₀₀ θ₀₀ s₀) (hs₁ : IsInvariantNativeMetric A₁₁ θ₁₁ s₁)
    (ht₀ : IsInvariantNativeMetric A₁₀ θ₁₀ t₀) (ht₁ : IsInvariantNativeMetric A₀₁ θ₀₁ t₁)
    (hμ : ∀ g : G, Measure.map (fun x : X ↦ g • x) μ = μ)
    (D : WithLp 2 (s₀.L2SectionSpace μ × s₁.L2SectionSpace μ) →ₗ.[ℂ]
      WithLp 2 (t₀.L2SectionSpace μ × t₁.L2SectionSpace μ)) (hD : D.IsClosed)
    (extension : ∀ (C₀ : SmoothBundlePresentation (n := d) (r := A₀₀.rank) A₀₀.Fiber)
      (C₁ : SmoothBundlePresentation (n := d) (r := A₁₁.rank) A₁₁.Fiber),
      WithLp 2 (C₀.SobolevSpace 1 × C₁.SobolevSpace 1) →L[ℂ]
        WithLp 2 (t₀.L2SectionSpace μ × t₁.L2SectionSpace μ))
    (index : RepresentationGrothendieckGroup G)
    (native : letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
      Nonempty (GradedNativeGraphData μ A₀₀ A₁₁ A₁₀ A₀₁ s₀ s₁ t₀ t₁
        (s₀.l2ContRepresentation μ 𝓘(ℝ, V) θ₀₀ hθ₀₀ hs₀ hμ)
        (s₁.l2ContRepresentation μ 𝓘(ℝ, V) θ₁₁ hθ₁₁ hs₁ hμ)
        (t₀.l2ContRepresentation μ 𝓘(ℝ, V) θ₁₀ hθ₁₀ ht₀ hμ)
        (t₁.l2ContRepresentation μ 𝓘(ℝ, V) θ₀₁ hθ₀₁ ht₁ hμ) D extension index)) :
    HasEquivariantMetricSumRadiusFromNative (V := V) μ A₀₀ A₁₁ A₁₀ A₀₁
      θ₀₀ θ₁₁ θ₁₀ θ₀₁ even odd t₀ t₁ extension index := by
  have callback := equivariantMetricSum_graphRadius (V := V) μ A₀₀ A₁₁ A₁₀ A₀₁ θ₀₀ θ₁₁ θ₁₀ θ₀₁
    hθ₀₀ hθ₁₁ hθ₁₀ hθ₀₁ even odd
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
  obtain ⟨graphData⟩ := native
  delta HasEquivariantMetricSumRadiusFromNative
  intro A B ht R L AS AT
  let α : (i : Fin 2) →
      letI := modelTopology (EuclideanSpace ℂ (Fin (A i).rank)) (A i).Fiber
      EquivariantStructure G (A i).Fiber :=
    Fin.cases θ₀₀ (Fin.cases θ₁₁ (fun i ↦ Fin.elim0 i))
  let β : (i : Fin 2) →
      letI := modelTopology (EuclideanSpace ℂ (Fin (B i).rank)) (B i).Fiber
      EquivariantStructure G (B i).Fiber :=
    Fin.cases θ₁₀ (Fin.cases θ₀₁ (fun i ↦ Fin.elim0 i))
  let hs : (i : Fin 2) → SmoothHermitianMetric (n := d) (r := (A i).rank) (A i).Fiber :=
    Fin.cases s₀ (Fin.cases s₁ (fun i ↦ Fin.elim0 i))
  have hsInv := isInvariantNativeMetric_finTwo A α hs hs₀ hs₁
  have htInv := isInvariantNativeMetric_finTwo B β ht ht₀ ht₁
  have nativeCutoffRadius := callback hs ht hsInv htInv hμ
  refine nativeCutoffRadius graphData.ρ graphData.τ graphData.continuous_source
    graphData.continuous_target ?_ ?_ D hD R L AS AT (extension (R 0) (R 1)) index ?_
  · intro g v
    exact graphData.source_apply g v
  · intro g v
    exact graphData.target_apply g v
  · have graphIndex := graphData.graphIndex (R 0) (R 1)
    dsimp only [A, B, hs, ht, Fin.cases_zero, fin_cases_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at graphIndex ⊢
    exact graphIndex

private theorem exists_equivariantMetricSum
    {d : ℕ} {M G V : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
    [LieGroup 𝓘(ℝ, V) ∞ G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MulAction G M] [ContinuousSMul G M]
    [ContMDiffSMul 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G M]
    (A B : SmoothFiniteComplexBundle (n := d) M)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      EquivariantStructure G A.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
      EquivariantStructure G B.Fiber)
    (hσ : σ.IsSmooth (n := d) (r := A.rank) 𝓘(ℝ, V))
    (hτ : τ.IsSmooth (n := d) (r := B.rank) 𝓘(ℝ, V)) :
    Nonempty (EquivariantMetricSum A B (V := V) σ τ) := by
  obtain ⟨S, _, action, hsmooth, e, he, he₀, he₁⟩ :=
    @exists_equivariant_native_smooth_sum d A.rank B.rank M _ _ _ _
      A.Fiber B.Fiber A.normedAddCommGroup A.normedSpace A.totalTopology A.fiberBundle
      A.vectorBundle
      A.isSmooth B.normedAddCommGroup B.normedSpace B.totalTopology B.fiberBundle B.vectorBundle
      B.isSmooth _ _ _ _ _ 𝓘(ℝ, V) _ _ _ _ _ _ _ σ τ hσ hτ
  obtain ⟨metric, invariant⟩ := exists_invariant_smoothHermitianMetric 𝓘(ℝ, V) action hsmooth
  exact ⟨⟨S, action, hsmooth, e, he, he₀, he₁, metric, invariant⟩⟩

variable {VG VH G H : Type*}
  [NormedAddCommGroup VG] [NormedSpace ℝ VG] [FiniteDimensional ℝ VG]
  [NormedAddCommGroup VH] [NormedSpace ℝ VH] [FiniteDimensional ℝ VH]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace VH H]
  [LieGroup 𝓘(ℝ, VH) ∞ H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  [MulAction G M] [ContinuousSMul G M]
  [MulAction H N] [ContinuousSMul H N]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [ContMDiffSMul 𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ H N]


omit [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] in
/-- The product of the specified native Lie group models carries its product Lie group. -/
theorem productLieGroup :
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) := by
  let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, VG)) (I' := 𝓘(ℝ, VH))



variable (E₀ E₁ : SmoothFiniteComplexBundle (n := n) M)
  (F₀ F₁ : SmoothFiniteComplexBundle (n := m) N)
  (σ₀ : letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    EquivariantStructure G E₀.Fiber)
  (hσ₀ : σ₀.IsSmooth (n := n) (r := E₀.rank) 𝓘(ℝ, VG))
  (σ₁ : letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    EquivariantStructure G E₁.Fiber)
  (hσ₁ : σ₁.IsSmooth (n := n) (r := E₁.rank) 𝓘(ℝ, VG))
  (τ₀ : letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    EquivariantStructure H F₀.Fiber)
  (hτ₀ : τ₀.IsSmooth (n := m) (r := F₀.rank) 𝓘(ℝ, VH))
  (τ₁ : letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    EquivariantStructure H F₁.Fiber)
  (hτ₁ : τ₁.IsSmooth (n := m) (r := F₁.rank) 𝓘(ℝ, VH))
  (h₀ : SmoothHermitianMetric (n := n) (r := E₀.rank) E₀.Fiber)
  (hh₀Invariant : letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    ∀ (a : G) (x : M) (u v : E₀.Fiber x),
      h₀.pairing (a • x) (σ₀.linearMap a x u) (σ₀.linearMap a x v) =
        h₀.pairing x u v)
  (h₁ : SmoothHermitianMetric (n := n) (r := E₁.rank) E₁.Fiber)
  (hh₁Invariant : letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    ∀ (a : G) (x : M) (u v : E₁.Fiber x),
      h₁.pairing (a • x) (σ₁.linearMap a x u) (σ₁.linearMap a x v) =
        h₁.pairing x u v)
  (k₀ : SmoothHermitianMetric (n := m) (r := F₀.rank) F₀.Fiber)
  (hk₀Invariant : letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    ∀ (a : H) (x : N) (u v : F₀.Fiber x),
      k₀.pairing (a • x) (τ₀.linearMap a x u) (τ₀.linearMap a x v) =
        k₀.pairing x u v)
  (k₁ : SmoothHermitianMetric (n := m) (r := F₁.rank) F₁.Fiber)
  (hk₁Invariant : letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    ∀ (a : H) (x : N) (u v : F₁.Fiber x),
      k₁.pairing (a • x) (τ₁.linearMap a x u) (τ₁.linearMap a x v) =
        k₁.pairing x u v)
  (μ : MeasureTheory.Measure M) (ν : MeasureTheory.Measure N)
  [IsSmoothPositiveMeasure (n := n) μ] [IsSmoothPositiveMeasure (n := m) ν]
  (hμInvariant : ∀ a : G, MeasureTheory.Measure.map (fun x : M ↦ a • x) μ = μ)
  (hνInvariant : ∀ a : H, MeasureTheory.Measure.map (fun x : N ↦ a • x) ν = ν)
  (P : PseudodifferentialOperator (n := n) (r := E₀.rank) (q := E₁.rank)
    E₀.Fiber E₁.Fiber μ 1)
  (Q : PseudodifferentialOperator (n := m) (r := F₀.rank) (q := F₁.rank)
    F₀.Fiber F₁.Fiber ν 1)
  (hPg : P.IsEquivariant 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁)
  (hQg : Q.IsEquivariant 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁)

private theorem exists_product_cutoff_scale
    (approximation homogeneous support index : ℝ)
    (hApproximation : 0 ≤ approximation)
    (hHomogeneous : 0 < homogeneous) (hSupport : 0 < support) (hIndex : 0 < index)
    (hUnit : homogeneous ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ homogeneous ∧ ε ≤ support ∧ ε ≤ 1 ∧ approximation * ε < index := by
  have hdenominator : 0 < approximation + 1 := by positivity
  obtain ⟨ε, hε, hεlt⟩ := exists_between
    (lt_min (lt_min hHomogeneous hSupport) (div_pos hIndex hdenominator))
  have hεH : ε ≤ homogeneous := hεlt.le.trans (min_le_left _ _) |>.trans (min_le_left _ _)
  have hεK : ε ≤ support := hεlt.le.trans (min_le_left _ _) |>.trans (min_le_right _ _)
  have hεI : ε < index / (approximation + 1) := hεlt.trans_le (min_le_right _ _)
  refine ⟨ε, hε, hεH, hεK, hεH.trans hUnit, ?_⟩
  have hmul := (lt_div_iff₀ hdenominator).mp hεI
  nlinarith

private theorem gradedProductL2Operator_isClosed :
    (gradedProductL2Operator h₀ h₁ k₀ k₁ P Q).IsClosed := by
  let Pe := P.metricL2ClosedRealization h₀ h₁
  let Qe := Q.metricL2ClosedRealization k₀ k₁
  have hPc := P.metricL2ClosedRealization_realization h₀ h₁
  have hQc := Q.metricL2ClosedRealization_realization k₀ k₁
  have hDc := gradedTensorOperator_realization Pe Qe hPc.2.2 hQc.2.2 hPc.2.1 hQc.2.1
  let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₁ k₁)
  let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₀ k₁)
  let Cg := Ueven.toContinuousLinearEquiv.prodCongr Uodd.toContinuousLinearEquiv
  rw [LinearPMap.IsClosed, gradedProductL2Operator_graph h₀ h₁ k₀ k₁ P Q]
  exact Cg.toHomeomorph.isClosedMap _ hDc.2.2.1

/-- The product of the original homogeneous classes has the product analytic index. -/
def HasEquivariantHomogeneousSymbolProduct
    (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber)
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (hPprincipal : P.principalSymbol = globalPrincipalSymbolClass E₀.Fiber E₁.Fiber 1
      (C.regularizedSymbol 1 p₀.val p₀.property.1 p₀.property.2))
    (hQprincipal : Q.principalSymbol = globalPrincipalSymbolClass F₀.Fiber F₁.Fiber 1
      (D.regularizedSymbol 1 q₀.val q₀.property.1 q₀.property.2)) : Prop :=
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
      productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
    letI : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI :=
      continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    letI :=
      continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    letI : MeasurableSpace (G × H) := borel (G × H)
    letI : BorelSpace (G × H) := ⟨rfl⟩
    equivariantAnalyticIndexMap (n := n + m) (VG := VG × VH) (G := G × H) (M := M × N)
        (letI : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
           MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
         letI : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
           MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
         letI : MulAction (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
           MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
         letI : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
           MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
         let c := cotangentProductHomeomorph (n := n) (m := m) M N
         equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩
           (cotangentProductHomeomorph_equivariant (n := n) (m := m)
             (VG := VG) (VH := VH) (G := G) (H := H) M N) c.isProperMap
           (equivariantSupportKZeroDifferentGroupExternalProduct
             (G := G) (H := H)
             (X := CotangentTotalSpace (n := n) (M := M))
             (Y := CotangentTotalSpace (n := m) (M := N))
             (equivariantHomogeneousSymbolKClass 𝓘(ℝ, VG) σ₀ σ₁ 1 p₀ hp₀ hp₀Eq)
             (equivariantHomogeneousSymbolKClass 𝓘(ℝ, VH) τ₀ τ₁ 1 q₀ hq₀ hq₀Eq))) =
      representationExternalProduct
        (P.smoothEquivariantAnalyticIndex 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ hPg
          ((P.isElliptic_iff_homogeneous C p₀ hPprincipal).mpr hp₀))
        (Q.smoothEquivariantAnalyticIndex 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ hQg
          ((Q.isElliptic_iff_homogeneous D q₀ hQprincipal).mpr hq₀))

include h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant
  hμInvariant hνInvariant

omit hh₀Invariant hh₁Invariant hk₀Invariant hk₁Invariant hμInvariant hνInvariant in
/-- Fixed auxiliary native sum models and the positive radius preserving the graded graph index. -/
private def HasEquivariantProductCutoffRadius (hP : P.IsElliptic) (hQ : Q.IsElliptic) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
      productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
    letI : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    letI : MeasurableSpace (G × H) := borel (G × H)
    letI : BorelSpace (G × H) := ⟨rfl⟩
    let A₀₀ := externalTensorNativeBundle E₀ F₀
    let A₁₁ := externalTensorNativeBundle E₁ F₁
    let A₁₀ := externalTensorNativeBundle E₁ F₀
    let A₀₁ := externalTensorNativeBundle E₀ F₁
    letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
    letI := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
    letI := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
    let θ₀₀ := externalTensorEquivariantStructure E₀.Fiber F₀.Fiber σ₀ τ₀
    let θ₁₁ := externalTensorEquivariantStructure E₁.Fiber F₁.Fiber σ₁ τ₁
    let θ₁₀ := externalTensorEquivariantStructure E₁.Fiber F₀.Fiber σ₁ τ₀
    let θ₀₁ := externalTensorEquivariantStructure E₀.Fiber F₁.Fiber σ₀ τ₁
    let A : Fin 2 → SmoothFiniteComplexBundle (n := n + m) (M × N) := ![A₀₀, A₁₁]
    let B : Fin 2 → SmoothFiniteComplexBundle (n := n + m) (M × N) := ![A₁₀, A₀₁]
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    ∃ (even : EquivariantMetricSum A₀₀ A₁₁ (V := VG × VH) θ₀₀ θ₁₁)
      (odd : EquivariantMetricSum A₁₀ A₀₁ (V := VG × VH) θ₁₀ θ₀₁)
      (R : (i : Fin 2) → SmoothBundlePresentation (n := n + m) (r := (A i).rank) (A i).Fiber)
      (L : (i : Fin 2) → SmoothBundlePresentation (n := n + m) (r := (B i).rank) (B i).Fiber)
      (_AS : SmoothBundlePresentation (n := n + m) (r := even.bundle.rank) even.bundle.Fiber)
      (_AT : SmoothBundlePresentation (n := n + m) (r := odd.bundle.rank) odd.bundle.Fiber),
      let S := even.bundle
      let T := odd.bundle
      letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
      let extension := gradedProductH1Extension h₀ h₁ k₀ k₁ P Q (R 0) (R 1)
      HasGradedAverageIndexRadiusForMetrics (μ := μ.prod ν) 𝓘(ℝ, VG × VH) S T A B
        even.action even.action_smooth odd.action odd.action_smooth
        even.comparison.linearEquiv even.left_smooth even.right_smooth
        odd.comparison.linearEquiv odd.left_smooth odd.right_smooth
        g₁₀ g₀₁ R L extension
        (representationExternalProduct
          (P.smoothEquivariantAnalyticIndex 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ hPg
            hP)
          (Q.smoothEquivariantAnalyticIndex 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ hQg
            hQ))


omit hh₀Invariant hh₁Invariant hk₀Invariant hk₁Invariant hμInvariant hνInvariant in
private def HasEquivariantProductCutoffRadiusForModels
    (hP : P.IsElliptic) (hQ : Q.IsElliptic) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
      productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
    letI : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    letI : MeasurableSpace (G × H) := borel (G × H)
    letI : BorelSpace (G × H) := ⟨rfl⟩
    let A₀₀ := externalTensorNativeBundle E₀ F₀
    let A₁₁ := externalTensorNativeBundle E₁ F₁
    let A₁₀ := externalTensorNativeBundle E₁ F₀
    let A₀₁ := externalTensorNativeBundle E₀ F₁
    letI := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
    letI := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
    letI := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
    let θ₀₀ := externalTensorEquivariantStructure E₀.Fiber F₀.Fiber σ₀ τ₀
    let θ₁₁ := externalTensorEquivariantStructure E₁.Fiber F₁.Fiber σ₁ τ₁
    let θ₁₀ := externalTensorEquivariantStructure E₁.Fiber F₀.Fiber σ₁ τ₀
    let θ₀₁ := externalTensorEquivariantStructure E₀.Fiber F₁.Fiber σ₀ τ₁
    let A : Fin 2 → SmoothFiniteComplexBundle (n := n + m) (M × N) := ![A₀₀, A₁₁]
    let B : Fin 2 → SmoothFiniteComplexBundle (n := n + m) (M × N) := ![A₁₀, A₀₁]
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    let ht : (i : Fin 2) → SmoothHermitianMetric (n := n + m) (r := (B i).rank) (B i).Fiber :=
      Fin.cases g₁₀ (Fin.cases g₀₁ (fun i ↦ Fin.elim0 i))
    ∀ (even : EquivariantMetricSum A₀₀ A₁₁ (V := VG × VH) θ₀₀ θ₁₁)
      (odd : EquivariantMetricSum A₁₀ A₀₁ (V := VG × VH) θ₁₀ θ₀₁)
      (R : (i : Fin 2) → SmoothBundlePresentation (n := n + m) (r := (A i).rank) (A i).Fiber)
      (L : (i : Fin 2) → SmoothBundlePresentation (n := n + m) (r := (B i).rank) (B i).Fiber)
      (_AS : SmoothBundlePresentation (n := n + m) (r := even.bundle.rank) even.bundle.Fiber)
      (_AT : SmoothBundlePresentation (n := n + m) (r := odd.bundle.rank) odd.bundle.Fiber),
      let S := even.bundle
      let T := odd.bundle
      letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
      let extension := gradedProductH1Extension h₀ h₁ k₀ k₁ P Q (R 0) (R 1)
      HasGradedAverageIndexRadius (μ := μ.prod ν) 𝓘(ℝ, VG × VH) S T A B
        even.action even.action_smooth odd.action odd.action_smooth ht
        even.comparison.linearEquiv even.left_smooth even.right_smooth
        odd.comparison.linearEquiv odd.left_smooth odd.right_smooth R L extension
        (representationExternalProduct
          (P.smoothEquivariantAnalyticIndex 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ hPg
            hP)
          (Q.smoothEquivariantAnalyticIndex 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ hQg
            hQ))


omit hμInvariant hνInvariant [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
private theorem prepares_equivariantProductCutoff
    (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber)
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (kInv : ∀ (a : H) (x : N) (ξ : CotangentFiber (n := m) x),
      k.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨x, ξ⟩).snd = k.length x ξ)
    (p : globalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber 1)
    (q : globalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber 1)
    (hpFixed : ∀ a : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ a p.val = p.val)
    (hqFixed : ∀ a : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ a q.val = q.val)
    (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hpTail : ∀ x ξ, R₁ ≤ g.length x ξ → p.val x ξ = p₀.val x ξ)
    (hqTail : ∀ x ξ, R₂ ≤ k.length x ξ → q.val x ξ = q₀.val x ξ) :
    letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    let hpi := h₀.symbolAdjoint_fixed 𝓘(ℝ, VG) σ₀ σ₁ h₁ hh₀Invariant hh₁Invariant p.val hpFixed
    let hqi := k₀.symbolAdjoint_fixed 𝓘(ℝ, VH) τ₀ τ₁ k₁ hk₀Invariant hk₁Invariant q.val hqFixed
    let hpAdj := fun x ξ u v ↦ (h₀.pairing_adjoint h₁ x (p.val x ξ) u v).symm
    let hqAdj := fun x ξ u v ↦ (k₀.pairing_adjoint k₁ x (q.val x ξ) u v).symm
    let hR₁pos : 0 < R₁ := zero_lt_one.trans_le hR₁
    let hR₂pos : 0 < R₂ := zero_lt_one.trans_le hR₂
    let hpBij (x : M) (ξ : CotangentFiber (n := n) x) (hξ : R₁ ≤ g.length x ξ) :
        Function.Bijective (p.val x ξ) := by
      rw [hpTail x ξ hξ]
      apply hp₀ x ξ
      intro hz
      rw [hz, (g.length_eq_zero_iff x 0).mpr rfl] at hξ
      exact (not_le_of_gt hR₁pos) hξ
    let hqBij (x : N) (ξ : CotangentFiber (n := m) x) (hξ : R₂ ≤ k.length x ξ) :
        Function.Bijective (q.val x ξ) := by
      rw [hqTail x ξ hξ]
      apply hq₀ x ξ
      intro hz
      rw [hz, (k.length_eq_zero_iff x 0).mpr rfl] at hξ
      exact (not_le_of_gt hR₂pos) hξ
    let supportBase := exists_equivariantNativeHermitianSupport_of_tail E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁
        p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq p (h₀.symbolSpaceAdjoint h₁ p)
        q (k₀.symbolSpaceAdjoint k₁ q) hpFixed hpi hqFixed hqi g k gInv kInv
        R₁ R₂ hR₁pos.le hR₂pos.le hpTail hqTail h₀ h₁ k₀ k₁ hpAdj hqAdj
    letI : MeasurableSpace (G × H) := borel (G × H)
    letI : BorelSpace (G × H) := ⟨rfl⟩
    let homogeneousBase := exists_gradedProductCutoff_ellipticHomogeneous_average (μ := μ) (ν := ν)
        E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁
        C D g k gInv kInv h₀ h₁ k₀ k₁ p q p₀ q₀ hp₀ hq₀
        R₁ R₂ hR₁pos hR₂pos hpTail hqTail hpFixed hpi hqFixed hqi
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
      productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
    letI : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI :=
      continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    letI :=
      continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    let νG := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (G × H))
    letI : IsProbabilityMeasure νG := ⟨Measure.haarMeasure_self⟩
    let classBase := exists_gradedCutoff_average_kClass_eq E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁
        p.val (h₀.symbolSpaceAdjoint h₁ p).val q.val (k₀.symbolSpaceAdjoint k₁ q).val
        hpFixed hpi hqFixed hqi C D g k gInv kInv h₀ h₁ k₀ k₁ hpAdj hqAdj
        R₁ R₂ hR₁pos hR₂pos hpBij hqBij νG
    (type_of% supportBase) ∧ (type_of% homogeneousBase) ∧ (type_of% classBase) := by
  intro hpi hqi hpAdj hqAdj hR₁pos hR₂pos hpBij hqBij supportBase homogeneousBase νG classBase
  exact ⟨supportBase, homogeneousBase, classBase⟩

omit hh₀Invariant hh₁Invariant hk₀Invariant hk₁Invariant hμInvariant hνInvariant in
private def HasEquivariantProductFromCutoffRadius : Prop :=
    ∀ (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber)
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (hPprincipal : P.principalSymbol = globalPrincipalSymbolClass E₀.Fiber E₁.Fiber 1
      (C.regularizedSymbol 1 p₀.val p₀.property.1 p₀.property.2))
    (hQprincipal : Q.principalSymbol = globalPrincipalSymbolClass F₀.Fiber F₁.Fiber 1
      (D.regularizedSymbol 1 q₀.val q₀.property.1 q₀.property.2))
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (_gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (_kInv : ∀ (a : H) (x : N) (ξ : CotangentFiber (n := m) x),
      k.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨x, ξ⟩).snd = k.length x ξ)
    (p : globalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber 1)
    (q : globalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber 1)
    (_hpFixed : ∀ a : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ a p.val = p.val)
    (_hqFixed : ∀ a : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ a q.val = q.val)
    (R₁ R₂ : ℝ) (_hR₁ : 1 ≤ R₁) (_hR₂ : 1 ≤ R₂)
    (_hpTail : ∀ x ξ, R₁ ≤ g.length x ξ → p.val x ξ = p₀.val x ξ)
    (_hqTail : ∀ x ξ, R₂ ≤ k.length x ξ → q.val x ξ = q₀.val x ξ)
    (_approximation : HasGradedProductH1CutoffApproximation h₀ h₁ k₀ k₁ P Q p q C D)
    (_radius : HasEquivariantProductCutoffRadius
      E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ h₁ k₀ k₁ μ ν P Q hPg hQg
      ((P.isElliptic_iff_homogeneous C p₀ hPprincipal).mpr hp₀)
      ((Q.isElliptic_iff_homogeneous D q₀ hQprincipal).mpr hq₀)),
    HasEquivariantHomogeneousSymbolProduct E₀ E₁ F₀ F₁
      σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ μ ν P Q hPg hQg
      C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal

omit hμInvariant hνInvariant in
private def HasEquivariantProductFromPreparedCutoffRadius : Prop :=
    ∀ (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber)
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (hPprincipal : P.principalSymbol = globalPrincipalSymbolClass E₀.Fiber E₁.Fiber 1
      (C.regularizedSymbol 1 p₀.val p₀.property.1 p₀.property.2))
    (hQprincipal : Q.principalSymbol = globalPrincipalSymbolClass F₀.Fiber F₁.Fiber 1
      (D.regularizedSymbol 1 q₀.val q₀.property.1 q₀.property.2))
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (kInv : ∀ (a : H) (x : N) (ξ : CotangentFiber (n := m) x),
      k.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨x, ξ⟩).snd = k.length x ξ)
    (p : globalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber 1)
    (q : globalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber 1)
    (hpFixed : ∀ a : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ a p.val = p.val)
    (hqFixed : ∀ a : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ a q.val = q.val)
    (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hpTail : ∀ x ξ, R₁ ≤ g.length x ξ → p.val x ξ = p₀.val x ξ)
    (hqTail : ∀ x ξ, R₂ ≤ k.length x ξ → q.val x ξ = q₀.val x ξ)
    (_approximation : HasGradedProductH1CutoffApproximation h₀ h₁ k₀ k₁ P Q p q C D)
    (_radius : HasEquivariantProductCutoffRadius
      E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ h₁ k₀ k₁ μ ν P Q hPg hQg
      ((P.isElliptic_iff_homogeneous C p₀ hPprincipal).mpr hp₀)
      ((Q.isElliptic_iff_homogeneous D q₀ hQprincipal).mpr hq₀)),
    let inputs := prepares_equivariantProductCutoff
      (E₀ := E₀) (E₁ := E₁) (F₀ := F₀) (F₁ := F₁)
      (σ₀ := σ₀) (σ₁ := σ₁) (τ₀ := τ₀) (τ₁ := τ₁)
      (h₀ := h₀) (hh₀Invariant := hh₀Invariant) (h₁ := h₁) (hh₁Invariant := hh₁Invariant)
      (k₀ := k₀) (hk₀Invariant := hk₀Invariant) (k₁ := k₁) (hk₁Invariant := hk₁Invariant)
      (μ := μ) (ν := ν) C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq g k gInv kInv
      p q hpFixed hqFixed R₁ R₂ hR₁ hR₂ hpTail hqTail
    let symbolForScale := exists_gradedProductCutoff_globalSymbol (μ := μ) (ν := ν)
      E₀ E₁ F₀ F₁ C D p q h₀ h₁ k₀ k₁
    (type_of% inputs) → (type_of% symbolForScale) →
    HasEquivariantHomogeneousSymbolProduct E₀ E₁ F₀ F₁
      σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ μ ν P Q hPg hQg
      C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal

omit hμInvariant hνInvariant [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] in
private theorem equivariantAnalyticIndexMap_externalProduct_of_prepared_cutoff_radius :
    HasEquivariantProductFromPreparedCutoffRadius E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg := by
  delta HasEquivariantProductFromPreparedCutoffRadius
  intro C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal g k gInv kInv p q hpFixed hqFixed
    R₁ R₂ hR₁ hR₂ hpTail hqTail approximation radius _ _ inputs symbolForScale
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  obtain ⟨supportBase, homogeneousBase, classBase⟩ := inputs
  let : MeasurableSpace (G × H) := borel (G × H)
  let : BorelSpace (G × H) := ⟨rfl⟩
  let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  let : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
    productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
  let : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  let :=
    continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  let := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  let :=
    continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  let A₀₀ := externalTensorNativeBundle E₀ F₀
  let A₁₁ := externalTensorNativeBundle E₁ F₁
  let A₁₀ := externalTensorNativeBundle E₁ F₀
  let A₀₁ := externalTensorNativeBundle E₀ F₁
  let A := ![A₀₀, A₁₁]
  let B := ![A₁₀, A₀₁]
  delta HasEquivariantHomogeneousSymbolProduct
  obtain ⟨even, odd, R, L, AS, AT, hIndexRadius⟩ := radius
  let S := even.bundle
  let T := odd.bundle
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
  let := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
  let := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
  let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
  let σ := even.action
  let τ := odd.action
  have hσ := even.action_smooth
  have hτ := odd.action_smooth
  have compareAveraged := equivariantIndex_eq_of_averaged_symbol (V := VG × VH)
    S T σ τ hσ hτ (μ.prod ν)
  let e := even.comparison
  let f := odd.comparison
  have he := even.equivariant
  have hf := odd.equivariant
  have he₀ := even.left_smooth
  have he₁ := even.right_smooth
  have hf₀ := odd.left_smooth
  have hf₁ := odd.right_smooth
  have matrixForBlocks := exists_gradedBundlePseudodifferentialOperator (μ := μ.prod ν) (m := 1)
    S T A B
    e.linearEquiv f.linearEquiv he₀ he₁ hf₀ hf₁
  obtain ⟨h, hh⟩ := exists_invariant_smoothCotangentMetric
    (G := G × H) (n := n + m) (M := M × N) 𝓘(ℝ, VG × VH)
  have hInv (z : G × H) (x : M × N) (ξ : CotangentFiber (n := n + m) x) :
      h.length (z • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M × N)
        𝓘(ℝ, VG × VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞ z) ⟨x, ξ⟩).snd =
          h.length x ξ := congrArg Real.sqrt (hh z x ξ ξ)
  have approx := approximation (R 0) (R 1) (L 0) (L 1)
  have cutoffIndex := HasGradedAverageIndexRadiusForMetrics.with_cutoff_approximation
    (μ := μ.prod ν) 𝓘(ℝ, VG × VH) S T A B σ hσ τ hτ
    e.linearEquiv he₀ he₁ f.linearEquiv hf₀ hf₁
    (externalTensorMetric h₁ k₀) (externalTensorMetric h₀ k₁) R L
    (gradedProductH1Extension h₀ h₁ k₀ k₁ P Q (R 0) (R 1)) _ approx hIndexRadius
  obtain ⟨cApprox, δI, hcApprox, hδI, hCutoffIndex⟩ := cutoffIndex
  -- The same native sum identifications compare both the uncut and the averaged support triples.
  have heCov (z : G × H) (x : M × N) v :
      σ.linearMap z x (e.linearEquiv x v) = e.linearEquiv (z • x)
        (TensorProduct.map (σ₀.linearMap z.1 x.1) (τ₀.linearMap z.2 x.2) v.1,
          TensorProduct.map (σ₁.linearMap z.1 x.1) (τ₁.linearMap z.2 x.2) v.2) :=
    (he z x v).symm
  have hfCov (z : G × H) (x : M × N) v :
      τ.linearMap z x (f.linearEquiv x v) = f.linearEquiv (z • x)
        (TensorProduct.map (σ₁.linearMap z.1 x.1) (τ₀.linearMap z.2 x.2) v.1,
          TensorProduct.map (σ₀.linearMap z.1 x.1) (τ₁.linearMap z.2 x.2) v.2) :=
    (hf z x v).symm
  have supportData := supportBase S T σ τ e.linearEquiv f.linearEquiv
    he₀ he₁ hf₀ hf₁ heCov hfCov
  obtain ⟨d, hd, hdBoundary, hdProduct⟩ := supportData
  have homogeneousData := homogeneousBase S T σ τ e.linearEquiv f.linearEquiv
    heCov hfCov hσ hτ
  obtain ⟨δH, hδH, hδHone, hHomogeneous⟩ := homogeneousData
  have classData := classBase S T σ τ e.linearEquiv f.linearEquiv heCov hfCov hσ hτ
  obtain ⟨δK, hδK, _, hKClass⟩ := classData
  -- One positive cutoff parameter satisfies the index, ellipticity, and support thresholds.
  obtain ⟨ε, hε, hεH, hεK, hεone, herr⟩ :=
    exists_product_cutoff_scale cApprox δH δK δI hcApprox hδH hδK hδI hδHone
  have classAtCutoff := hKClass ε hε hεK
  have hSymbol := symbolForScale ε hε
  have symbolForModels := hSymbol S T e.linearEquiv f.linearEquiv he₀ he₁ hf₀ hf₁
  obtain ⟨U, V, W, Z, hU, hV, hW, hZ, indexAtBlocks⟩ :=
    hCutoffIndex ε hε hεone herr
  have matrixData := matrixForBlocks U V W Z R L AS AT 1 0 (by norm_num)
  obtain ⟨K, hK, _⟩ := matrixData
  have indexAtCutoff := indexAtBlocks K hK
  have symbolData := symbolForModels U V W Z K hK
    (by rw [Fintype.sum_prod_type]; exact hU)
    (by rw [Fintype.sum_prod_type]; exact hV)
    (by rw [Fintype.sum_prod_type]; exact hW)
    (by rw [Fintype.sum_prod_type]; exact hZ)
  obtain ⟨a, haK, ha⟩ := symbolData
  have classAtSymbol := classAtCutoff a (fun x ξ v ↦ ha x ξ v.1 v.2)
  have averageData := hHomogeneous ε hε hεH K a haK ha h hInv
  obtain ⟨Rb, hRb, b, hb, hbTail, hbEq, hbPrincipal, hbElliptic⟩ := averageData
  have hAverage := classAtSymbol h hInv Rb hRb b hb hbEq hbTail d hd hdBoundary
  have hProduct := hAverage.symm.trans hdProduct
  have hIndex := indexAtCutoff hbElliptic
  refine Eq.trans ?_ hIndex
  refine Eq.trans (congrArg (equivariantAnalyticIndexMap (n := n + m)
    (VG := VG × VH) (G := G × H) (M := M × N)) hProduct.symm) ?_
  exact compareAveraged K b hb hbEq hbPrincipal hbElliptic _ rfl _ rfl

omit hμInvariant hνInvariant [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] in
private theorem equivariantAnalyticIndexMap_externalProduct_of_cutoff_radius :
    HasEquivariantProductFromCutoffRadius E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ h₁ k₀ k₁ μ ν P Q hPg hQg := by
  delta HasEquivariantProductFromCutoffRadius
  intro C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal g k gInv kInv p q hpFixed hqFixed
    R₁ R₂ hR₁ hR₂ hpTail hqTail approximation radius
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  have inputs := prepares_equivariantProductCutoff
    (E₀ := E₀) (E₁ := E₁) (F₀ := F₀) (F₁ := F₁)
    (σ₀ := σ₀) (σ₁ := σ₁) (τ₀ := τ₀) (τ₁ := τ₁)
    (h₀ := h₀) (hh₀Invariant := hh₀Invariant) (h₁ := h₁) (hh₁Invariant := hh₁Invariant)
    (k₀ := k₀) (hk₀Invariant := hk₀Invariant) (k₁ := k₁) (hk₁Invariant := hk₁Invariant)
    (μ := μ) (ν := ν) C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq g k gInv kInv
    p q hpFixed hqFixed R₁ R₂ hR₁ hR₂ hpTail hqTail
  have symbolForScale := exists_gradedProductCutoff_globalSymbol (μ := μ) (ν := ν)
    E₀ E₁ F₀ F₁ C D p q h₀ h₁ k₀ k₁
  exact equivariantAnalyticIndexMap_externalProduct_of_prepared_cutoff_radius
    E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ hh₀Invariant h₁ hh₁Invariant
    k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg
    C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal g k gInv kInv p q hpFixed hqFixed
    R₁ R₂ hR₁ hR₂ hpTail hqTail approximation radius inputs symbolForScale


omit hμInvariant hνInvariant in
private def HasEquivariantProductRadiusFromNative : Prop :=
  ∀ (hP : P.IsElliptic) (hQ : Q.IsElliptic)
    (_hNative : HasGradedProductL2NativeIndex
      E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ),
    HasEquivariantProductCutoffRadiusForModels
      E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ h₁ k₀ k₁ μ ν P Q hPg hQg hP hQ

omit hμInvariant hνInvariant [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH] in
private theorem equivariantProductCutoffRadius_for_models :
    HasEquivariantProductRadiusFromNative E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg := by
  delta HasEquivariantProductRadiusFromNative
  intro hP hQ hNative
  have packed := HasGradedProductL2NativeIndex.pack
    E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ hh₀Invariant h₁ hh₁Invariant
    k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ hNative
  have productClosed := gradedProductL2Operator_isClosed E₀ E₁ F₀ F₁ h₀ h₁ k₀ k₁ μ ν P Q
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  let : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
    productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
  let : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  let : MeasurableSpace (G × H) := borel (G × H)
  let : BorelSpace (G × H) := ⟨rfl⟩
  unfold HasGradedProductNativeGraphData at packed
  obtain ⟨hμν, graphData⟩ := packed
  delta HasEquivariantProductCutoffRadiusForModels
  intro A₀₀ A₁₁ A₁₀ A₀₁
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
  let := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
  let := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
  intro θ₀₀ θ₁₁ θ₁₀ θ₀₁ A B g₁₀ g₀₁ ht even odd R L AS AT
  let g₀₀ := externalTensorMetric h₀ k₀
  let g₁₁ := externalTensorMetric h₁ k₁
  have hg₀₀ := externalTensorMetric_invariant E₀.Fiber F₀.Fiber σ₀ τ₀ h₀ k₀
    hh₀Invariant hk₀Invariant
  have hg₁₁ := externalTensorMetric_invariant E₁.Fiber F₁.Fiber σ₁ τ₁ h₁ k₁
    hh₁Invariant hk₁Invariant
  have hg₁₀ := externalTensorMetric_invariant E₁.Fiber F₀.Fiber σ₁ τ₀ h₁ k₀
    hh₁Invariant hk₀Invariant
  have hg₀₁ := externalTensorMetric_invariant E₀.Fiber F₁.Fiber σ₀ τ₁ h₀ k₁
    hh₀Invariant hk₁Invariant
  let Dg := gradedProductL2Operator h₀ h₁ k₀ k₁ P Q
  have hDg := productClosed
  let index := representationExternalProduct
    (P.smoothEquivariantAnalyticIndex 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ hPg hP)
    (Q.smoothEquivariantAnalyticIndex 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ hQg hQ)
  have hθ₀₀ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₀.Fiber σ₀ τ₀ hσ₀ hτ₀
  have hθ₁₁ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₁.Fiber σ₁ τ₁ hσ₁ hτ₁
  have hθ₁₀ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₀.Fiber σ₁ τ₀ hσ₁ hτ₀
  have hθ₀₁ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₁.Fiber σ₀ τ₁ hσ₀ hτ₁
  exact equivariantMetricSum_graphRadius_of_native (V := VG × VH) (μ.prod ν)
    A₀₀ A₁₁ A₁₀ A₀₁ θ₀₀ θ₁₁ θ₁₀ θ₀₁ hθ₀₀ hθ₁₁ hθ₁₀ hθ₀₁ even odd
    g₀₀ g₁₁ g₁₀ g₀₁ hg₀₀ hg₁₁ hg₁₀ hg₀₁ hμν Dg hDg
    (gradedProductH1Extension h₀ h₁ k₀ k₁ P Q) index graphData R L AS AT


omit hμInvariant hνInvariant [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH] in
private theorem exists_equivariantProductCutoffRadius (hP : P.IsElliptic) (hQ : Q.IsElliptic)
    (hNative : HasGradedProductL2NativeIndex
      E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ) :
    HasEquivariantProductCutoffRadius
      E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ h₁ k₀ k₁ μ ν P Q hPg hQg hP hQ := by
  have radius := equivariantProductCutoffRadius_for_models
    E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ hh₀Invariant h₁ hh₁Invariant
    k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ hNative
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  let : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) :=
    productLieGroup (VG := VG) (VH := VH) (G := G) (H := H)
  let : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  let : MeasurableSpace (G × H) := borel (G × H)
  let : BorelSpace (G × H) := ⟨rfl⟩
  let A₀₀ := externalTensorNativeBundle E₀ F₀
  let θ₀₀ := externalTensorEquivariantStructure E₀.Fiber F₀.Fiber σ₀ τ₀
  let hθ₀₀ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₀.Fiber
    σ₀ τ₀ hσ₀ hτ₀
  let A₁₁ := externalTensorNativeBundle E₁ F₁
  let θ₁₁ := externalTensorEquivariantStructure E₁.Fiber F₁.Fiber σ₁ τ₁
  let hθ₁₁ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₁.Fiber
    σ₁ τ₁ hσ₁ hτ₁
  let A₁₀ := externalTensorNativeBundle E₁ F₀
  let θ₁₀ := externalTensorEquivariantStructure E₁.Fiber F₀.Fiber σ₁ τ₀
  let hθ₁₀ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₀.Fiber
    σ₁ τ₀ hσ₁ hτ₀
  let A₀₁ := externalTensorNativeBundle E₀ F₁
  let θ₀₁ := externalTensorEquivariantStructure E₀.Fiber F₁.Fiber σ₀ τ₁
  let hθ₀₁ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₁.Fiber
    σ₀ τ₁ hσ₀ hτ₁
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₀.rank)) A₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₁.rank)) A₁₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₁₀.rank)) A₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin A₀₁.rank)) A₀₁.Fiber
  let := sumTopology (E := A₀₀.Fiber) (F := A₁₁.Fiber)
  let := sumTopology (E := A₁₀.Fiber) (F := A₀₁.Fiber)
  let even := Classical.choice (exists_equivariantMetricSum A₀₀ A₁₁ θ₀₀ θ₁₁ hθ₀₀ hθ₁₁)
  let odd := Classical.choice (exists_equivariantMetricSum A₁₀ A₀₁ θ₁₀ θ₀₁ hθ₁₀ hθ₀₁)
  let S := even.bundle
  let T := odd.bundle
  let A : Fin 2 → SmoothFiniteComplexBundle (n := n + m) (M × N) := ![A₀₀, A₁₁]
  let B : Fin 2 → SmoothFiniteComplexBundle (n := n + m) (M × N) := ![A₁₀, A₀₁]
  let R : (i : Fin 2) → SmoothBundlePresentation (n := n + m) (r := (A i).rank) (A i).Fiber :=
    fun i ↦ Classical.choice (nonempty_smoothBundlePresentation (E := (A i).Fiber))
  let L : (i : Fin 2) → SmoothBundlePresentation (n := n + m) (r := (B i).rank) (B i).Fiber :=
    fun i ↦ Classical.choice (nonempty_smoothBundlePresentation (E := (B i).Fiber))
  let AS : SmoothBundlePresentation (n := n + m) (r := S.rank) S.Fiber :=
    Classical.choice (nonempty_smoothBundlePresentation (E := S.Fiber))
  let AT : SmoothBundlePresentation (n := n + m) (r := T.rank) T.Fiber :=
    Classical.choice (nonempty_smoothBundlePresentation (E := T.Fiber))
  have hIndexRadius := radius even odd R L AS AT
  let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
  let g₁₀ := externalTensorMetric h₁ k₀
  let g₀₁ := externalTensorMetric h₀ k₁
  let ht : (i : Fin 2) → SmoothHermitianMetric (n := n + m) (r := (B i).rank) (B i).Fiber :=
    Fin.cases g₁₀ (Fin.cases g₀₁ (fun i ↦ Fin.elim0 i))
  let extension := gradedProductH1Extension h₀ h₁ k₀ k₁ P Q (R 0) (R 1)
  have hg₁₀ : ht 0 = g₁₀ := rfl
  have hg₀₁ : ht 1 = g₀₁ := rfl
  refine ⟨even, odd, R, L, AS, AT, ?_⟩
  exact HasGradedAverageIndexRadius.for_metrics (μ := μ.prod ν) 𝓘(ℝ, VG × VH) S T A B
    even.action even.action_smooth odd.action odd.action_smooth ht
    even.comparison.linearEquiv even.left_smooth even.right_smooth
    odd.comparison.linearEquiv odd.left_smooth odd.right_smooth
    g₁₀ g₀₁ hg₁₀ hg₀₁ (C := R) (H := L) (T := extension) extension HEq.rfl hIndexRadius

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
private theorem equivariantAnalyticIndexMap_externalProduct_of_full_tails
    (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber)
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (hPprincipal : P.principalSymbol = globalPrincipalSymbolClass E₀.Fiber E₁.Fiber 1
      (C.regularizedSymbol 1 p₀.val p₀.property.1 p₀.property.2))
    (hQprincipal : Q.principalSymbol = globalPrincipalSymbolClass F₀.Fiber F₁.Fiber 1
      (D.regularizedSymbol 1 q₀.val q₀.property.1 q₀.property.2))
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (kInv : ∀ (a : H) (x : N) (ξ : CotangentFiber (n := m) x),
      k.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨x, ξ⟩).snd = k.length x ξ)
    (p : globalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber 1)
    (q : globalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber 1)
    (hpFixed : ∀ a : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ a p.val = p.val)
    (hqFixed : ∀ a : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ a q.val = q.val)
    (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hpTail : ∀ x ξ, R₁ ≤ g.length x ξ → p.val x ξ = p₀.val x ξ)
    (hqTail : ∀ x ξ, R₂ ≤ k.length x ξ → q.val x ξ = q₀.val x ξ)
    (hp : P.principalSymbol = globalPrincipalSymbolClass E₀.Fiber E₁.Fiber 1 p)
    (hq : Q.principalSymbol = globalPrincipalSymbolClass F₀.Fiber F₁.Fiber 1 q) :
    HasEquivariantHomogeneousSymbolProduct E₀ E₁ F₀ F₁
      σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ μ ν P Q hPg hQg
      C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  have hP : P.IsElliptic := (P.isElliptic_iff_homogeneous C p₀ hPprincipal).mpr hp₀
  have hQ : Q.IsElliptic := (Q.isElliptic_iff_homogeneous D q₀ hQprincipal).mpr hq₀
  -- The graph index and norm approximation share the four original metrics and both measures.
  have hNative := exists_gradedProductL2Operator_native_index
    E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
    h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant
    μ ν hμInvariant hνInvariant P Q hPg hQg hP hQ
  have hApprox := exists_gradedProductH1_cutoff_approximation h₀ h₁ k₀ k₁ P Q p q hp hq C D
  have radius := exists_equivariantProductCutoffRadius E₀ E₁ F₀ F₁
    σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant
    μ ν P Q hPg hQg hP hQ hNative
  exact equivariantAnalyticIndexMap_externalProduct_of_cutoff_radius E₀ E₁ F₀ F₁
    σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant
    μ ν P Q hPg hQg C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal
    g k gInv kInv p q hpFixed hqFixed R₁ R₂ hR₁ hR₂ hpTail hqTail hApprox
    radius


-- Retain the same factor operators, native sums, cutoff, and averaged principal symbol.
/-- Two actual homogeneous elliptic realizations satisfy the full original product formula. -/
theorem equivariantAnalyticIndexMap_externalProduct_of_homogeneous
    (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber)
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (hPprincipal : P.principalSymbol = globalPrincipalSymbolClass E₀.Fiber E₁.Fiber 1
      (C.regularizedSymbol 1 p₀.val p₀.property.1 p₀.property.2))
    (hQprincipal : Q.principalSymbol = globalPrincipalSymbolClass F₀.Fiber F₁.Fiber 1
      (D.regularizedSymbol 1 q₀.val q₀.property.1 q₀.property.2)) :
    HasEquivariantHomogeneousSymbolProduct E₀ E₁ F₀ F₁
      σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ μ ν P Q hPg hQg
      C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  -- Invariant metrics control the original homogeneous tails without changing either class.
  let metricG := exists_invariant_smoothCotangentMetric (G := G) (n := n) (M := M) 𝓘(ℝ, VG)
  let metricH := exists_invariant_smoothCotangentMetric (G := H) (n := m) (M := N) 𝓘(ℝ, VH)
  let g := metricG.choose
  let k := metricH.choose
  have hg := metricG.choose_spec
  have hk := metricH.choose_spec
  have gInv (a : G) (x : M) (ξ : CotangentFiber (n := n) x) :
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ :=
    congrArg Real.sqrt (hg a x ξ ξ)
  have kInv (a : H) (x : N) (ξ : CotangentFiber (n := m) x) :
      k.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨x, ξ⟩).snd = k.length x ξ :=
    congrArg Real.sqrt (hk a x ξ ξ)
  obtain ⟨p, hpFixed, ⟨R₁, hR₁, hpTail⟩, hpClass⟩ :=
    C.exists_invariant_fullSymbol_eq_at_infinity 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ p₀ hp₀Eq g gInv
  obtain ⟨q, hqFixed, ⟨R₂, hR₂, hqTail⟩, hqClass⟩ :=
    D.exists_invariant_fullSymbol_eq_at_infinity 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ q₀ hq₀Eq k kInv
  have hp := hPprincipal.trans hpClass.symm
  have hq := hQprincipal.trans hqClass.symm
  exact equivariantAnalyticIndexMap_externalProduct_of_full_tails E₀ E₁ F₀ F₁
    σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁ h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant
    μ ν hμInvariant hνInvariant P Q hPg hQg C D p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq hPprincipal hQprincipal
    g k gInv kInv p q hpFixed hqFixed R₁ R₂ hR₁ hR₂ hpTail hqTail hp hq

end AtiyahSinger
