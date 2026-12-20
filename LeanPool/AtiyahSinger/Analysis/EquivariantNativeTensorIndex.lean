/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.RepresentationExternalProduct
public import LeanPool.AtiyahSinger.Analysis.EquivariantClosedKernelRepresentations
public import LeanPool.AtiyahSinger.Analysis.EquivariantExternalTensorL2
public import LeanPool.AtiyahSinger.Analysis.EquivariantGeometricTensorFredholm

/-!
# The actual independent-group tensor index on the native graph

Public module ID: M0542.

The specified factor operators determine their original closed kernel and
adjoint-kernel representations. Their independent actions, transported by
the original external tensor L² unitaries, determine the full geometric
graph index. This retains the actual H¹ domain and computes the external
product in the representation ring, including empty and
zero-dimensional cases.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff


private structure WithLpProductRepresentation {G V W : Type*}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : G →* (V ≃ₗᵢ[ℂ] V)) (b : G →* (W ≃ₗᵢ[ℂ] W)) where
  representation : ContRepresentation ℂ G (WithLp 2 (V × W))
  continuous_apply : Continuous (fun p : G × WithLp 2 (V × W) ↦ representation p.1 p.2)
  isometricRepresentation : G →* (WithLp 2 (V × W) ≃ₗᵢ[ℂ] WithLp 2 (V × W))
  isometric_apply : ∀ g v, isometricRepresentation g v = representation g v
  apply_eq : ∀ g v, representation g v =
    WithLp.toLp 2 (a g (WithLp.ofLp v).1, b g (WithLp.ofLp v).2)

/-- Isometric linear component actions induce a jointly continuous action on their ℓ² sum. -/
private def contRepresentation_withLp {G V W : Type*}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : G →* (V ≃ₗᵢ[ℂ] V)) (b : G →* (W ≃ₗᵢ[ℂ] W))
    (ha : Continuous (fun p : G × V ↦ a p.1 p.2))
    (hb : Continuous (fun p : G × W ↦ b p.1 p.2)) : WithLpProductRepresentation a b := by
  let I : G →* (WithLp 2 (V × W) ≃ₗᵢ[ℂ] WithLp 2 (V × W)) := {
    toFun := fun g ↦ (a g).withLpProdCongr 2 (b g)
    map_one' := by
      ext v
      apply WithLp.ofLp_injective
      change (a 1 (WithLp.ofLp v).1, b 1 (WithLp.ofLp v).2) = WithLp.ofLp v
      rw [map_one, map_one]
      rfl
    map_mul' := by
      intro g h
      ext v
      apply WithLp.ofLp_injective
      change (a (g * h) (WithLp.ofLp v).1, b (g * h) (WithLp.ofLp v).2) =
        (a g (a h (WithLp.ofLp v).1), b g (b h (WithLp.ofLp v).2))
      rw [map_mul, map_mul]
      rfl }
  let ρ : ContRepresentation ℂ G (WithLp 2 (V × W)) := ⟨{
    toFun := fun g ↦ (I g).toLinearIsometry.toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro v
      change I 1 v = v
      rw [map_one]
      rfl
    map_mul' := by
      intro g h
      apply ContinuousLinearMap.ext
      intro v
      change I (g * h) v = I g (I h v)
      rw [map_mul]
      rfl }⟩
  have hc : Continuous (fun p : G × WithLp 2 (V × W) ↦ ρ p.1 p.2) := by
    have hp : Continuous (fun p : G × WithLp 2 (V × W) ↦ WithLp.ofLp p.2) :=
      (WithLp.prod_continuous_ofLp 2 V W).comp continuous_snd
    exact (WithLp.prod_continuous_toLp 2 V W).comp
      ((ha.comp (continuous_fst.prodMk hp.fst)).prodMk
        (hb.comp (continuous_fst.prodMk hp.snd)))
  exact ⟨ρ, hc, I, (fun _ _ ↦ rfl), fun _ _ ↦ rfl⟩

private theorem finiteRepresentationClass_gradedProduct
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (κ₀ κ₁ : FiniteContinuousRepresentation G) (χ₀ χ₁ : FiniteContinuousRepresentation H) :
    let restrictG := ContinuousMonoidHom.fst G H
    let restrictH := ContinuousMonoidHom.snd G H
    let even := ((κ₀.restrict restrictG).tensor (χ₀.restrict restrictH)).directSum
      ((κ₁.restrict restrictG).tensor (χ₁.restrict restrictH))
    let odd := ((κ₁.restrict restrictG).tensor (χ₀.restrict restrictH)).directSum
      ((κ₀.restrict restrictG).tensor (χ₁.restrict restrictH))
    finiteRepresentationClass even - finiteRepresentationClass odd =
      representationExternalProduct
        (finiteRepresentationClass κ₀ - finiteRepresentationClass κ₁)
        (finiteRepresentationClass χ₀ - finiteRepresentationClass χ₁) := by
  dsimp only
  rw [finiteRepresentationClass_directSum, finiteRepresentationClass_directSum]
  simp only [map_sub, AddMonoidHom.sub_apply, representationExternalProduct_finiteClass]
  abel

/-- The external tensor product with its original native smooth bundle structures. -/
@[instance_reducible] def externalTensorNativeBundle {n m : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
    (E : SmoothFiniteComplexBundle (n := n) M)
    (F : SmoothFiniteComplexBundle (n := m) N) :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    SmoothFiniteComplexBundle (n := n + m) (M × N) := by
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := externalTensorFiberNormedAddCommGroup (r := E.rank) (s := F.rank) E.Fiber F.Fiber
  let := externalTensorFiberNormedSpace (r := E.rank) (s := F.rank) E.Fiber F.Fiber
  let := externalTensorTopology (r := E.rank) (s := F.rank) E.Fiber F.Fiber
  let := externalTensorFiberBundle (n := n) (m := m) (r := E.rank) (s := F.rank)
    E.Fiber F.Fiber
  let := externalTensorVectorBundle (n := n) (m := m) (r := E.rank) (s := F.rank)
    E.Fiber F.Fiber
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E.rank) (s := F.rank)
    E.Fiber F.Fiber
  exact { rank := E.rank * F.rank, Fiber := externalTensorFiber E.Fiber F.Fiber }

/-- The four native actions and the Fredholm value on each original presentation. -/
structure GradedNativeGraphData {d : ℕ} {X G : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group G] [TopologicalSpace G]
    (μ : MeasureTheory.Measure X) [IsSmoothPositiveMeasure (n := d) μ]
    (A₀ A₁ B₀ B₁ : SmoothFiniteComplexBundle (n := d) X)
    (s₀ : SmoothHermitianMetric (n := d) (r := A₀.rank) A₀.Fiber)
    (s₁ : SmoothHermitianMetric (n := d) (r := A₁.rank) A₁.Fiber)
    (t₀ : SmoothHermitianMetric (n := d) (r := B₀.rank) B₀.Fiber)
    (t₁ : SmoothHermitianMetric (n := d) (r := B₁.rank) B₁.Fiber)
    (R₀ : ContRepresentation ℂ G (s₀.L2SectionSpace μ))
    (R₁ : ContRepresentation ℂ G (s₁.L2SectionSpace μ))
    (S₀ : ContRepresentation ℂ G (t₀.L2SectionSpace μ))
    (S₁ : ContRepresentation ℂ G (t₁.L2SectionSpace μ))
    (D : WithLp 2 (s₀.L2SectionSpace μ × s₁.L2SectionSpace μ) →ₗ.[ℂ]
      WithLp 2 (t₀.L2SectionSpace μ × t₁.L2SectionSpace μ))
    (extension : ∀ (C₀ : SmoothBundlePresentation (n := d) (r := A₀.rank) A₀.Fiber)
      (C₁ : SmoothBundlePresentation (n := d) (r := A₁.rank) A₁.Fiber),
      WithLp 2 (C₀.SobolevSpace 1 × C₁.SobolevSpace 1) →L[ℂ]
        WithLp 2 (t₀.L2SectionSpace μ × t₁.L2SectionSpace μ))
    (index : RepresentationGrothendieckGroup G) where
  /-- The direct-sum domain action. -/
  ρ : ContRepresentation ℂ G (WithLp 2 (s₀.L2SectionSpace μ × s₁.L2SectionSpace μ))
  /-- The direct-sum target action. -/
  τ : ContRepresentation ℂ G (WithLp 2 (t₀.L2SectionSpace μ × t₁.L2SectionSpace μ))
  /-- The domain action is jointly continuous. -/
  continuous_source : Continuous (fun p : G × _ ↦ ρ p.1 p.2)
  /-- The target action is jointly continuous. -/
  continuous_target : Continuous (fun p : G × _ ↦ τ p.1 p.2)
  /-- The original two component actions on the domain. -/
  source_apply : ∀ a v, ρ a v = WithLp.toLp 2
    (R₀ a (WithLp.ofLp v).1, R₁ a (WithLp.ofLp v).2)
  /-- The original two component actions on the target. -/
  target_apply : ∀ a v, τ a v = WithLp.toLp 2
    (S₀ a (WithLp.ofLp v).1, S₁ a (WithLp.ofLp v).2)
  /-- The same graph index for every choice of the two Sobolev presentations. -/
  graphIndex : ∀ (C₀ : SmoothBundlePresentation (n := d) (r := A₀.rank) A₀.Fiber)
      (C₁ : SmoothBundlePresentation (n := d) (r := A₁.rank) A₁.Fiber),
    HasGraphFredholmIndexValue D ρ τ continuous_target
      (gradedNativeInclusion μ A₀ A₁ s₀ s₁ C₀ C₁) (extension C₀ C₁) index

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

include hμInvariant hνInvariant

omit [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] hμInvariant hνInvariant in
/-- The native graded graph realizes the external product of the two analytic indices. -/
def HasGradedProductL2NativeIndex (hP : P.IsElliptic) (hQ : Q.IsElliptic) : Prop :=
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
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
    letI : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    letI := (externalTensorNativeBundle E₀ F₀).normedAddCommGroup
    letI := (externalTensorNativeBundle E₀ F₀).normedSpace
    letI := (externalTensorNativeBundle E₀ F₀).totalTopology
    letI := (externalTensorNativeBundle E₀ F₀).fiberBundle
    letI := (externalTensorNativeBundle E₀ F₀).vectorBundle
    letI := (externalTensorNativeBundle E₀ F₀).isSmooth
    letI := (externalTensorNativeBundle E₁ F₁).normedAddCommGroup
    letI := (externalTensorNativeBundle E₁ F₁).normedSpace
    letI := (externalTensorNativeBundle E₁ F₁).totalTopology
    letI := (externalTensorNativeBundle E₁ F₁).fiberBundle
    letI := (externalTensorNativeBundle E₁ F₁).vectorBundle
    letI := (externalTensorNativeBundle E₁ F₁).isSmooth
    letI := (externalTensorNativeBundle E₁ F₀).normedAddCommGroup
    letI := (externalTensorNativeBundle E₁ F₀).normedSpace
    letI := (externalTensorNativeBundle E₁ F₀).totalTopology
    letI := (externalTensorNativeBundle E₁ F₀).fiberBundle
    letI := (externalTensorNativeBundle E₁ F₀).vectorBundle
    letI := (externalTensorNativeBundle E₁ F₀).isSmooth
    letI := (externalTensorNativeBundle E₀ F₁).normedAddCommGroup
    letI := (externalTensorNativeBundle E₀ F₁).normedSpace
    letI := (externalTensorNativeBundle E₀ F₁).totalTopology
    letI := (externalTensorNativeBundle E₀ F₁).fiberBundle
    letI := (externalTensorNativeBundle E₀ F₁).vectorBundle
    letI := (externalTensorNativeBundle E₀ F₁).isSmooth
    let θ₀₀ := externalTensorEquivariantStructure E₀.Fiber F₀.Fiber σ₀ τ₀
    let hθ₀₀ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₀.Fiber σ₀ τ₀ hσ₀ hτ₀
    let g₀₀ := externalTensorMetric h₀ k₀
    let hg₀₀ := externalTensorMetric_invariant E₀.Fiber F₀.Fiber σ₀ τ₀
      h₀ k₀ hh₀Invariant hk₀Invariant
    let θ₁₁ := externalTensorEquivariantStructure E₁.Fiber F₁.Fiber σ₁ τ₁
    let hθ₁₁ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₁.Fiber σ₁ τ₁ hσ₁ hτ₁
    let g₁₁ := externalTensorMetric h₁ k₁
    let hg₁₁ := externalTensorMetric_invariant E₁.Fiber F₁.Fiber σ₁ τ₁
      h₁ k₁ hh₁Invariant hk₁Invariant
    let θ₁₀ := externalTensorEquivariantStructure E₁.Fiber F₀.Fiber σ₁ τ₀
    let hθ₁₀ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₀.Fiber σ₁ τ₀ hσ₁ hτ₀
    let g₁₀ := externalTensorMetric h₁ k₀
    let hg₁₀ := externalTensorMetric_invariant E₁.Fiber F₀.Fiber σ₁ τ₀
      h₁ k₀ hh₁Invariant hk₀Invariant
    let θ₀₁ := externalTensorEquivariantStructure E₀.Fiber F₁.Fiber σ₀ τ₁
    let hθ₀₁ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₁.Fiber σ₀ τ₁ hσ₀ hτ₁
    let g₀₁ := externalTensorMetric h₀ k₁
    let hg₀₁ := externalTensorMetric_invariant E₀.Fiber F₁.Fiber σ₀ τ₁
      h₀ k₁ hh₀Invariant hk₁Invariant
    let EvenG := WithLp 2 (g₀₀.L2SectionSpace (μ.prod ν) × g₁₁.L2SectionSpace (μ.prod ν))
    let OddG := WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν))
    let L := gradedProductL2Operator h₀ h₁ k₀ k₁ P Q
    ∃ hμν : ∀ a : G × H, MeasureTheory.Measure.map (fun z : M × N ↦ a • z) (μ.prod ν) = μ.prod ν,
    let R₀₀ := g₀₀.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₀₀ hθ₀₀ hg₀₀ hμν
    let R₁₁ := g₁₁.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₁₁ hθ₁₁ hg₁₁ hμν
    let R₁₀ := g₁₀.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₁₀ hθ₁₀ hg₁₀ hμν
    let R₀₁ := g₀₁.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₀₁ hθ₀₁ hg₀₁ hμν
    ∃ (ρ : ContRepresentation ℂ (G × H) EvenG)
      (τ : ContRepresentation ℂ (G × H) OddG)
      (_hρ : Continuous (fun p : (G × H) × EvenG ↦ ρ p.1 p.2))
      (hτ : Continuous (fun p : (G × H) × OddG ↦ τ p.1 p.2)),
      (∀ a v, ρ a v = WithLp.toLp 2
        (R₀₀ a (WithLp.ofLp v).1, R₁₁ a (WithLp.ofLp v).2)) ∧
      (∀ a v, τ a v = WithLp.toLp 2
        (R₁₀ a (WithLp.ofLp v).1, R₀₁ a (WithLp.ofLp v).2)) ∧
      ∀ (A : SmoothBundlePresentation (n := n + m) (r := E₀.rank * F₀.rank)
        (externalTensorFiber E₀.Fiber F₀.Fiber))
        (B : SmoothBundlePresentation (n := n + m) (r := E₁.rank * F₁.rank)
        (externalTensorFiber E₁.Fiber F₁.Fiber)),
      let J₀ := (g₀₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
        (A.sobolevInclusion 1 0 (by norm_num))
      let J₁ := (g₁₁.sobolevZeroEquivL2 (μ := μ.prod ν) B).toContinuousLinearMap.comp
        (B.sobolevInclusion 1 0 (by norm_num))
      let J := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
        ((J₀.prodMap J₁).comp (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)
      let T := gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B
      HasGraphFredholmIndexValue L ρ τ hτ J T
        (representationExternalProduct
          (P.smoothEquivariantAnalyticIndex 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ hPg hP)
          (Q.smoothEquivariantAnalyticIndex 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ hQg hQ))


omit [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] hμInvariant hνInvariant in
/-- Package the original native graph witnesses for independent use of the four actions. -/
def HasGradedProductNativeGraphData (hP : P.IsElliptic) (hQ : Q.IsElliptic) : Prop :=
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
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
    letI : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    letI := (externalTensorNativeBundle E₀ F₀).normedAddCommGroup
    letI := (externalTensorNativeBundle E₀ F₀).normedSpace
    letI := (externalTensorNativeBundle E₀ F₀).totalTopology
    letI := (externalTensorNativeBundle E₀ F₀).fiberBundle
    letI := (externalTensorNativeBundle E₀ F₀).vectorBundle
    letI := (externalTensorNativeBundle E₀ F₀).isSmooth
    letI := (externalTensorNativeBundle E₁ F₁).normedAddCommGroup
    letI := (externalTensorNativeBundle E₁ F₁).normedSpace
    letI := (externalTensorNativeBundle E₁ F₁).totalTopology
    letI := (externalTensorNativeBundle E₁ F₁).fiberBundle
    letI := (externalTensorNativeBundle E₁ F₁).vectorBundle
    letI := (externalTensorNativeBundle E₁ F₁).isSmooth
    letI := (externalTensorNativeBundle E₁ F₀).normedAddCommGroup
    letI := (externalTensorNativeBundle E₁ F₀).normedSpace
    letI := (externalTensorNativeBundle E₁ F₀).totalTopology
    letI := (externalTensorNativeBundle E₁ F₀).fiberBundle
    letI := (externalTensorNativeBundle E₁ F₀).vectorBundle
    letI := (externalTensorNativeBundle E₁ F₀).isSmooth
    letI := (externalTensorNativeBundle E₀ F₁).normedAddCommGroup
    letI := (externalTensorNativeBundle E₀ F₁).normedSpace
    letI := (externalTensorNativeBundle E₀ F₁).totalTopology
    letI := (externalTensorNativeBundle E₀ F₁).fiberBundle
    letI := (externalTensorNativeBundle E₀ F₁).vectorBundle
    letI := (externalTensorNativeBundle E₀ F₁).isSmooth
    let θ₀₀ := externalTensorEquivariantStructure E₀.Fiber F₀.Fiber σ₀ τ₀
    let hθ₀₀ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₀.Fiber σ₀ τ₀ hσ₀ hτ₀
    let g₀₀ := externalTensorMetric h₀ k₀
    let hg₀₀ := externalTensorMetric_invariant E₀.Fiber F₀.Fiber σ₀ τ₀
      h₀ k₀ hh₀Invariant hk₀Invariant
    let θ₁₁ := externalTensorEquivariantStructure E₁.Fiber F₁.Fiber σ₁ τ₁
    let hθ₁₁ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₁.Fiber σ₁ τ₁ hσ₁ hτ₁
    let g₁₁ := externalTensorMetric h₁ k₁
    let hg₁₁ := externalTensorMetric_invariant E₁.Fiber F₁.Fiber σ₁ τ₁
      h₁ k₁ hh₁Invariant hk₁Invariant
    let θ₁₀ := externalTensorEquivariantStructure E₁.Fiber F₀.Fiber σ₁ τ₀
    let hθ₁₀ := externalTensorEquivariantStructure_isSmooth E₁.Fiber F₀.Fiber σ₁ τ₀ hσ₁ hτ₀
    let g₁₀ := externalTensorMetric h₁ k₀
    let hg₁₀ := externalTensorMetric_invariant E₁.Fiber F₀.Fiber σ₁ τ₀
      h₁ k₀ hh₁Invariant hk₀Invariant
    let θ₀₁ := externalTensorEquivariantStructure E₀.Fiber F₁.Fiber σ₀ τ₁
    let hθ₀₁ := externalTensorEquivariantStructure_isSmooth E₀.Fiber F₁.Fiber σ₀ τ₁ hσ₀ hτ₁
    let g₀₁ := externalTensorMetric h₀ k₁
    let hg₀₁ := externalTensorMetric_invariant E₀.Fiber F₁.Fiber σ₀ τ₁
      h₀ k₁ hh₀Invariant hk₁Invariant
    let L := gradedProductL2Operator h₀ h₁ k₀ k₁ P Q
    ∃ hμν : ∀ a : G × H, MeasureTheory.Measure.map (fun z : M × N ↦ a • z) (μ.prod ν) = μ.prod ν,
    let R₀₀ := g₀₀.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₀₀ hθ₀₀ hg₀₀ hμν
    let R₁₁ := g₁₁.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₁₁ hθ₁₁ hg₁₁ hμν
    let R₁₀ := g₁₀.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₁₀ hθ₁₀ hg₁₀ hμν
    let R₀₁ := g₀₁.l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
      θ₀₁ hθ₀₁ hg₀₁ hμν
    Nonempty (GradedNativeGraphData (μ.prod ν)
      (externalTensorNativeBundle E₀ F₀) (externalTensorNativeBundle E₁ F₁)
      (externalTensorNativeBundle E₁ F₀) (externalTensorNativeBundle E₀ F₁)
      g₀₀ g₁₁ g₁₀ g₀₁ R₀₀ R₁₁ R₁₀ R₀₁ L
      (gradedProductH1Extension h₀ h₁ k₀ k₁ P Q)
      (representationExternalProduct
        (P.smoothEquivariantAnalyticIndex 𝓘(ℝ, VG) σ₀ σ₁ hσ₀ hσ₁ hPg hP)
        (Q.smoothEquivariantAnalyticIndex 𝓘(ℝ, VH) τ₀ τ₁ hτ₀ hτ₁ hQg hQ)))

omit [LieGroup 𝓘(ℝ, VG) ∞ G] [LieGroup 𝓘(ℝ, VH) ∞ H]
  [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] hμInvariant hνInvariant in
/-- Keep every native action and graph witness of the original tensor index. -/
theorem HasGradedProductL2NativeIndex.pack (hP : P.IsElliptic) (hQ : Q.IsElliptic)
    (native : HasGradedProductL2NativeIndex E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ) :
    HasGradedProductNativeGraphData E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ := by
  delta HasGradedProductL2NativeIndex at native
  delta HasGradedProductNativeGraphData
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := (externalTensorNativeBundle E₀ F₀).normedAddCommGroup
  let := (externalTensorNativeBundle E₀ F₀).normedSpace
  let := (externalTensorNativeBundle E₀ F₀).totalTopology
  let := (externalTensorNativeBundle E₀ F₀).fiberBundle
  let := (externalTensorNativeBundle E₀ F₀).vectorBundle
  let := (externalTensorNativeBundle E₀ F₀).isSmooth
  let := (externalTensorNativeBundle E₁ F₁).normedAddCommGroup
  let := (externalTensorNativeBundle E₁ F₁).normedSpace
  let := (externalTensorNativeBundle E₁ F₁).totalTopology
  let := (externalTensorNativeBundle E₁ F₁).fiberBundle
  let := (externalTensorNativeBundle E₁ F₁).vectorBundle
  let := (externalTensorNativeBundle E₁ F₁).isSmooth
  obtain ⟨hμν, ρ, τ, hρ, hτ, hρapp, hτapp, graphIndex⟩ := native
  refine ⟨hμν, ⟨⟨ρ, τ, hρ, hτ, ?_, ?_, ?_⟩⟩⟩
  · intro a v
    exact hρapp a v
  · intro a v
    exact hτapp a v
  · intro C₀ C₁
    change SmoothBundlePresentation (n := n + m) (r := E₀.rank * F₀.rank)
      (externalTensorFiber E₀.Fiber F₀.Fiber) at C₀
    change SmoothBundlePresentation (n := n + m) (r := E₁.rank * F₁.rank)
      (externalTensorFiber E₁.Fiber F₁.Fiber) at C₁
    dsimp only [gradedNativeInclusion, externalTensorNativeBundle]
    exact graphIndex C₀ C₁


omit [FiniteDimensional ℝ VG] [FiniteDimensional ℝ VH]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] in
-- Use the original four factor actions throughout the completed tensor and H1 comparisons.
/-- The actual native tensor graph has the external product of the original full indices. -/
theorem exists_gradedProductL2Operator_native_index (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    HasGradedProductL2NativeIndex E₀ E₁ F₀ F₁ σ₀ hσ₀ σ₁ hσ₁ τ₀ hτ₀ τ₁ hτ₁
      h₀ hh₀Invariant h₁ hh₁Invariant k₀ hk₀Invariant k₁ hk₁Invariant μ ν P Q hPg hQg hP hQ := by
  unfold HasGradedProductL2NativeIndex
  as_aux_lemma =>
    classical
    let tensor₀₀ := externalTensorL2EquivIntertwining
      (VG := VG) (VH := VH) (G := G) (H := H)
      (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber σ₀ τ₀ μ ν h₀ k₀ hσ₀ hτ₀
      hh₀Invariant hk₀Invariant hμInvariant hνInvariant
    let hμν := tensor₀₀.val
    have hU₀₀ := tensor₀₀.property
    let tensor₁₁ := externalTensorL2EquivIntertwining
      (VG := VG) (VH := VH) (G := G) (H := H)
      (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber σ₁ τ₁ μ ν h₁ k₁ hσ₁ hτ₁
      hh₁Invariant hk₁Invariant hμInvariant hνInvariant
    have hU₁₁ := tensor₁₁.property
    let tensor₁₀ := externalTensorL2EquivIntertwining
      (VG := VG) (VH := VH) (G := G) (H := H)
      (n := n) (m := m) (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber σ₁ τ₀ μ ν h₁ k₀ hσ₁ hτ₀
      hh₁Invariant hk₀Invariant hμInvariant hνInvariant
    have hU₁₀ := tensor₁₀.property
    let tensor₀₁ := externalTensorL2EquivIntertwining
      (VG := VG) (VH := VH) (G := G) (H := H)
      (n := n) (m := m) (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber σ₀ τ₁ μ ν h₀ k₁ hσ₀ hτ₁
      hh₀Invariant hk₁Invariant hμInvariant hνInvariant
    have hU₀₁ := tensor₀₁.property
    let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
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
    let : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    let := (externalTensorNativeBundle E₀ F₀).normedAddCommGroup
    let := (externalTensorNativeBundle E₀ F₀).normedSpace
    let := (externalTensorNativeBundle E₀ F₀).totalTopology
    let := (externalTensorNativeBundle E₀ F₀).fiberBundle
    let := (externalTensorNativeBundle E₀ F₀).vectorBundle
    let := (externalTensorNativeBundle E₀ F₀).isSmooth
    let := (externalTensorNativeBundle E₁ F₁).normedAddCommGroup
    let := (externalTensorNativeBundle E₁ F₁).normedSpace
    let := (externalTensorNativeBundle E₁ F₁).totalTopology
    let := (externalTensorNativeBundle E₁ F₁).fiberBundle
    let := (externalTensorNativeBundle E₁ F₁).vectorBundle
    let := (externalTensorNativeBundle E₁ F₁).isSmooth
    let := (externalTensorNativeBundle E₁ F₀).normedAddCommGroup
    let := (externalTensorNativeBundle E₁ F₀).normedSpace
    let := (externalTensorNativeBundle E₁ F₀).totalTopology
    let := (externalTensorNativeBundle E₁ F₀).fiberBundle
    let := (externalTensorNativeBundle E₁ F₀).vectorBundle
    let := (externalTensorNativeBundle E₁ F₀).isSmooth
    let := (externalTensorNativeBundle E₀ F₁).normedAddCommGroup
    let := (externalTensorNativeBundle E₀ F₁).normedSpace
    let := (externalTensorNativeBundle E₀ F₁).totalTopology
    let := (externalTensorNativeBundle E₀ F₁).fiberBundle
    let := (externalTensorNativeBundle E₀ F₁).vectorBundle
    let := (externalTensorNativeBundle E₀ F₁).isSmooth
    intro θ₀₀ hθ₀₀ g₀₀ hg₀₀ θ₁₁ hθ₁₁ g₁₁ hg₁₁
      θ₁₀ hθ₁₀ g₁₀ hg₁₀ θ₀₁ hθ₀₁ g₀₁ hg₀₁ _ _ _
    -- The two native Hilbert sums carry the actual direct-sum unitary actions.
    have hc₀₀ : Continuous (fun z : (G × H) × g₀₀.L2SectionSpace (μ.prod ν) ↦
        g₀₀.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
          θ₀₀ hθ₀₀ hg₀₀ hμν z.1 z.2) :=
      (g₀₀.continuous_l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
        θ₀₀ hθ₀₀ hg₀₀ hμν).congr (fun _ ↦ rfl)
    have hc₁₁ : Continuous (fun z : (G × H) × g₁₁.L2SectionSpace (μ.prod ν) ↦
        g₁₁.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
          θ₁₁ hθ₁₁ hg₁₁ hμν z.1 z.2) :=
      (g₁₁.continuous_l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
        θ₁₁ hθ₁₁ hg₁₁ hμν).congr (fun _ ↦ rfl)
    have hc₁₀ : Continuous (fun z : (G × H) × g₁₀.L2SectionSpace (μ.prod ν) ↦
        g₁₀.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
          θ₁₀ hθ₁₀ hg₁₀ hμν z.1 z.2) :=
      (g₁₀.continuous_l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
        θ₁₀ hθ₁₀ hg₁₀ hμν).congr (fun _ ↦ rfl)
    have hc₀₁ : Continuous (fun z : (G × H) × g₀₁.L2SectionSpace (μ.prod ν) ↦
        g₀₁.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
          θ₀₁ hθ₀₁ hg₀₁ hμν z.1 z.2) :=
      (g₀₁.continuous_l2ContRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH)
        θ₀₁ hθ₀₁ hg₀₁ hμν).congr (fun _ ↦ rfl)
    let even := contRepresentation_withLp (G := G × H)
      (V := g₀₀.L2SectionSpace (μ.prod ν)) (W := g₁₁.L2SectionSpace (μ.prod ν))
      (g₀₀.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH) θ₀₀ hθ₀₀ hg₀₀ hμν)
      (g₁₁.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH) θ₁₁ hθ₁₁ hg₁₁ hμν)
      hc₀₀ hc₁₁
    let odd := contRepresentation_withLp (G := G × H)
      (V := g₁₀.L2SectionSpace (μ.prod ν)) (W := g₀₁.L2SectionSpace (μ.prod ν))
      (g₁₀.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH) θ₁₀ hθ₁₀ hg₁₀ hμν)
      (g₀₁.l2IsometryRepresentation (μ.prod ν) 𝓘(ℝ, VG × VH) θ₀₁ hθ₀₁ hg₀₁ hμν)
      hc₁₀ hc₀₁
    let ρ := even.representation
    let τ := odd.representation
    let ρI := even.isometricRepresentation
    let τI := odd.isometricRepresentation
    have hρ := even.continuous_apply
    have hτ := odd.continuous_apply
    have hρI := even.isometric_apply
    have hτI := odd.isometric_apply
    have hρapp := even.apply_eq
    have hτapp := odd.apply_eq
    refine ⟨hμν, ρ, τ, hρ, hτ, hρapp, hτapp, ?_⟩
    intro A B
    let A₀ := h₀.l2ContRepresentation μ 𝓘(ℝ, VG) σ₀ hσ₀ hh₀Invariant hμInvariant
    let A₁ := h₁.l2ContRepresentation μ 𝓘(ℝ, VG) σ₁ hσ₁ hh₁Invariant hμInvariant
    let B₀ := k₀.l2ContRepresentation ν 𝓘(ℝ, VH) τ₀ hτ₀ hk₀Invariant hνInvariant
    let B₁ := k₁.l2ContRepresentation ν 𝓘(ℝ, VH) τ₁ hτ₁ hk₁Invariant hνInvariant
    have hPcov := P.metricL2ClosedRealization_graph_invariant 𝓘(ℝ, VG) E₀ E₁ σ₀ σ₁ hσ₀ hσ₁
      h₀ h₁ hh₀Invariant hh₁Invariant μ hμInvariant hPg
    have hPacov := P.metricL2ClosedRealization_adjoint_graph_invariant
      𝓘(ℝ, VG) E₀ E₁ σ₀ σ₁ hσ₀ hσ₁ h₀ h₁ hh₀Invariant hh₁Invariant μ hμInvariant hPg hP
    have hQcov := Q.metricL2ClosedRealization_graph_invariant 𝓘(ℝ, VH) F₀ F₁ τ₀ τ₁ hτ₀ hτ₁
      k₀ k₁ hk₀Invariant hk₁Invariant ν hνInvariant hQg
    have hQacov := Q.metricL2ClosedRealization_adjoint_graph_invariant
      𝓘(ℝ, VH) F₀ F₁ τ₀ τ₁ hτ₀ hτ₁ k₀ k₁ hk₀Invariant hk₁Invariant ν hνInvariant hQg hQ
    let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
      (externalTensorL2Equiv μ ν h₁ k₁)
    let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
      (externalTensorL2Equiv μ ν h₀ k₁)
    have hUeven (g : G × H) (v : WithLp 2
        (HilbertTensorProduct (h₀.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
          HilbertTensorProduct (h₁.L2SectionSpace μ) (k₁.L2SectionSpace ν))) :
        Ueven (WithLp.toLp 2
          (hilbertTensorMap (A₀ g.1) (B₀ g.2) (WithLp.ofLp v).1,
            hilbertTensorMap (A₁ g.1) (B₁ g.2) (WithLp.ofLp v).2)) = ρ g (Ueven v) := by
      refine Eq.trans ?_ (hρapp g (Ueven v)).symm
      apply WithLp.ofLp_injective
      exact Prod.ext (hU₀₀ g (WithLp.ofLp v).1) (hU₁₁ g (WithLp.ofLp v).2)
    have hUodd (g : G × H) (v : WithLp 2
        (HilbertTensorProduct (h₁.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
          HilbertTensorProduct (h₀.L2SectionSpace μ) (k₁.L2SectionSpace ν))) :
        Uodd (WithLp.toLp 2
          (hilbertTensorMap (A₁ g.1) (B₀ g.2) (WithLp.ofLp v).1,
            hilbertTensorMap (A₀ g.1) (B₁ g.2) (WithLp.ofLp v).2)) = τ g (Uodd v) := by
      refine Eq.trans ?_ (hτapp g (Uodd v)).symm
      apply WithLp.ofLp_injective
      exact Prod.ext (hU₁₀ g (WithLp.ofLp v).1) (hU₀₁ g (WithLp.ofLp v).2)
    -- Use the actual closed kernel and adjoint-kernel actions of both original operators.
    have firstKernels :=
      P.exists_metricL2ClosedKernelRepresentations 𝓘(ℝ, VG) E₀ E₁ σ₀ σ₁ hσ₀ hσ₁
        h₀ h₁ hh₀Invariant hh₁Invariant μ hμInvariant hPg hP
    have secondKernels :=
      Q.exists_metricL2ClosedKernelRepresentations 𝓘(ℝ, VH) F₀ F₁ τ₀ τ₁ hτ₀ hτ₁
        k₀ k₁ hk₀Invariant hk₁Invariant ν hνInvariant hQg hQ
    let κ₀ := firstKernels.choose
    let κ₁ := firstKernels.choose_spec.choose
    let firstMaps := firstKernels.choose_spec.choose_spec
    let e₀ := firstMaps.choose
    let e₁ := firstMaps.choose_spec.choose
    have firstEvidence := firstMaps.choose_spec.choose_spec
    let χ₀ := secondKernels.choose
    let χ₁ := secondKernels.choose_spec.choose
    let secondMaps := secondKernels.choose_spec.choose_spec
    let f₀ := secondMaps.choose
    let f₁ := secondMaps.choose_spec.choose
    have secondEvidence := secondMaps.choose_spec.choose_spec
    -- Inflate precisely the original finite kernel actions along the two product projections.
    have hGraph := exists_gradedProductL2Operator_graph_fredholm
      (G := G × H) (n := n) (m := m)
      (r₀ := E₀.rank) (r₁ := E₁.rank) (s₀ := F₀.rank) (s₁ := F₁.rank)
      h₀ h₁ k₀ k₁ P Q hP hQ
    unfold HasGradedProductGraphFredholmRealization at hGraph
    have hKernelClass := finiteRepresentationClass_gradedProduct κ₀ κ₁ χ₀ χ₁
    have hclass := hKernelClass.trans
      (congrArg₂ (fun x y ↦ representationExternalProduct x y)
        firstEvidence.2.2.symm secondEvidence.2.2.symm)
    have hResult := hGraph
        (fun g : G × H ↦ A₀ g.1) (fun g : G × H ↦ A₁ g.1)
        (fun g : G × H ↦ B₀ g.2) (fun g : G × H ↦ B₁ g.2)
        (fun g z hz ↦ (hPcov g.1 z).mpr hz) (fun g z hz ↦ (hPacov g.1 z).mpr hz)
        (fun g z hz ↦ (hQcov g.2 z).mpr hz) (fun g z hz ↦ (hQacov g.2 z).mpr hz)
        ρ τ hρ hτ ρI τI hρI hτI hUeven hUodd
        (κ₀.restrict (ContinuousMonoidHom.fst G H))
        (κ₁.restrict (ContinuousMonoidHom.fst G H))
        (χ₀.restrict (ContinuousMonoidHom.snd G H))
        (χ₁.restrict (ContinuousMonoidHom.snd G H))
        e₀ e₁ f₀ f₁ (fun g v ↦ firstEvidence.1 g.1 v) (fun g v ↦ firstEvidence.2.1 g.1 v)
        (fun g v ↦ secondEvidence.1 g.2 v) (fun g v ↦ secondEvidence.2.1 g.2 v) A B
    exact HasGraphFredholmRealization.index_eq hResult hclass

end AtiyahSinger
