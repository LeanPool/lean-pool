/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenSelection

/-!
# Sobolev zero-order completions of the fixed Green inclusions

The four native metric models and atlas presentations are fixed by the selected
Green certificate. Complete each corner without changing its smooth inclusion.
-/
@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

private theorem exists_nativeL2Comparison {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (L : AtlasBundlePresentation A) (l : ContinuousHermitianMetric E)
    (hl : A.IsSmoothHermitianMetric l) (N : SmoothFiniteComplexBundle (n := m) M)
    (k : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (comparison : SmoothAtlasNativeComparison A N)
    (pairing : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      ∀ (x : M) (v w : E x),
        k.pairing x (comparison.iso.linearEquiv x v) (comparison.iso.linearEquiv x w) =
          (l.toCore x).inner v w) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    ∃ Θ : L.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace η,
      AtlasL2Comparison L Θ ((k.smoothToL2 η).comp
        (SmoothAtlasNativeComparison.sectionEquiv A N comparison).toLinearMap) := by
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  obtain ⟨Θ, hΘ, _⟩ := A.exists_sobolevZero_equiv_nativeL2 L l hl N k η
    comparison.iso comparison.smooth_to_native comparison.smooth_from_native pairing
  exact ⟨Θ, hΘ⟩

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology sumTopology continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent lieGroup_orthogonalGroup
  t2Space_cotangent locallyCompactSpace_cotangent

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} {S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection}
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle

variable
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  {u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B))}
  {v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r))}
  (s : AssociatedSpherePositiveSeed S μ u v)

local notation "E" => s.baseSource
local notation "E'" => s.baseTarget
local notation "F" => s.fiberSource
local notation "F'" => s.fiberTarget
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "k" => s.fiberSourceMetric
local notation "ν" => s.fiberMeasure
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth

/-! The local instances are the same canonical models used in the original core call. -/

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z

local macro "η" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  `(letI : IsFiniteMeasure $measure :=
      isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
    associatedProductMeasure ($principal).toIsPrincipalBundle $measure
      ($seed).fiberMeasure ($seed).fiberMeasure_invariant)

local notation "A₀₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A σ hA
local notation "A₁₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A σ hA
local notation "A₀₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A' σ' hA'
local notation "A₁₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A' σ' hA'

variable (g : AssociatedSphereGreenSelection s)


local notation "N₀₀" => g.native₀₀
local notation "k₀₀" => g.nativeMetric₀₀
local notation "l₀₀" => g.atlasMetric₀₀
local notation "e₀₀" => g.nativeIso₀₀
local notation "he₀₀" => g.nativeIso₀₀_smooth
local notation "hi₀₀" => g.nativeIso₀₀_symm_smooth
local notation "hk₀₀" => g.nativeIso₀₀_isometry
local notation "hl₀₀" => g.atlasMetric₀₀_smooth

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "l₁₀" => g.atlasMetric₁₀
local notation "e₁₀" => g.nativeIso₁₀
local notation "he₁₀" => g.nativeIso₁₀_smooth
local notation "hi₁₀" => g.nativeIso₁₀_symm_smooth
local notation "hk₁₀" => g.nativeIso₁₀_isometry
local notation "hl₁₀" => g.atlasMetric₁₀_smooth

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "l₀₁" => g.atlasMetric₀₁
local notation "e₀₁" => g.nativeIso₀₁
local notation "he₀₁" => g.nativeIso₀₁_smooth
local notation "hi₀₁" => g.nativeIso₀₁_symm_smooth
local notation "hk₀₁" => g.nativeIso₀₁_isometry
local notation "hl₀₁" => g.atlasMetric₀₁_smooth

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "l₁₁" => g.atlasMetric₁₁
local notation "e₁₁" => g.nativeIso₁₁
local notation "he₁₁" => g.nativeIso₁₁_smooth
local notation "hi₁₁" => g.nativeIso₁₁_symm_smooth
local notation "hk₁₁" => g.nativeIso₁₁_isometry
local notation "hl₁₁" => g.atlasMetric₁₁_smooth

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁

local notation "i₀₀" => g.inclusion₀₀
local notation "i₁₀" => g.inclusion₁₀
local notation "i₀₁" => g.inclusion₀₁
local notation "i₁₁" => g.inclusion₁₁
local notation "X₀₀" => g.nativeMetric₀₀.L2SectionSpace η
local notation "X₁₀" => g.nativeMetric₁₀.L2SectionSpace η
local notation "X₀₁" => g.nativeMetric₀₁.L2SectionSpace η
local notation "X₁₁" => g.nativeMetric₁₁.L2SectionSpace η

-- These terms use the atlas and measure supplied by the current seed.
local macro "sphereContext%[" t:term "]" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  let sphereDimension := Lean.mkIdent `r
  `(letI : IsFiniteMeasure $measure :=
     isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
   letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace $principal
   letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold $principal
   letI : ChartedSpace Enr Z :=
     linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n :=
       $baseDimension) (m := $sphereDimension)).symm Z
   letI : IsManifold (𝓡 ($baseDimension + $sphereDimension)) ∞ Z :=
     isManifold_linearModelChartedSpace
       (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := $baseDimension) (m :=
         $sphereDimension)).symm Z
   letI : IsSmoothPositiveMeasure (n := $baseDimension + $sphereDimension) η :=
     isSmoothPositiveMeasure_associatedProductMeasure $principal $measure ν
       ($seed).fiberMeasure_invariant
   $t)

/-- The smooth measure selected by the sphere seed. -/
local instance sobolevZeroComparisonSphereMeasureSmooth :
    IsSmoothPositiveMeasure (n := r) ν := s.fiberMeasure_smooth

/-- Finiteness of the selected smooth sphere measure. -/
local instance sobolevZeroComparisonSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance sobolevZeroComparisonBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance sobolevZeroComparisonBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance sobolevZeroComparisonSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance sobolevZeroComparisonSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance sobolevZeroComparisonBaseSourceFiniteRank : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance sobolevZeroComparisonBaseTargetFiniteRank : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance sobolevZeroComparisonSphereSourceFiniteRank : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance sobolevZeroComparisonSphereTargetFiniteRank : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance sobolevZeroComparisonBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance sobolevZeroComparisonBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance sobolevZeroComparisonSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance sobolevZeroComparisonSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance sobolevZeroComparisonSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance sobolevZeroComparisonTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance sobolevZeroComparisonSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance sobolevZeroComparisonTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance sobolevZeroComparisonNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance sobolevZeroComparisonNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance sobolevZeroComparisonNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance sobolevZeroComparisonNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance sobolevZeroComparisonPulledBackBaseSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance sobolevZeroComparisonPulledBackBaseTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance sobolevZeroComparisonAssociatedSourceFiniteRank : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance sobolevZeroComparisonAssociatedTargetFiniteRank : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance sobolevZeroComparisonAssociatedSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance sobolevZeroComparisonAssociatedTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The zero-order Sobolev completion of the selected Green inclusion in corner ₀₀. -/
theorem exists_associatedSphereSobolevZeroComparison₀₀ : sphereContext%[
    ∃ Θ : (Li).SobolevSpace 0 ≃L[ℂ] X₀₀, AtlasL2Comparison Li Θ i₀₀] :=
  sphereContext%[by
    let comparison : SmoothAtlasNativeComparison A₀₀ N₀₀ := ⟨e₀₀, he₀₀, hi₀₀⟩
    have completed := exists_nativeL2Comparison (M := Z) (m := n + r)
      A₀₀ Li l₀₀ hl₀₀ N₀₀ k₀₀ η comparison hk₀₀
    delta AssociatedSphereGreenSelection.inclusion₀₀ AssociatedSphereGreenPair.inclusion₀₀
      AssociatedSphereGreenPair.sectionEquiv₀₀
    exact completed]

/-- The zero-order Sobolev completion of the selected Green inclusion in corner ₁₀. -/
theorem exists_associatedSphereSobolevZeroComparison₁₀ : sphereContext%[
    ∃ Θ : (Lo).SobolevSpace 0 ≃L[ℂ] X₁₀, AtlasL2Comparison Lo Θ i₁₀] :=
  sphereContext%[by
    let comparison : SmoothAtlasNativeComparison A₁₀ N₁₀ := ⟨e₁₀, he₁₀, hi₁₀⟩
    have completed := exists_nativeL2Comparison (M := Z) (m := n + r)
      A₁₀ Lo l₁₀ hl₁₀ N₁₀ k₁₀ η comparison hk₁₀
    delta AssociatedSphereGreenSelection.inclusion₁₀ AssociatedSphereGreenPair.inclusion₁₀
      AssociatedSphereGreenPair.sectionEquiv₁₀
    exact completed]

/-- The zero-order Sobolev completion of the selected Green inclusion in corner ₀₁. -/
theorem exists_associatedSphereSobolevZeroComparison₀₁ : sphereContext%[
    ∃ Θ : (Li₁).SobolevSpace 0 ≃L[ℂ] X₀₁, AtlasL2Comparison Li₁ Θ i₀₁] :=
  sphereContext%[by
    let comparison : SmoothAtlasNativeComparison A₀₁ N₀₁ := ⟨e₀₁, he₀₁, hi₀₁⟩
    have completed := exists_nativeL2Comparison (M := Z) (m := n + r)
      A₀₁ Li₁ l₀₁ hl₀₁ N₀₁ k₀₁ η comparison hk₀₁
    delta AssociatedSphereGreenSelection.inclusion₀₁ AssociatedSphereGreenPair.inclusion₀₁
      AssociatedSphereGreenPair.sectionEquiv₀₁
    exact completed]

/-- The zero-order Sobolev completion of the selected Green inclusion in corner ₁₁. -/
theorem exists_associatedSphereSobolevZeroComparison₁₁ : sphereContext%[
    ∃ Θ : (Lo₁).SobolevSpace 0 ≃L[ℂ] X₁₁, AtlasL2Comparison Lo₁ Θ i₁₁] :=
  sphereContext%[by
    let comparison : SmoothAtlasNativeComparison A₁₁ N₁₁ := ⟨e₁₁, he₁₁, hi₁₁⟩
    have completed := exists_nativeL2Comparison (M := Z) (m := n + r)
      A₁₁ Lo₁ l₁₁ hl₁₁ N₁₁ k₁₁ η comparison hk₁₁
    delta AssociatedSphereGreenSelection.inclusion₁₁ AssociatedSphereGreenPair.inclusion₁₁
      AssociatedSphereGreenPair.sectionEquiv₁₁
    exact completed]

end AtiyahSinger
