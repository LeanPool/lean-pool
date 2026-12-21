/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCutoffWitness

/-!
# The common native sums and elliptic cutoff for the associated sphere

The four selected native approximation families determine the common graded
cutoff and its ellipticity threshold. The same geometric bound and selected
quantization are used in each index comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology sumTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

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
local notation "h" => s.baseSourceMetric
local notation "h'" => s.baseTargetMetric
local notation "k" => s.fiberSourceMetric
local notation "k'" => s.fiberTargetMetric
local notation "ν" => s.fiberMeasure
local notation "C" => s.localization
local notation "Q" => s.fiberOperator
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth
local notation "hQ" => s.fiberOperator_equivariant
local notation "hQell" => s.fiberOperator_elliptic

/-! The local instances are the same canonical models used in the original core call. -/


/-- The smooth positive density on the sphere supplied by the seed. -/
local instance associatedSphereCutoffSumsSphereMeasureSmooth :
    IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- The supplied sphere measure is finite. -/
local instance associatedSphereCutoffSumsSphereMeasureFinite :
    IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereCutoffSumsBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereCutoffSumsBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereCutoffSumsSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereCutoffSumsSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the base source bundle. -/
local instance associatedSphereCutoffSumsBaseSourceFiniteRank : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the base target bundle. -/
local instance associatedSphereCutoffSumsBaseTargetFiniteRank : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the sphere source bundle. -/
local instance associatedSphereCutoffSumsSphereSourceFiniteRank : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the sphere target bundle. -/
local instance associatedSphereCutoffSumsSphereTargetFiniteRank : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance associatedSphereCutoffSumsBaseSourceFiniteDimensional (x : B) :
    FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance associatedSphereCutoffSumsBaseTargetFiniteDimensional (x : B) :
    FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance associatedSphereCutoffSumsSphereSourceFiniteDimensional (x : Y) :
    FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance associatedSphereCutoffSumsSphereTargetFiniteDimensional (x : Y) :
    FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "QA" => s.fiberOperator.toAtlasPseudodifferentialOperator
local notation "JA" => PseudodifferentialOperator.toAtlasPseudodifferentialOperator
    (s.fiberOperator.metricFormalAdjoint k k')
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereCutoffSumsSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D
/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereCutoffSumsTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D
/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereCutoffSumsSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'
/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereCutoffSumsTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

local macro "η" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  `(letI : IsFiniteMeasure $measure :=
      isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
    associatedProductMeasure ($principal).toIsPrincipalBundle $measure
      ($seed).fiberMeasure ($seed).fiberMeasure_invariant)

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
   letI : ChartedSpace Enr Z := linearModelChartedSpace
     (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := $baseDimension) (m :=
       $sphereDimension)).symm Z
   letI : IsManifold (𝓡 ($baseDimension + $sphereDimension)) ∞ Z :=
     isManifold_linearModelChartedSpace
     (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := $baseDimension) (m :=
       $sphereDimension)).symm Z
   letI : IsSmoothPositiveMeasure (n := $baseDimension + $sphereDimension) η :=
     isSmoothPositiveMeasure_associatedProductMeasure $principal $measure ν
       ($seed).fiberMeasure_invariant
   $t)

local notation "A₀₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A σ hA
local notation "A₁₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A σ hA
local notation "A₀₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A' σ' hA'
local notation "A₁₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A' σ' hA'
local notation "H₀" => s.localization.horizontalLift S s.baseSource.Fiber A σ s.baseTarget.Fiber hA
local notation "H₁" =>
  s.localization.horizontalLift S s.baseSource.Fiber A' σ' s.baseTarget.Fiber hA'

variable (g : AssociatedSphereGreenSelection s)

local notation "L₀" => s.sphereSourcePresentation
local notation "L₁" => s.sphereTargetPresentation
local notation "JH" => s.sphereSourcePresentation.toAtlasBundlePresentation
local notation "JH'" => s.sphereTargetPresentation.toAtlasBundlePresentation
local notation "JV" => s.baseSourcePresentation
local notation "JV'" => s.baseTargetPresentation
local notation "b" => s.basePartitionCenter
local notation "hJV" => s.basePartition_subordinate
local notation "hQA" => g.fiberAtlasOperator_equivariant
local notation "qa" => nativeAtlasGlobalSymbol 1 s.fiberFullSymbol
local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}
local notation "pfFamily" =>
  s.localization.horizontalCutoffFactor S s.baseSource.Fiber A s.baseTarget.Fiber JH

local notation "N₀₀" => g.native₀₀
local notation "k₀₀" => g.nativeMetric₀₀
local notation "l₀₀" => g.atlasMetric₀₀
local notation "e₀₀" => g.nativeIso₀₀
local notation "he₀₀" => g.nativeIso₀₀_smooth
local notation "hi₀₀" => g.nativeIso₀₀_symm_smooth
local notation "hk₀₀" => g.nativeIso₀₀_isometry
local notation "hl₀₀" => g.atlasMetric₀₀_smooth
/-- The canonical total-space topology of the native corner ₀₀. -/
local instance associatedSphereCutoffSumsNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]
local notation "S₀₀" => g.sectionEquiv₀₀

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "l₁₀" => g.atlasMetric₁₀
local notation "e₁₀" => g.nativeIso₁₀
local notation "he₁₀" => g.nativeIso₁₀_smooth
local notation "hi₁₀" => g.nativeIso₁₀_symm_smooth
local notation "hk₁₀" => g.nativeIso₁₀_isometry
local notation "hl₁₀" => g.atlasMetric₁₀_smooth
/-- The canonical total-space topology of the native corner ₁₀. -/
local instance associatedSphereCutoffSumsNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]
local notation "S₁₀" => g.sectionEquiv₁₀

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "l₀₁" => g.atlasMetric₀₁
local notation "e₀₁" => g.nativeIso₀₁
local notation "he₀₁" => g.nativeIso₀₁_smooth
local notation "hi₀₁" => g.nativeIso₀₁_symm_smooth
local notation "hk₀₁" => g.nativeIso₀₁_isometry
local notation "hl₀₁" => g.atlasMetric₀₁_smooth
/-- The canonical total-space topology of the native corner ₀₁. -/
local instance associatedSphereCutoffSumsNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]
local notation "S₀₁" => g.sectionEquiv₀₁

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "l₁₁" => g.atlasMetric₁₁
local notation "e₁₁" => g.nativeIso₁₁
local notation "he₁₁" => g.nativeIso₁₁_smooth
local notation "hi₁₁" => g.nativeIso₁₁_symm_smooth
local notation "hk₁₁" => g.nativeIso₁₁_isometry
local notation "hl₁₁" => g.atlasMetric₁₁_smooth
/-- The canonical total-space topology of the native corner ₁₁. -/
local instance associatedSphereCutoffSumsNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

local notation "Rq" => associatedSphereFiberQuantization s
local notation "Lq" => fun j : Fin (AtlasQuantizationPresentation.size Rq) ↦
  AtlasQuantizationPatch.toPiece (AtlasQuantizationPresentation.patch Rq j) qa

local notation "nativeU₀" => associatedSphereHorizontalFamily₀ s g
local notation "nativeU₁" => associatedSphereHorizontalFamily₁ s g
local notation "nativeV₀" => associatedSphereVerticalFamily₀ s g
local notation "nativeV₁" => associatedSphereVerticalFamily₁ s g

local notation "c₀" => fun z : Z ↦ s.baseSourceMetric.toCore (πS z)
local notation "c₁" => fun z : Z ↦ s.baseTargetMetric.toCore (πS z)
local notation "d₀" => fun z : Z ↦
  associatedEquivariantMetricCore S.toIsPrincipalBundle σ
    s.fiberSourceMetric.toContinuousHermitianMetric z
local notation "d₁" => fun z : Z ↦
  associatedEquivariantMetricCore S.toIsPrincipalBundle σ'
    s.fiberTargetMetric.toContinuousHermitianMetric z
local notation "qfFamily" => verticalCutoffFactor S s.baseSource.Fiber A σ A' σ' hA hA' JV b
  (AtlasQuantizationPresentation.size Rq)
  (fun j ↦ AtlasQuantizationPatch.toPiece (AtlasQuantizationPresentation.patch Rq j) qa)


/-- The common sums attached to the four fixed native families. -/
abbrev AssociatedSphereNativeSums : Type _ := sphereContext%[
  letI : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  letI (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z
  letI (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z
  NativeGradedFamilySelection
    (n := n + r) (M := Z) (ι := Eps) (μ := η)
    («N₀₀» := N₀₀) («N₁₀» := N₁₀) («N₀₁» := N₀₁) («N₁₁» := N₁₁)
    (E₀ := fun z ↦ (E).Fiber (πS z)) (E₁ := fun z ↦ (E').Fiber (πS z))
    (F₀ := D) (F₁ := D')
    («e₀₀» := (e₀₀).linearEquiv) («e₁₀» := (e₁₀).linearEquiv)
    («e₀₁» := (e₀₁).linearEquiv) («e₁₁» := (e₁₁).linearEquiv)
    («k₀₀» := k₀₀) («k₁₀» := k₁₀) («k₀₁» := k₀₁) («k₁₁» := k₁₁)
    («c₀» := c₀) («c₁» := c₁) («d₀» := d₀) («d₁» := d₁)
    (U₀Family := nativeU₀) (U₁Family := nativeU₁)
    (V₀Family := nativeV₀) (V₁Family := nativeV₁)
    («pfFamily» := fun ε : Eps ↦ pfFamily ε.val)
    («qfFamily» := fun ε : Eps ↦ qfFamily ε.val)]

/-- Select the common cutoff family through the original tensor-symbol identities. -/
theorem nonempty_associatedSphereNativeSums : Nonempty (AssociatedSphereNativeSums s g) := by
  classical
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  let (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z
  let (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z
  -- Recover symbols and certificates from the fixed row selections, without new witnesses.
  let rowH₀ := associatedSphereHorizontalSelection₀ s g
  let rowH₁ := associatedSphereHorizontalSelection₁ s g
  let row₀ := associatedSphereVerticalSelection₀ s g
  let row₁ := associatedSphereVerticalSelection₁ s g
  let a₀ : Eps → globalSymbolSpace (n := n + r)
      (r := (N₀₀).rank) (q := (N₁₀).rank) (N₀₀).Fiber (N₁₀).Fiber 1 :=
    rowH₀.val.2.2.2.2
  let a₁ : Eps → globalSymbolSpace (n := n + r)
      (r := (N₀₁).rank) (q := (N₁₁).rank) (N₀₁).Fiber (N₁₁).Fiber 1 :=
    rowH₁.val.2.2.2.2
  let b₀ : Eps → globalSymbolSpace (n := n + r)
      (r := (N₀₀).rank) (q := (N₀₁).rank) (N₀₀).Fiber (N₀₁).Fiber 1 :=
    row₀.val.2.2.2.1
  let b₁ : Eps → globalSymbolSpace (n := n + r)
      (r := (N₁₀).rank) (q := (N₁₁).rank) (N₁₀).Fiber (N₁₁).Fiber 1 :=
    row₁.val.2.2.2.1
  -- Only the principal and tensor certificates enter the common-sum construction.
  -- Project them from the same choices; the row estimates remain at their provider.
  have hH₀Data := rowH₀.property
  have hH₁Data := rowH₁.property
  have hV₀Data := row₀.property
  have hV₁Data := row₁.property
  have hPrincipalH₀ := hH₀Data.2.2.2.1
  have hPrincipalH₁ := hH₁Data.2.2.2.1
  have hPrincipalV₀ := hV₀Data.2.2.1
  have hPrincipalV₁ := hV₁Data.2.2.1
  have hTensorH₀ := hH₀Data.2.2.2.2.1
  have hTensorH₁ := hH₁Data.2.2.2.2.1
  have hTensorV₀ := hV₀Data.2.2.2.1
  have hTensorV₁ := hV₁Data.2.2.2.1
  -- Use the aligned base and sphere presentations in both target rows.
  have hTensorH₁same (ε : Eps) (z : Z) (ξ : CotangentFiber (n := n + r) z)
      (u : (E).Fiber (πS z)) (v : D' z) :
      (a₁ ε).val z ξ ((e₀₁).linearEquiv z (u ⊗ₜ[ℂ] v)) =
        (e₁₁).linearEquiv z (pfFamily ε.val z ξ u ⊗ₜ[ℂ] v) := by
    exact hTensorH₁ ε z ξ u v
  have hTensorV₁same (ε : Eps) (z : Z) (ξ : CotangentFiber (n := n + r) z)
      (u : (E').Fiber (πS z)) (v : D z) :
      (b₁ ε).val z ξ ((e₁₀).linearEquiv z (u ⊗ₜ[ℂ] v)) =
        (e₁₁).linearEquiv z (u ⊗ₜ[ℂ]
          verticalCutoffFactor S (E).Fiber A σ A' σ' hA hA' JV b
            (Rq).size Lq ε.val z ξ v) := by
    exact hTensorV₁ ε z ξ u v
  -- The consumer sees precisely the named PDOs selected above and these same symbols.
  exact nonempty_nativeGradedFamilySelection
    (n := n + r) (M := Z) (ι := Eps) (μ := η)
    («N₀₀» := N₀₀) («N₁₀» := N₁₀) («N₀₁» := N₀₁) («N₁₁» := N₁₁)
    (E₀ := fun z ↦ (E).Fiber (πS z)) (E₁ := fun z ↦ (E').Fiber (πS z))
    (F₀ := D) (F₁ := D')
    («e₀₀» := (e₀₀).linearEquiv) («e₁₀» := (e₁₀).linearEquiv)
    («e₀₁» := (e₀₁).linearEquiv) («e₁₁» := (e₁₁).linearEquiv)
    («k₀₀» := k₀₀) («k₁₀» := k₁₀) («k₀₁» := k₀₁) («k₁₁» := k₁₁)
    («c₀» := c₀) («c₁» := c₁) («d₀» := d₀) («d₁» := d₁)
    (U₀Family := nativeU₀) (U₁Family := nativeU₁)
    (V₀Family := nativeV₀) (V₁Family := nativeV₁)
    («pfFamily» := fun ε : Eps ↦ pfFamily ε.val)
    («qfFamily» := fun ε : Eps ↦ qfFamily ε.val)
    («hk₁₀» := g.nativeIso₁₀_pairing_tmul)
    («hk₀₁» := g.nativeIso₀₁_pairing_tmul)
    («hk₁₁» := g.nativeIso₁₁_pairing_tmul)
    (a₀Family := a₀) (a₁Family := a₁)
    (b₀Family := b₀) (b₁Family := b₁)
    (ha₀ := hPrincipalH₀) (ha₁ := hPrincipalH₁)
    (hb₀ := hPrincipalV₀) (hb₁ := hPrincipalV₁)
    (ha₀tensor := hTensorH₀) (ha₁tensor := hTensorH₁same)
    (hb₀tensor := hTensorV₀) (hb₁tensor := hTensorV₁same)

/-- The common native sum and cutoff selection shared by the index comparisons. -/
def associatedSphereNativeSums : AssociatedSphereNativeSums s g :=
  Classical.choice (nonempty_associatedSphereNativeSums s g)

variable (S) in
/-- A designated cotangent metric for the original canonical associated-sphere model. -/
def associatedSphereCutoffMetric :
    letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
    letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
    letI : ChartedSpace Enr Z := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    SmoothCotangentMetric (n := n + r) (M := Z) := by
  letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  letI : ChartedSpace Enr Z := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  exact Classical.choice (SmoothCotangentMetric.nonempty (n := n + r) (M := Z))

/-- The threshold chosen from the geometric comparison for the fixed fiber quantization. -/
def associatedSphereCutoffBound (_g : AssociatedSphereGreenSelection s) : ℝ := sphereContext%[
  Classical.choose (s.exists_cutoff_intrinsic_index_bound (Rq)
    (associatedSphereCutoffMetric S))]

/-- Positivity of the designated geometric cutoff threshold. -/
theorem associatedSphereCutoffBound_pos : 0 < associatedSphereCutoffBound s g := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  exact (Classical.choose_spec (s.exists_cutoff_intrinsic_index_bound (Rq)
    (associatedSphereCutoffMetric S))).1

/-- The designated threshold remains in the original unit cutoff interval. -/
theorem associatedSphereCutoffBound_le_one : associatedSphereCutoffBound s g ≤ 1 := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  exact (Classical.choose_spec (s.exists_cutoff_intrinsic_index_bound (Rq)
    (associatedSphereCutoffMetric S))).2.1

variable (sums : AssociatedSphereNativeSums s g)


/-- The specified cutoff family is elliptic below that same universal geometric threshold. -/
theorem isElliptic_associatedSphereCutoffFamily (ε : Eps)
    (hε : ε.val ≤ associatedSphereCutoffBound s g) :
    sphereContext%[(sums.cutoffFamily ε).IsElliptic] := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  let (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z
  let (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z
  let : TopologicalSpace (TotalSpace Unit sums.nativePlus.Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin sums.nativePlus.rank)) sums.nativePlus.Fiber
  let : TopologicalSpace (TotalSpace Unit sums.nativeMinus.Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin sums.nativeMinus.rank)) sums.nativeMinus.Fiber
  -- Use the same geometric threshold certificate as the index comparison.
  have hAt := (Classical.choose_spec
    (s.exists_cutoff_intrinsic_index_bound (Rq)
      (associatedSphereCutoffMetric S))).2.2
  exact (hAt sums.nativePlus sums.nativeMinus
    ((g.nativeIso₀₀.sum g.nativeIso₁₁).trans sums.sumPlus)
    ((g.nativeIso₁₀.sum g.nativeIso₀₁).trans sums.sumMinus)
    η sums.cutoffFamily sums.cutoff_symbol ε hε).1

end AtiyahSinger
