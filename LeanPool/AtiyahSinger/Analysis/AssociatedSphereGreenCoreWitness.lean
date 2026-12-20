/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSpherePositiveSeed

/-!
# Coherent witnesses for the associated-sphere Green models

Select the native models, local reverse horizontal pieces and graded operators
from one graded-kernel certificate. The same selections supply the four Green
frames and the later dependent adjoint and graph records.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

/-- Select four compatible native models and their common certificate. -/
structure AssociatedSphereNativeModelSelection
    {Metric₀₀ : Type*} {Metric₁₀ : Type*} {Metric₀₁ : Type*} {Metric₁₁ : Type*}
    {Model₀₀ : Metric₀₀ → Type*} {Model₁₀ : Metric₁₀ → Type*}
    {Model₀₁ : Metric₀₁ → Type*} {Model₁₁ : Metric₁₁ → Type*}
    (certificate : ∀ metric₀₀ metric₁₀ metric₀₁ metric₁₁,
      Model₀₀ metric₀₀ → Model₁₀ metric₁₀ → Model₀₁ metric₀₁ → Model₁₁ metric₁₁ → Prop) where
  /-- The atlas metric in the source-source corner. -/
  metric₀₀ : Metric₀₀
  /-- The atlas metric in the target-source corner. -/
  metric₁₀ : Metric₁₀
  /-- The atlas metric in the source-target corner. -/
  metric₀₁ : Metric₀₁
  /-- The atlas metric in the target-target corner. -/
  metric₁₁ : Metric₁₁
  /-- The native model of the source-source atlas metric. -/
  model₀₀ : Model₀₀ metric₀₀
  /-- The native model of the target-source atlas metric. -/
  model₁₀ : Model₁₀ metric₁₀
  /-- The native model of the source-target atlas metric. -/
  model₀₁ : Model₀₁ metric₀₁
  /-- The native model of the target-target atlas metric. -/
  model₁₁ : Model₁₁ metric₁₁
  /-- The certificate relating the selected data. -/
  spec : certificate metric₀₀ metric₁₀ metric₀₁ metric₁₁ model₀₀ model₁₀ model₀₁ model₁₁

/-- Select four compatible native models and their common certificate. -/
def associatedSphereChooseFourNativeModels
    {Metric₀₀ : Type*} {Metric₁₀ : Type*} {Metric₀₁ : Type*} {Metric₁₁ : Type*}
    {Model₀₀ : Metric₀₀ → Type*} {Model₁₀ : Metric₁₀ → Type*}
    {Model₀₁ : Metric₀₁ → Type*} {Model₁₁ : Metric₁₁ → Type*}
    {certificate : ∀ metric₀₀ metric₁₀ metric₀₁ metric₁₁,
      Model₀₀ metric₀₀ → Model₁₀ metric₁₀ → Model₀₁ metric₀₁ → Model₁₁ metric₁₁ → Prop}
    (witnesses : ∃ metric₀₀ metric₁₀ metric₀₁ metric₁₁,
      ∃ (model₀₀ : Model₀₀ metric₀₀) (model₁₀ : Model₁₀ metric₁₀)
        (model₀₁ : Model₀₁ metric₀₁) (model₁₁ : Model₁₁ metric₁₁),
      certificate metric₀₀ metric₁₀ metric₀₁ metric₁₁ model₀₀ model₁₀ model₀₁ model₁₁) :
    AssociatedSphereNativeModelSelection certificate :=
  Classical.choice (by
    obtain ⟨metric₀₀, metric₁₀, metric₀₁, metric₁₁, model₀₀, model₁₀, model₀₁, model₁₁, proof⟩ :=
      witnesses
    exact ⟨⟨metric₀₀, metric₁₀, metric₀₁, metric₁₁, model₀₀, model₁₀, model₀₁, model₁₁, proof⟩⟩)

/-- Select the local cutoffs, exact reverse pieces and their remaining certificate. -/
structure AssociatedSphereLocalAdjointSelection
    {Cutoff : Type*} {Adjoints : Type*}
    (smooth supported plateau : Cutoff → Prop)
    (coordinates : ∀ cutoff, smooth cutoff → supported cutoff → Adjoints → Prop)
    (conclusion : Adjoints → Prop) where
  /-- The chosen finite cutoff family. -/
  cutoff : Cutoff
  /-- The cutoffs are smooth. -/
  hsmooth : smooth cutoff
  /-- The cutoffs are subordinate to the prescribed charts. -/
  hsupport : supported cutoff
  /-- The cutoffs equal one on the required support. -/
  hplateau : plateau cutoff
  /-- The exact reverse horizontal pieces. -/
  adjoints : Adjoints
  /-- The prescribed coordinate formula for the reverse pieces. -/
  hcoordinates : coordinates cutoff hsmooth hsupport adjoints
  /-- The remaining conclusions for these same pieces. -/
  hconclusion : conclusion adjoints

/-- Select the local cutoffs, exact reverse pieces and their remaining certificate. -/
def associatedSphereChooseLocalAdjoint
    {Cutoff : Type*} {Adjoints : Type*}
    {smooth supported plateau : Cutoff → Prop}
    {coordinates : ∀ cutoff, smooth cutoff → supported cutoff → Adjoints → Prop}
    {conclusion : Adjoints → Prop}
    (witnesses : HasLocalAdjointWitness smooth supported plateau coordinates conclusion) :
    AssociatedSphereLocalAdjointSelection smooth supported plateau coordinates conclusion :=
  Classical.choice (by
    obtain ⟨cutoff, hsmooth, hsupport, hplateau, adjoints, hcoordinates, hconclusion⟩ := witnesses
    exact ⟨⟨cutoff, hsmooth, hsupport, hplateau, adjoints, hcoordinates, hconclusion⟩⟩)

/-- Select two dependent witnesses from their common existence certificate. -/
structure AssociatedSphereDependentPairSelection {First : Type*} {Second : First → Type*}
    (certificate : ∀ first, Second first → Prop) where
  /-- The first selected witness. -/
  first : First
  /-- The second witness, dependent on the first. -/
  second : Second first
  /-- The certificate relating the selected data. -/
  spec : certificate first second

/-- Select two dependent witnesses from their common existence certificate. -/
def associatedSphereChooseDependentPair {First : Type*} {Second : First → Type*}
    {certificate : ∀ first, Second first → Prop}
    (witnesses : ∃ first second, certificate first second) :
    AssociatedSphereDependentPairSelection certificate :=
  Classical.choice (by
    obtain ⟨first, second, proof⟩ := witnesses
    exact ⟨⟨first, second, proof⟩⟩)

section GreenProduction

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere continuousSMul_orthogonalSphereCotangent
  lieGroup_orthogonalGroup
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
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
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

/-! The local instances are the same canonical models used in the original core call. -/
/-- The original smooth positive sphere measure. -/
local instance greenCoreWitnessSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenCoreWitnessSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenCoreWitnessBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenCoreWitnessBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenCoreWitnessSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenCoreWitnessSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenCoreWitnessBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenCoreWitnessBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenCoreWitnessSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenCoreWitnessSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenCoreWitnessBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenCoreWitnessBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenCoreWitnessSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenCoreWitnessSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenCoreWitnessSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenCoreWitnessTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenCoreWitnessSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenCoreWitnessTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D'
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


/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₀₀OfNative : sphereContext%[
    ∀ (l : ContinuousHermitianMetric T)
      (_native : NativeAtlasMetricModel A₀₀ l (s.baseSource.rank * s.fiberSource.rank)),
      (A₀₀).IsSmoothHermitianMetric l → (∀ (p : P) (y : Y)
        (u v : s.baseSource.Fiber (projection p)) (a b :
      s.fiberSource.Fiber y),
        (l.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ p y (v ⊗ₜ[ℂ] b)) =
          (h).pairing (projection p) u v * (k).pairing y a b) → AssociatedSphereGreenFrame₀₀ s] :=
  sphereContext%[fun l native hl hpure ↦
    letI := modelTopology (EuclideanSpace ℂ (Fin native.bundle.rank)) native.bundle.Fiber
    { atlasMetric₀₀ := l
      native₀₀ := native.bundle
      nativeMetric₀₀ := native.metric
      nativeIso₀₀ := native.comparison.iso
      nativeIso₀₀_smooth := native.comparison.smooth_to_native
      nativeIso₀₀_symm_smooth := native.comparison.smooth_from_native
      atlasMetric₀₀_smooth := hl
      native₀₀_rank := native.rank_eq
      atlasMetric₀₀_pure := hpure
      nativeIso₀₀_isometry := native.pairing_eq }]

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₁₀OfNative : sphereContext%[
    ∀ (l : ContinuousHermitianMetric U)
      (_native : NativeAtlasMetricModel A₁₀ l (s.baseTarget.rank * s.fiberSource.rank)),
      (A₁₀).IsSmoothHermitianMetric l → (∀ (p : P) (y : Y)
        (u v : s.baseTarget.Fiber (projection p)) (a b :
      s.fiberSource.Fiber y),
        (l.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ p y (v ⊗ₜ[ℂ] b)) =
          (h').pairing (projection p) u v * (k).pairing y a b) → AssociatedSphereGreenFrame₁₀ s] :=
  sphereContext%[fun l native hl hpure ↦
    letI := modelTopology (EuclideanSpace ℂ (Fin native.bundle.rank)) native.bundle.Fiber
    { atlasMetric₁₀ := l
      native₁₀ := native.bundle
      nativeMetric₁₀ := native.metric
      nativeIso₁₀ := native.comparison.iso
      nativeIso₁₀_smooth := native.comparison.smooth_to_native
      nativeIso₁₀_symm_smooth := native.comparison.smooth_from_native
      atlasMetric₁₀_smooth := hl
      native₁₀_rank := native.rank_eq
      atlasMetric₁₀_pure := hpure
      nativeIso₁₀_isometry := native.pairing_eq }]

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₀₁OfNative : sphereContext%[
    ∀ (l : ContinuousHermitianMetric T')
      (_native : NativeAtlasMetricModel A₀₁ l (s.baseSource.rank * s.fiberTarget.rank)),
      (A₀₁).IsSmoothHermitianMetric l → (∀ (p : P) (y : Y)
        (u v : s.baseSource.Fiber (projection p)) (a b :
      s.fiberTarget.Fiber y),
        (l.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ' p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ' p y (v ⊗ₜ[ℂ] b)) =
          (h).pairing (projection p) u v * (k').pairing y a b) → AssociatedSphereGreenFrame₀₁ s] :=
  sphereContext%[fun l native hl hpure ↦
    letI := modelTopology (EuclideanSpace ℂ (Fin native.bundle.rank)) native.bundle.Fiber
    { atlasMetric₀₁ := l
      native₀₁ := native.bundle
      nativeMetric₀₁ := native.metric
      nativeIso₀₁ := native.comparison.iso
      nativeIso₀₁_smooth := native.comparison.smooth_to_native
      nativeIso₀₁_symm_smooth := native.comparison.smooth_from_native
      atlasMetric₀₁_smooth := hl
      native₀₁_rank := native.rank_eq
      atlasMetric₀₁_pure := hpure
      nativeIso₀₁_isometry := native.pairing_eq }]

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₁₁OfNative : sphereContext%[
    ∀ (l : ContinuousHermitianMetric U')
      (_native : NativeAtlasMetricModel A₁₁ l (s.baseTarget.rank * s.fiberTarget.rank)),
      (A₁₁).IsSmoothHermitianMetric l → (∀ (p : P) (y : Y)
        (u v : s.baseTarget.Fiber (projection p)) (a b :
      s.fiberTarget.Fiber y),
        (l.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ' p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ' p y (v ⊗ₜ[ℂ] b)) =
          (h').pairing (projection p) u v * (k').pairing y a b) → AssociatedSphereGreenFrame₁₁ s] :=
  sphereContext%[fun l native hl hpure ↦
    letI := modelTopology (EuclideanSpace ℂ (Fin native.bundle.rank)) native.bundle.Fiber
    { atlasMetric₁₁ := l
      native₁₁ := native.bundle
      nativeMetric₁₁ := native.metric
      nativeIso₁₁ := native.comparison.iso
      nativeIso₁₁_smooth := native.comparison.smooth_to_native
      nativeIso₁₁_symm_smooth := native.comparison.smooth_from_native
      atlasMetric₁₁_smooth := hl
      native₁₁_rank := native.rank_eq
      atlasMetric₁₁_pure := hpure
      nativeIso₁₁_isometry := native.pairing_eq }]

/-- Construct the horizontal adjoint on the two fixed Green frames. -/
def associatedSphereHorizontalAdjoint₀OfFrames
    (frame₀₀ : AssociatedSphereGreenFrame₀₀ s)
    (frame₁₀ : AssociatedSphereGreenFrame₁₀ s) : sphereContext%[
    ∀ (β₀ : Fin s.localization.size → B → ℝ)
      (hβ₀ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (β₀ i))
      (hsβ₀ : ∀ i, tsupport (β₀ i) ⊆ (S.trivialization (s.localization.center i)).baseSet)
      (_hβ₀one : ∀ i, ∀ x ∈ (s.localization.piece i).chart.symm ''
        (tsupport (s.localization.piece i).input.cutoff ∪
          tsupport (s.localization.piece i).output.cutoff), β₀ i x = 1)
      (H₀' : Fin s.localization.size → (A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections)
      (_hH₀formula : AssociatedSphereHorizontalPieceAdjoint₀Formula s β₀ hβ₀ hsβ₀ H₀')
      (H₀a : (A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections)
      (_hH₀sum : H₀a = ∑ i, H₀' i)
      (_hH₀ : AssociatedSphereHorizontalAdjoint₀Pairing s
        frame₀₀.atlasMetric₀₀ frame₁₀.atlasMetric₁₀ H₀a),
      AssociatedSphereHorizontalAdjoint₀ s] :=
  sphereContext%[fun β₀ hβ₀ hsβ₀ hβ₀one H₀' hH₀formula H₀a hH₀sum hH₀ ↦
    {
    toAssociatedSphereGreenFrame₀₀ := frame₀₀
    toAssociatedSphereGreenFrame₁₀ := frame₁₀
    baseAdjointCutoff₀ := β₀
    baseAdjointCutoff₀_smooth := hβ₀
    baseAdjointCutoff₀_support := hsβ₀
    baseAdjointCutoff₀_one := hβ₀one
    horizontalPieceAdjoint₀ := H₀'
    horizontalPieceAdjoint₀_formula := hH₀formula
    horizontalAdjoint₀ := H₀a
    horizontalAdjoint₀_sum := hH₀sum
    horizontal₀_adjoint := hH₀ }]

/-- Construct the horizontal adjoint on the two fixed Green frames. -/
def associatedSphereHorizontalAdjoint₁OfFrames
    (frame₀₁ : AssociatedSphereGreenFrame₀₁ s)
    (frame₁₁ : AssociatedSphereGreenFrame₁₁ s) : sphereContext%[
    ∀ (β₁ : Fin s.localization.size → B → ℝ)
      (hβ₁ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (β₁ i))
      (hsβ₁ : ∀ i, tsupport (β₁ i) ⊆ (S.trivialization (s.localization.center i)).baseSet)
      (_hβ₁one : ∀ i, ∀ x ∈ (s.localization.piece i).chart.symm ''
        (tsupport (s.localization.piece i).input.cutoff ∪
          tsupport (s.localization.piece i).output.cutoff), β₁ i x = 1)
      (H₁' : Fin s.localization.size → (A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections)
      (_hH₁formula : AssociatedSphereHorizontalPieceAdjoint₁Formula s β₁ hβ₁ hsβ₁ H₁')
      (H₁a : (A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections)
      (_hH₁sum : H₁a = ∑ i, H₁' i)
      (_hH₁ : AssociatedSphereHorizontalAdjoint₁Pairing s
        frame₀₁.atlasMetric₀₁ frame₁₁.atlasMetric₁₁ H₁a),
      AssociatedSphereHorizontalAdjoint₁ s] :=
  sphereContext%[fun β₁ hβ₁ hsβ₁ hβ₁one H₁' hH₁formula H₁a hH₁sum hH₁ ↦
    {
    toAssociatedSphereGreenFrame₀₁ := frame₀₁
    toAssociatedSphereGreenFrame₁₁ := frame₁₁
    baseAdjointCutoff₁ := β₁
    baseAdjointCutoff₁_smooth := hβ₁
    baseAdjointCutoff₁_support := hsβ₁
    baseAdjointCutoff₁_one := hβ₁one
    horizontalPieceAdjoint₁ := H₁'
    horizontalPieceAdjoint₁_formula := hH₁formula
    horizontalAdjoint₁ := H₁a
    horizontalAdjoint₁_sum := hH₁sum
    horizontal₁_adjoint := hH₁ }]

/-- The graded-kernel certificate with the two fixed equivariant fiber operators. -/
def AssociatedSphereGreenCoreTail
    (hQA : (QA).IsEquivariant IG σ σ' hA hA')
    (hJA : (JA).IsEquivariant IG σ' σ hA' hA) : Prop :=
  sphereContext%[HasAssociatedGradedKernelCoreRealizationInAtlas S (E).Fiber F F' σ σ' k k'
    (E').Fiber C h h' ν s.fiberMeasure_invariant
    (HasAssociatedGradedKernelRangeIndexData S (E).Fiber F F' σ σ' hσ hσ' (E').Fiber
      C ν Q hQell hQ) A A' hA hA' QA JA hQA hJA]

end GreenProduction

end AtiyahSinger
