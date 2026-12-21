/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelData
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterCoordinateMaps

/-!
# Canonical Sobolev corner coordinates

Identify the four normed targets of the selected coordinates with the fixed
corner completions before applying the abstract index comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section KernelParameter

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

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
local notation "ν" => s.fiberMeasure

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

variable (g : AssociatedSphereGreenSelection s)

local notation "N₀₀" => g.native₀₀
local notation "N₁₀" => g.native₁₀
local notation "N₀₁" => g.native₀₁
local notation "N₁₁" => g.native₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "X₀₀" => g.nativeMetric₀₀.L2SectionSpace η
local notation "X₁₀" => g.nativeMetric₁₀.L2SectionSpace η
local notation "X₀₁" => g.nativeMetric₀₁.L2SectionSpace η
local notation "X₁₁" => g.nativeMetric₁₁.L2SectionSpace η

variable (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

-- These terms use the atlas and measure supplied by the current seed.
local macro "sphereContext%[" t:term "]" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  let sphereDimension := Lean.mkIdent `r
  let base := Lean.mkIdent `B
  `(letI : IsSmoothPositiveMeasure (n := $sphereDimension) ν :=
    ($seed).fiberMeasure_smooth
   letI : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n :=
     $sphereDimension) ν
   letI : TopologicalSpace (TotalSpace Unit (E).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
   letI : TopologicalSpace (TotalSpace Unit (E').Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
   letI : TopologicalSpace (TotalSpace Unit (F).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
   letI : TopologicalSpace (TotalSpace Unit (F').Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
   letI : IsFiniteRank (E).Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
   letI : IsFiniteRank (E').Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
   letI : IsFiniteRank (F).Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
   letI : IsFiniteRank (F').Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
   letI : ∀ x : $base, FiniteDimensional ℂ ((E).Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x
   letI : ∀ x : $base, FiniteDimensional ℂ ((E').Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x
   letI : ∀ x : Y, FiniteDimensional ℂ ((F).Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x
   letI : ∀ x : Y, FiniteDimensional ℂ ((F').Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x
   letI : TopologicalSpace (TotalSpace Unit T) :=
     pullbackTensorTotalTopology πS (E).Fiber D
   letI : TopologicalSpace (TotalSpace Unit U) :=
     pullbackTensorTotalTopology πS (E').Fiber D
   letI : TopologicalSpace (TotalSpace Unit T') :=
     pullbackTensorTotalTopology πS (E).Fiber D'
   letI : TopologicalSpace (TotalSpace Unit U') :=
     pullbackTensorTotalTopology πS (E').Fiber D'
   letI : IsFiniteMeasure $measure :=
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
   letI : TopologicalSpace (TotalSpace Unit (N₀₀).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₁₀).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₀₁).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₁₁).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber
   letI : ∀ z : Z, FiniteDimensional ℂ ((E).Fiber (πS z)) :=
     fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)
   letI : ∀ z : Z, FiniteDimensional ℂ ((E').Fiber (πS z)) :=
     fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)
   letI : IsFiniteRank D := isFiniteRank_associatedEquivariant ($principal).toIsPrincipalBundle σ
   letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant ($principal).toIsPrincipalBundle σ'
   letI : ∀ z : Z, FiniteDimensional ℂ (D z) :=
     fun z ↦ finite_fiber («E» := D) z
   letI : ∀ z : Z, FiniteDimensional ℂ (D' z) :=
     fun z ↦ finite_fiber («E» := D') z
   $t)


/-- The explicit positive first-order corner carrier. -/
def associatedSphereKernelPositiveSourceCanonicalCorner :=
  sphereContext%[(⟨WithLp 2 ((Li).SobolevSpace 1 × (Lo₁).SobolevSpace 1),
    inferInstance, inferInstance⟩ : AssociatedSphereCoordinateCarrier)]

/-- The explicit negative first-order corner carrier. -/
def associatedSphereKernelNegativeSourceCanonicalCorner :=
  sphereContext%[(⟨WithLp 2 ((Lo).SobolevSpace 1 × (Li₁).SobolevSpace 1),
    inferInstance, inferInstance⟩ : AssociatedSphereCoordinateCarrier)]

/-- The explicit positive zero-order corner carrier. -/
def associatedSphereKernelPositiveTargetCanonicalCorner :=
  sphereContext%[(⟨WithLp 2 (X₀₀ × X₁₁), inferInstance, inferInstance⟩ :
    AssociatedSphereCoordinateCarrier)]

/-- The explicit negative zero-order corner carrier. -/
def associatedSphereKernelNegativeTargetCanonicalCorner :=
  sphereContext%[(⟨WithLp 2 (X₁₀ × X₀₁), inferInstance, inferInstance⟩ :
    AssociatedSphereCoordinateCarrier)]

/-- The positive source coordinate uses the prescribed first-order corner carrier. -/
theorem associatedSphereKernelPositiveSourceCornerEq :
    associatedSphereKernelPositiveSourceCornerCarrier s g sums =
      associatedSphereKernelPositiveSourceCanonicalCorner s g := rfl

/-- The negative source coordinate uses the prescribed first-order corner carrier. -/
theorem associatedSphereKernelNegativeSourceCornerEq :
    associatedSphereKernelNegativeSourceCornerCarrier s g sums =
      associatedSphereKernelNegativeSourceCanonicalCorner s g := rfl

/-- The positive target coordinate uses the prescribed zero-order corner carrier. -/
theorem associatedSphereKernelPositiveTargetCornerEq :
    associatedSphereKernelPositiveTargetCornerCarrier s g sums =
      associatedSphereKernelPositiveTargetCanonicalCorner s g := rfl

/-- The negative target coordinate uses the prescribed zero-order corner carrier. -/
theorem associatedSphereKernelNegativeTargetCornerEq :
    associatedSphereKernelNegativeTargetCornerCarrier s g sums =
      associatedSphereKernelNegativeTargetCanonicalCorner s g := rfl

/-- Reuse the positive source equivalence on the explicitly identified corner carrier. -/
def associatedSphereKernelPositiveSourceIndexCoordinate : associatedSphereCoordinateEquivType
    (associatedSphereKernelPositiveSourceCarrier s g sums)
    (associatedSphereKernelPositiveSourceCanonicalCorner s g) :=
  cast (congrArg (associatedSphereCoordinateEquivType
    (associatedSphereKernelPositiveSourceCarrier s g sums))
    (associatedSphereKernelPositiveSourceCornerEq s g sums))
    (associatedSphereKernelPositiveSourceEquiv s g sums coordinates)

/-- Reuse the negative source equivalence on the explicitly identified corner carrier. -/
def associatedSphereKernelNegativeSourceIndexCoordinate : associatedSphereCoordinateEquivType
    (associatedSphereKernelNegativeSourceCarrier s g sums)
    (associatedSphereKernelNegativeSourceCanonicalCorner s g) :=
  cast (congrArg (associatedSphereCoordinateEquivType
    (associatedSphereKernelNegativeSourceCarrier s g sums))
    (associatedSphereKernelNegativeSourceCornerEq s g sums))
    (associatedSphereKernelNegativeSourceEquiv s g sums kernel)

/-- Reuse the positive target equivalence on the explicitly identified corner carrier. -/
def associatedSphereKernelPositiveTargetIndexCoordinate : associatedSphereCoordinateEquivType
    (associatedSphereKernelPositiveTargetCarrier s g sums)
    (associatedSphereKernelPositiveTargetCanonicalCorner s g) :=
  cast (congrArg (associatedSphereCoordinateEquivType
    (associatedSphereKernelPositiveTargetCarrier s g sums))
    (associatedSphereKernelPositiveTargetCornerEq s g sums))
    (associatedSphereKernelPositiveTargetEquiv s g sums kernel)

/-- Reuse the negative target equivalence on the explicitly identified corner carrier. -/
def associatedSphereKernelNegativeTargetIndexCoordinate : associatedSphereCoordinateEquivType
    (associatedSphereKernelNegativeTargetCarrier s g sums)
    (associatedSphereKernelNegativeTargetCanonicalCorner s g) :=
  cast (congrArg (associatedSphereCoordinateEquivType
    (associatedSphereKernelNegativeTargetCarrier s g sums))
    (associatedSphereKernelNegativeTargetCornerEq s g sums))
    (associatedSphereKernelNegativeTargetEquiv s g sums coordinates)

end KernelParameter

end AtiyahSinger
