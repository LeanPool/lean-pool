/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelVerticalTargetEstimates

import all LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelVerticalTargetEstimates

/-!
# Vertical paired limits on the target summand

The selected vertical cutoff families satisfy both Sobolev error bounds and
converge with their literal metric adjoints on the prescribed native models. The
original vertical residual operators are retained in these limits.
-/
@[expose] public noncomputable section

namespace AtiyahSinger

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

/-! ## Canonical models for the native corner data -/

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

variable (sums : AssociatedSphereNativeSums s g)

/- The selected data are shared with the cutoff and equality files. -/
local notation "nativeV₁" => associatedSphereVerticalFamily₁ s g
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus

local notation "epsSeq" => associatedSphereCutoffSequence

section KernelWitnessTypes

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

-- Use the same canonical instance declarations as the estimate module.
attribute [local instance]
  kernelPairedLimitsSphereMeasureSmoothVerticalTarget
  kernelPairedLimitsSphereMeasureFiniteVerticalTarget
  associatedSphereKernelPairedLimitsBaseSourceTopologyVerticalTarget
  associatedSphereKernelPairedLimitsBaseTargetTopologyVerticalTarget
  associatedSphereKernelPairedLimitsSphereSourceTopologyVerticalTarget
  associatedSphereKernelPairedLimitsSphereTargetTopologyVerticalTarget
  kernelPairedLimitsBaseSourceFiniteRankVerticalTarget
  kernelPairedLimitsBaseTargetFiniteRankVerticalTarget
  kernelPairedLimitsSphereSourceFiniteRankVerticalTarget
  kernelPairedLimitsSphereTargetFiniteRankVerticalTarget
  kernelPairedLimitsBaseSourceFiniteDimensionalVerticalTarget
  kernelPairedLimitsBaseTargetFiniteDimensionalVerticalTarget
  kernelPairedLimitsSphereSourceFiniteDimensionalVerticalTarget
  kernelPairedLimitsSphereTargetFiniteDimensionalVerticalTarget
  associatedSphereKernelPairedLimitsSourceSourceCornerTopologyVerticalTarget
  associatedSphereKernelPairedLimitsTargetSourceCornerTopologyVerticalTarget
  associatedSphereKernelPairedLimitsSourceTargetCornerTopologyVerticalTarget
  associatedSphereKernelPairedLimitsTargetTargetCornerTopologyVerticalTarget
  associatedSphereKernelPairedLimitsNativeSourceSourceTopologyVerticalTarget
  associatedSphereKernelPairedLimitsNativeTargetSourceTopologyVerticalTarget
  associatedSphereKernelPairedLimitsNativeSourceTargetTopologyVerticalTarget
  associatedSphereKernelPairedLimitsNativeTargetTargetTopologyVerticalTarget
  kernelPairedLimitsPulledBackBaseSourceFiniteDimensionalVerticalTarget
  kernelPairedLimitsPulledBackBaseTargetFiniteDimensionalVerticalTarget
  kernelPairedLimitsAssociatedSourceFiniteRankVerticalTarget
  kernelPairedLimitsAssociatedTargetFiniteRankVerticalTarget
  kernelPairedLimitsAssociatedSourceFiniteDimensionalVerticalTarget
  kernelPairedLimitsAssociatedTargetFiniteDimensionalVerticalTarget
  associatedSphereKernelPairedLimitsNativeEvenTopologyVerticalTarget
  associatedSphereKernelPairedLimitsNativeOddTopologyVerticalTarget

private def associatedSphereKernelVerticalMapComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalLimitCompletion₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁) (associatedSphereKernelVerticalNativeAdjoint₁ s g)
    (associatedSphereKernelVerticalResidualSmooth₁ s g) hRV₁ hRV₁a)

private def associatedSphereKernelVerticalBoundComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalMapComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down (associatedSphereKernelVerticalPositiveBound₁ s g)
    (associatedSphereKernelVerticalNegativeBound₁ s g)
    (associatedSphereKernelVerticalPositiveBoundNonneg₁ s g)
    (associatedSphereKernelVerticalNegativeBoundNonneg₁ s g) (ι := ℕ))

private def associatedSphereKernelVerticalSequenceComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalBoundComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down atTop (fun m ↦ (epsSeq m).val)
    (fun m ↦ (epsSeq m).property.1.le) associatedSphereCutoffSequence_tendsto)

private def associatedSphereKernelVerticalFamilyComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalSequenceComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down (fun m ↦ nativeV₁ (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamily₁ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamilySmooth₁ s g (epsSeq m)))

private def associatedSphereKernelVerticalRawLimit₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalFamilyComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down
    (fun m ↦ associatedSphereKernelVerticalPositiveEstimate₁ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalNegativeEstimate₁ s g (epsSeq m)))

include sums in
/-- The native vertical corner approximation and its adjoint have the prescribed limits. -/
theorem associatedSphereKernelVerticalLimit₁ : sphereContext%[
    ∀ (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
      (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
      (RV₁ : AssociatedSphereKernelVertical₁Type s g)
      (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g),
      associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀ →
      associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁ →
      associatedSphereKernelVerticalSmooth₁ s g RV₁ →
      associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a →
      associatedSphereKernelVerticalPaired₁ s g Θ₁₀ Θ₁₁ RV₁ RV₁a] :=
  sphereContext%[by
    intro Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a
    delta associatedSphereKernelVerticalPaired₁
      associatedSphereKernelVerticalCompletion₁ associatedSphereKernelVerticalApproximation₁
      HasNativeCornerPairedLimits
    exact (associatedSphereKernelVerticalRawLimit₁ s g sums
      Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down]

end KernelWitnessTypes

end AtiyahSinger
