/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelVerticalSourceEstimates

import all LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelVerticalSourceEstimates

/-!
# Vertical paired limits on the source summand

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
local notation "nativeV₀" => associatedSphereVerticalFamily₀ s g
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
  kernelPairedLimitsSphereMeasureSmoothVerticalSource
  kernelPairedLimitsSphereMeasureFiniteVerticalSource
  associatedSphereKernelPairedLimitsBaseSourceTopologyVerticalSource
  associatedSphereKernelPairedLimitsBaseTargetTopologyVerticalSource
  associatedSphereKernelPairedLimitsSphereSourceTopologyVerticalSource
  associatedSphereKernelPairedLimitsSphereTargetTopologyVerticalSource
  kernelPairedLimitsBaseSourceFiniteRankVerticalSource
  kernelPairedLimitsBaseTargetFiniteRankVerticalSource
  kernelPairedLimitsSphereSourceFiniteRankVerticalSource
  kernelPairedLimitsSphereTargetFiniteRankVerticalSource
  kernelPairedLimitsBaseSourceFiniteDimensionalVerticalSource
  kernelPairedLimitsBaseTargetFiniteDimensionalVerticalSource
  kernelPairedLimitsSphereSourceFiniteDimensionalVerticalSource
  kernelPairedLimitsSphereTargetFiniteDimensionalVerticalSource
  associatedSphereKernelPairedLimitsSourceSourceCornerTopologyVerticalSource
  associatedSphereKernelPairedLimitsTargetSourceCornerTopologyVerticalSource
  associatedSphereKernelPairedLimitsSourceTargetCornerTopologyVerticalSource
  associatedSphereKernelPairedLimitsTargetTargetCornerTopologyVerticalSource
  associatedSphereKernelPairedLimitsNativeSourceSourceTopologyVerticalSource
  associatedSphereKernelPairedLimitsNativeTargetSourceTopologyVerticalSource
  associatedSphereKernelPairedLimitsNativeSourceTargetTopologyVerticalSource
  associatedSphereKernelPairedLimitsNativeTargetTargetTopologyVerticalSource
  kernelPairedLimitsPulledBackBaseSourceFiniteDimensionalVerticalSource
  kernelPairedLimitsPulledBackBaseTargetFiniteDimensionalVerticalSource
  kernelPairedLimitsAssociatedSourceFiniteRankVerticalSource
  kernelPairedLimitsAssociatedTargetFiniteRankVerticalSource
  kernelPairedLimitsAssociatedSourceFiniteDimensionalVerticalSource
  kernelPairedLimitsAssociatedTargetFiniteDimensionalVerticalSource
  associatedSphereKernelPairedLimitsNativeEvenTopologyVerticalSource
  associatedSphereKernelPairedLimitsNativeOddTopologyVerticalSource

private def associatedSphereKernelVerticalMapComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalLimitCompletion₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁) (associatedSphereKernelVerticalNativeAdjoint₀ s g)
    (associatedSphereKernelVerticalResidualSmooth₀ s g) hRV₀ hRV₀a)

private def associatedSphereKernelVerticalBoundComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalMapComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down (associatedSphereKernelVerticalPositiveBound₀ s g)
    (associatedSphereKernelVerticalNegativeBound₀ s g)
    (associatedSphereKernelVerticalPositiveBoundNonneg₀ s g)
    (associatedSphereKernelVerticalNegativeBoundNonneg₀ s g) (ι := ℕ))

private def associatedSphereKernelVerticalSequenceComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalBoundComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down atTop (fun m ↦ (epsSeq m).val)
    (fun m ↦ (epsSeq m).property.1.le) associatedSphereCutoffSequence_tendsto)

private def associatedSphereKernelVerticalFamilyComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalSequenceComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down (fun m ↦ nativeV₀ (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamily₀ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamilySmooth₀ s g (epsSeq m)))

private def associatedSphereKernelVerticalRawLimit₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalFamilyComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down
    (fun m ↦ associatedSphereKernelVerticalPositiveEstimate₀ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalNegativeEstimate₀ s g (epsSeq m)))

include sums in
/-- The native vertical corner approximation and its adjoint have the prescribed limits. -/
theorem associatedSphereKernelVerticalLimit₀ : sphereContext%[
    ∀ (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
      (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
      (RV₀ : AssociatedSphereKernelVertical₀Type s g)
      (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g),
      associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀ →
      associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁ →
      associatedSphereKernelVerticalSmooth₀ s g RV₀ →
      associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a →
      associatedSphereKernelVerticalPaired₀ s g Θ₀₀ Θ₀₁ RV₀ RV₀a] :=
  sphereContext%[by
    intro Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a
    delta associatedSphereKernelVerticalPaired₀
      associatedSphereKernelVerticalCompletion₀ associatedSphereKernelVerticalApproximation₀
      HasNativeCornerPairedLimits
    exact (associatedSphereKernelVerticalRawLimit₀ s g sums
      Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down]

end KernelWitnessTypes

end AtiyahSinger
