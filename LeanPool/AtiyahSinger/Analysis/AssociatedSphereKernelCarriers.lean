/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCoordinateWitness

/-!
# Native corner carriers and exact smooth identities

The fixed Green models and native sums determine the completion carriers,
bounded realization types, prescribed smooth-section identities and reverse
Sobolev graph estimates used in the kernel comparison.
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
local notation "ν" => s.fiberMeasure
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth

/-! ## Canonical models for the native corner data -/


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
local notation "H₀" => s.localization.horizontalLift S s.baseSource.Fiber A σ s.baseTarget.Fiber hA
local notation "H₁" =>
  s.localization.horizontalLift S s.baseSource.Fiber A' σ' s.baseTarget.Fiber hA'

variable (g : AssociatedSphereGreenSelection s)


local notation "N₀₀" => g.native₀₀
local notation "S₀₀" => g.sectionEquiv₀₀

local notation "N₁₀" => g.native₁₀
local notation "S₁₀" => g.sectionEquiv₁₀

local notation "N₀₁" => g.native₀₁
local notation "S₀₁" => g.sectionEquiv₀₁

local notation "N₁₁" => g.native₁₁
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "L" => g.graded
local notation "Even" => g.Even
local notation "H₀a" => g.horizontalAdjoint₀
local notation "V₀a" => g.verticalAdjoint₀
local notation "H₁a" => g.horizontalAdjoint₁
local notation "V₁a" => g.verticalAdjoint₁
local notation "i₀₀" => g.inclusion₀₀
local notation "i₁₀" => g.inclusion₁₀
local notation "i₀₁" => g.inclusion₀₁
local notation "i₁₁" => g.inclusion₁₁
/- The selected data are shared with the cutoff and equality files. -/
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
local notation "hPlus₀" => sums.plus₀_smooth
local notation "hPlus₁" => sums.plus₁_smooth
local notation "hMinus₀" => sums.minus₀_smooth
local notation "hMinus₁" => sums.minus₁_smooth
local notation "Dplus" => sums.presentationPlus
local notation "Dminus" => sums.presentationMinus
local notation "Φplus" => smoothSectionSumEquiv sums.sumPlus.linearEquiv hPlus₀ hPlus₁
local notation "Φminus" => smoothSectionSumEquiv sums.sumMinus.linearEquiv hMinus₀ hMinus₁

local notation "X₀₀" => g.nativeMetric₀₀.L2SectionSpace η
local notation "X₁₀" => g.nativeMetric₁₀.L2SectionSpace η
local notation "X₀₁" => g.nativeMetric₀₁.L2SectionSpace η
local notation "X₁₁" => g.nativeMetric₁₁.L2SectionSpace η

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

/-- The smooth measure selected by the sphere seed. -/
local instance kernelCarriersSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth

/-- Finiteness of the selected sphere measure. -/
local instance kernelCarriersSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelCarriersBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelCarriersBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelCarriersSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelCarriersSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelCarriersBaseSourceFiniteRank : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelCarriersBaseTargetFiniteRank : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelCarriersSphereSourceFiniteRank : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelCarriersSphereTargetFiniteRank : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelCarriersBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelCarriersBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelCarriersSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelCarriersSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelCarriersSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelCarriersTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelCarriersSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelCarriersTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelCarriersNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelCarriersNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelCarriersNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelCarriersNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelCarriersPulledBackBaseSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelCarriersPulledBackBaseTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelCarriersAssociatedSourceFiniteRank : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelCarriersAssociatedTargetFiniteRank : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelCarriersAssociatedSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelCarriersAssociatedTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelCarriersNativeEvenTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelCarriersNativeOddTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

/-- The zero-order native completion equivalence of corner ₀₀. -/
abbrev AssociatedSphereKernelZero₀₀Type : Type _ :=
  sphereContext%[(Li).SobolevSpace 0 ≃L[ℂ] X₀₀]

/-- The zero-order native completion equivalence of corner ₁₀. -/
abbrev AssociatedSphereKernelZero₁₀Type : Type _ :=
  sphereContext%[(Lo).SobolevSpace 0 ≃L[ℂ] X₁₀]

/-- The zero-order native completion equivalence of corner ₀₁. -/
abbrev AssociatedSphereKernelZero₀₁Type : Type _ :=
  sphereContext%[(Li₁).SobolevSpace 0 ≃L[ℂ] X₀₁]

/-- The zero-order native completion equivalence of corner ₁₁. -/
abbrev AssociatedSphereKernelZero₁₁Type : Type _ :=
  sphereContext%[(Lo₁).SobolevSpace 0 ≃L[ℂ] X₁₁]

/-- The first-order Sobolev coordinate equivalence of the odd native sum. -/
abbrev AssociatedSphereKernelPhiMinusType : Type _ :=
  sphereContext%[(Dminus).SobolevSpace 1 ≃L[ℂ]
      WithLp 2 ((Lo).SobolevSpace 1 × (Li₁).SobolevSpace 1)]

/-- The zero-order Sobolev coordinate equivalence into the even native sum. -/
abbrev AssociatedSphereKernelPsiPlusType : Type _ :=
  sphereContext%[(Dplus).SobolevSpace 0 ≃L[ℂ] Even]

/-- The bounded realization of the vertical for row ₀. -/
abbrev AssociatedSphereKernelVertical₀Type : Type _ :=
  sphereContext%[(Li).SobolevSpace 1 →L[ℂ] (Li₁).SobolevSpace 0]

/-- The bounded realization of the vertical for row ₁. -/
abbrev AssociatedSphereKernelVertical₁Type : Type _ :=
  sphereContext%[(Lo).SobolevSpace 1 →L[ℂ] (Lo₁).SobolevSpace 0]

/-- The bounded realization of the horizontal adjoint for row ₀. -/
abbrev AssociatedSphereKernelHorizontalAdjoint₀Type : Type _ :=
  sphereContext%[(Lo).SobolevSpace 1 →L[ℂ] (Li).SobolevSpace 0]

/-- The bounded realization of the horizontal adjoint for row ₁. -/
abbrev AssociatedSphereKernelHorizontalAdjoint₁Type : Type _ :=
  sphereContext%[(Lo₁).SobolevSpace 1 →L[ℂ] (Li₁).SobolevSpace 0]

/-- The bounded realization of the vertical adjoint for row ₀. -/
abbrev AssociatedSphereKernelVerticalAdjoint₀Type : Type _ :=
  sphereContext%[(Li₁).SobolevSpace 1 →L[ℂ] (Li).SobolevSpace 0]

/-- The bounded realization of the vertical adjoint for row ₁. -/
abbrev AssociatedSphereKernelVerticalAdjoint₁Type : Type _ :=
  sphereContext%[(Lo₁).SobolevSpace 1 →L[ℂ] (Lo).SobolevSpace 0]

/-- Agreement of the zero-order completion with smooth inclusion in corner ₀₀. -/
def associatedSphereKernelZeroSmooth₀₀ : sphereContext%[
    AssociatedSphereKernelZero₀₀Type s g → Prop] :=
  sphereContext%[fun sobolevZero₀₀ ↦
      ∀ a : (A₀₀).smoothSections,
      sobolevZero₀₀ ((Li).smoothToSobolev 0 a) = i₀₀ a]

/-- Agreement of the zero-order completion with smooth inclusion in corner ₁₀. -/
def associatedSphereKernelZeroSmooth₁₀ : sphereContext%[
    AssociatedSphereKernelZero₁₀Type s g → Prop] :=
  sphereContext%[fun sobolevZero₁₀ ↦
      ∀ a : (A₁₀).smoothSections,
      sobolevZero₁₀ ((Lo).smoothToSobolev 0 a) = i₁₀ a]

/-- Agreement of the zero-order completion with smooth inclusion in corner ₀₁. -/
def associatedSphereKernelZeroSmooth₀₁ : sphereContext%[
    AssociatedSphereKernelZero₀₁Type s g → Prop] :=
  sphereContext%[fun sobolevZero₀₁ ↦
      ∀ a : (A₀₁).smoothSections,
      sobolevZero₀₁ ((Li₁).smoothToSobolev 0 a) = i₀₁ a]

/-- Agreement of the zero-order completion with smooth inclusion in corner ₁₁. -/
def associatedSphereKernelZeroSmooth₁₁ : sphereContext%[
    AssociatedSphereKernelZero₁₁Type s g → Prop] :=
  sphereContext%[fun sobolevZero₁₁ ↦
      ∀ a : (A₁₁).smoothSections,
      sobolevZero₁₁ ((Lo₁).smoothToSobolev 0 a) = i₁₁ a]

/-- The exact smooth identity for the first-order odd sum coordinate. -/
def associatedSphereKernelPhiMinusSmooth : sphereContext%[
    AssociatedSphereKernelPhiMinusType s g sums → Prop] :=
  sphereContext%[fun phiMinus ↦
      ∀ (a : (A₁₀).smoothSections) (w : (A₀₁).smoothSections),
      phiMinus ((Dminus).smoothToSobolev 1 (Φminus (S₁₀ a, S₀₁ w))) =
        WithLp.toLp 2 ((Lo).smoothToSobolev 1 a, (Li₁).smoothToSobolev 1 w)]

/-- The exact smooth identity for the zero-order even sum coordinate. -/
def associatedSphereKernelPsiPlusSmooth : sphereContext%[
    AssociatedSphereKernelPsiPlusType s g sums → Prop] :=
  sphereContext%[fun psiPlus ↦
      ∀ (a : (A₀₀).smoothSections) (w : (A₁₁).smoothSections),
      psiPlus ((Dplus).smoothToSobolev 0 (Φplus (S₀₀ a, S₁₁ w))) =
        WithLp.toLp 2 (i₀₀ a, i₁₁ w)]

/-- Agreement of the vertical realization in row ₀ with the original smooth operator. -/
def associatedSphereKernelVerticalSmooth₀ : sphereContext%[
    AssociatedSphereKernelVertical₀Type s g → Prop] :=
  sphereContext%[fun verticalRealization₀ ↦
      ∀ a : (A₀₀).smoothSections,
      verticalRealization₀ ((Li).smoothToSobolev 1 a) = (Li₁).smoothToSobolev 0 (V₀ a)]

/-- Agreement of the vertical realization in row ₁ with the original smooth operator. -/
def associatedSphereKernelVerticalSmooth₁ : sphereContext%[
    AssociatedSphereKernelVertical₁Type s g → Prop] :=
  sphereContext%[fun verticalRealization₁ ↦
      ∀ a : (A₁₀).smoothSections,
      verticalRealization₁ ((Lo).smoothToSobolev 1 a) = (Lo₁).smoothToSobolev 0 (V₁ a)]

/-- Agreement of the horizontal adjoint realization in row ₀ with the original smooth operator. -/
def associatedSphereKernelHorizontalAdjointSmooth₀ : sphereContext%[
    AssociatedSphereKernelHorizontalAdjoint₀Type s g → Prop] :=
  sphereContext%[fun horizontalAdjointRealization₀ ↦
      ∀ a : (A₁₀).smoothSections,
      horizontalAdjointRealization₀ ((Lo).smoothToSobolev 1 a) = (Li).smoothToSobolev 0 (H₀a a)]

/-- Agreement of the horizontal adjoint realization in row ₁ with the original smooth operator. -/
def associatedSphereKernelHorizontalAdjointSmooth₁ : sphereContext%[
    AssociatedSphereKernelHorizontalAdjoint₁Type s g → Prop] :=
  sphereContext%[fun horizontalAdjointRealization₁ ↦
      ∀ a : (A₁₁).smoothSections,
      horizontalAdjointRealization₁ ((Lo₁).smoothToSobolev 1 a) = (Li₁).smoothToSobolev 0 (H₁a a)]

/-- Agreement of the vertical adjoint realization in row ₀ with the original smooth operator. -/
def associatedSphereKernelVerticalAdjointSmooth₀ : sphereContext%[
    AssociatedSphereKernelVerticalAdjoint₀Type s g → Prop] :=
  sphereContext%[fun verticalAdjointRealization₀ ↦
      ∀ a : (A₀₁).smoothSections,
      verticalAdjointRealization₀ ((Li₁).smoothToSobolev 1 a) = (Li).smoothToSobolev 0 (V₀a a)]

/-- Agreement of the vertical adjoint realization in row ₁ with the original smooth operator. -/
def associatedSphereKernelVerticalAdjointSmooth₁ : sphereContext%[
    AssociatedSphereKernelVerticalAdjoint₁Type s g → Prop] :=
  sphereContext%[fun verticalAdjointRealization₁ ↦
      ∀ a : (A₁₁).smoothSections,
      verticalAdjointRealization₁ ((Lo₁).smoothToSobolev 1 a) = (Lo).smoothToSobolev 0 (V₁a a)]

/-- The first-order reverse graph norm bound for corner ₀₀. -/
def associatedSphereKernelReverseEstimate₀₀ : sphereContext%[
    ℝ → Prop] :=
  sphereContext%[fun reverseBound₀₀ ↦
      ∀ a : (A₀₀).smoothSections,
      ‖(Li).smoothToSobolev 1 a‖ ≤
        reverseBound₀₀ * (‖i₀₀ a‖ + ‖i₁₀ (H₀ a)‖ + ‖i₀₁ (V₀ a)‖)]

/-- The first-order reverse graph norm bound for corner ₁₀. -/
def associatedSphereKernelReverseEstimate₁₀ : sphereContext%[
    ℝ → Prop] :=
  sphereContext%[fun reverseBound₁₀ ↦
      ∀ a : (A₁₀).smoothSections,
      ‖(Lo).smoothToSobolev 1 a‖ ≤
        reverseBound₁₀ * (‖i₁₀ a‖ + ‖i₀₀ (H₀a a)‖ + ‖i₁₁ (V₁ a)‖)]

/-- The first-order reverse graph norm bound for corner ₀₁. -/
def associatedSphereKernelReverseEstimate₀₁ : sphereContext%[
    ℝ → Prop] :=
  sphereContext%[fun reverseBound₀₁ ↦
      ∀ a : (A₀₁).smoothSections,
      ‖(Li₁).smoothToSobolev 1 a‖ ≤
        reverseBound₀₁ * (‖i₀₁ a‖ + ‖i₁₁ (H₁ a)‖ + ‖i₀₀ (V₀a a)‖)]

/-- The first-order reverse graph norm bound for corner ₁₁. -/
def associatedSphereKernelReverseEstimate₁₁ : sphereContext%[
    ℝ → Prop] :=
  sphereContext%[fun reverseBound₁₁ ↦
      ∀ a : (A₁₁).smoothSections,
      ‖(Lo₁).smoothToSobolev 1 a‖ ≤
        reverseBound₁₁ * (‖i₁₁ a‖ + ‖i₀₁ (H₁a a)‖ + ‖i₁₀ (V₁a a)‖)]

end KernelWitnessTypes

end AtiyahSinger
