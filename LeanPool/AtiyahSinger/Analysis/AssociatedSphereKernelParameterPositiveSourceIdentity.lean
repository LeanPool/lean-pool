/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterPairedLimits

/-!
# Positive source smooth-coordinate identity

Use the prescribed first-order positive source coordinate in the index comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Lean Meta Elab Tactic

/-- Equality of smooth-coordinate identities with the same coordinate and pointwise maps. -/
theorem smoothCoordinateIdentity_eq_of_components {A B X Y : Type*}
    {coordinate otherCoordinate : X → Y} {smooth otherSmooth : A → B → X}
    {right otherRight : A → B → Y}
    (hCoordinate : HEq coordinate otherCoordinate) (hSmooth : smooth = otherSmooth)
    (hRight : right = otherRight) :
    (∀ a b, coordinate (smooth a b) = right a b) =
      (∀ a b, otherCoordinate (otherSmooth a b) = otherRight a b) := by
  rw [eq_of_heq hCoordinate, hSmooth, hRight]

/-- Extract the coordinate, smooth section and target maps of a smooth identity. -/
elab "associatedSphereSmoothCoordinateMaps%[" term:term "]" : term => do
  let prop ← Lean.Elab.Term.elabTermEnsuringType term (mkSort .zero)
  Lean.Meta.forallTelescopeReducing prop fun xs body => do
    unless xs.size == 2 do throwError "expected an identity on two smooth sections"
    let some (_, left, right) := body.eq? | throwError "expected a coordinate equality"
    let pair ← Lean.Meta.mkAppM ``Prod.mk
      #[← Lean.Meta.mkLambdaFVars xs left.appArg!, ← Lean.Meta.mkLambdaFVars xs right]
    Lean.Meta.mkAppM ``Prod.mk #[left.appFn!, pair]

/-- Coercion respects heterogeneous equality of function-like structures. -/
theorem dFunLikeCoeHEq {F F' : Sort u} {A A' : Sort v}
    {P : A → Sort w} {P' : A' → Sort w}
    {instance₁ : DFunLike F A P} {instance₂ : DFunLike F' A' P'} {f : F} {f' : F'}
    (hF : F = F') (hA : A = A') (hP : HEq P P') (hInstance : HEq instance₁ instance₂)
    (hf : HEq f f') :
    HEq (@DFunLike.coe F A P instance₁ f) (@DFunLike.coe F' A' P' instance₂ f') := by
  cases hF
  cases hA
  cases hP
  cases hInstance
  cases hf
  rfl

/-- Prove a coercion equality using the original heterogeneous equality of the equivalences. -/
elab "associatedSphereCoordinateCoeHEq " proofTerm:term : tactic => do
  let target ← Lean.Meta.whnf (← getMainTarget)
  let some (_, lhs, _, rhs) := target.heq?
    | throwError "expected heterogeneous equality"
  let some left ← Lean.Meta.whnfUntil lhs ``DFunLike.coe
    | throwError "could not expose the supplied coordinate"
  let some right ← Lean.Meta.whnfUntil rhs ``DFunLike.coe
    | throwError "could not expose the expected coordinate"
  let leftArgs := left.getAppArgs
  let rightArgs := right.getAppArgs
  let hMap ← Lean.Elab.Term.elabTerm proofTerm none
  let fLevel := (← Lean.Meta.whnf (← Lean.Meta.inferType leftArgs[0]!)).sortLevel!
  let aLevel := (← Lean.Meta.whnf (← Lean.Meta.inferType leftArgs[1]!)).sortLevel!
  let pType ← Lean.Meta.whnf (← Lean.Meta.inferType leftArgs[2]!)
  let pLevel := pType.bindingBody!.sortLevel!
  let info ← Lean.getConstInfo ``dFunLikeCoeHEq
  let levels := info.levelParams.map fun name ↦
    if name == `u then fLevel else if name == `v then aLevel else pLevel
  let proof := mkAppN (mkConst ``dFunLikeCoeHEq levels)
    #[leftArgs[0]!, rightArgs[0]!, leftArgs[1]!, rightArgs[1]!,
      leftArgs[2]!, rightArgs[2]!, leftArgs[3]!, rightArgs[3]!, leftArgs[4]!, rightArgs[4]!,
      ← Lean.Meta.mkEqRefl leftArgs[0]!, ← Lean.Meta.mkEqRefl leftArgs[1]!,
      ← Lean.Meta.mkHEqRefl leftArgs[2]!, ← Lean.Meta.mkHEqRefl leftArgs[3]!, hMap]
  let _ ← Lean.Meta.inferType proof
  (← getMainGoal).assign proof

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

/-! The local instances are the same canonical models used in the original core call. -/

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

local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
local notation "kPlus" => sums.metricPlus
local notation "kMinus" => sums.metricMinus
local notation "Dplus" => sums.presentationPlus
local notation "Dminus" => sums.presentationMinus
local notation "KFamily" => sums.cutoffFamily
local notation "hKmodel" => sums.cutoff_blocks
local notation "hKadjmodel" => sums.adjoint_cutoff_blocks

local notation "epsSeq" => associatedSphereCutoffSequence

variable (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

local notation "hPhiPlus" => coordinates.phiPlus_smooth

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
   letI : TopologicalSpace (TotalSpace Unit (Nplus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber
   letI : TopologicalSpace (TotalSpace Unit (Nminus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber
   $t)

/-- The positive smooth-coordinate identity required by the comparison. -/
def associatedSphereKernelParameterPositiveSourceIdentityExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterPairedLimits s g sums coordinates kernel)

/-- The original smooth-coordinate identity supplied by the chosen coordinates. -/
def associatedSphereKernelParameterPositiveSourceIdentityGiven :=
  type_of% (coordinates.phiPlus_smooth)

/-- The supplied pointwise coordinate identity maps. -/
def associatedSphereKernelParameterPositiveSourceIdentityGivenMaps :=
  associatedSphereSmoothCoordinateMaps%[associatedSphereKernelParameterPositiveSourceIdentityGiven
    s g sums coordinates]

/-- The pointwise maps in the required smooth-coordinate identity. -/
def associatedSphereKernelParameterPositiveSourceIdentityExpectedMaps :=
  associatedSphereSmoothCoordinateMaps%[
    associatedSphereKernelParameterPositiveSourceIdentityExpected
    s g sums coordinates kernel]

/-- The positive first-order equivalence is unchanged by the canonical type identification. -/
theorem associatedSphereKernelPositiveSourceCanonicalCastEq :
    associatedSphereKernelPositiveSourceIndexCoordinate s g sums coordinates =
      associatedSphereKernelPositiveSourceEquiv s g sums coordinates := by
  delta associatedSphereKernelPositiveSourceIndexCoordinate
  exact cast_eq _ _

/-- The prescribed coordinate is unchanged by the fixed comparison type identification. -/
theorem associatedSphereKernelPositiveSourceFixedCastHEq :
    HEq (cast (associatedSphereKernelCornerIndexPositiveSourceTypeEq s g sums kernel)
      (associatedSphereKernelPositiveSourceIndexCoordinate s g sums coordinates))
      (associatedSphereKernelPositiveSourceIndexCoordinate s g sums coordinates) :=
  cast_heq _ _

/-- Both identities use the same coordinate map. -/
theorem associatedSphereKernelParameterPositiveSourceIdentityCoordinateEq :
    HEq (associatedSphereKernelParameterPositiveSourceIdentityGivenMaps s g sums coordinates).1
      (associatedSphereKernelParameterPositiveSourceIdentityExpectedMaps
        s g sums coordinates kernel).1 := by
  associatedSphereCoordinateCoeHEq
    ((associatedSphereKernelPositiveSourceFixedCastHEq s g sums coordinates kernel).trans
      (heq_of_eq (associatedSphereKernelPositiveSourceCanonicalCastEq s g sums coordinates))).symm

/-- Both identities use the same native smooth sections. -/
theorem associatedSphereKernelParameterPositiveSourceIdentitySmoothEq :
    (associatedSphereKernelParameterPositiveSourceIdentityGivenMaps s g sums coordinates).2.1 =
      (associatedSphereKernelParameterPositiveSourceIdentityExpectedMaps
        s g sums coordinates kernel).2.1 := by
  rfl

/-- Both identities use the same target coordinates. -/
theorem associatedSphereKernelParameterPositiveSourceIdentityRightEq :
    (associatedSphereKernelParameterPositiveSourceIdentityGivenMaps s g sums coordinates).2.2 =
      (associatedSphereKernelParameterPositiveSourceIdentityExpectedMaps
        s g sums coordinates kernel).2.2 := by
  rfl

/-- The supplied smooth-coordinate identity is the prescribed one. -/
theorem associatedSphereKernelParameterPositiveSourceIdentityEq :
    associatedSphereKernelParameterPositiveSourceIdentityGiven s g sums coordinates =
      associatedSphereKernelParameterPositiveSourceIdentityExpected
        s g sums coordinates kernel := by
  exact smoothCoordinateIdentity_eq_of_components
    (associatedSphereKernelParameterPositiveSourceIdentityCoordinateEq s g sums coordinates kernel)
    (associatedSphereKernelParameterPositiveSourceIdentitySmoothEq s g sums coordinates kernel)
    (associatedSphereKernelParameterPositiveSourceIdentityRightEq s g sums coordinates kernel)

/-- The proposition and proof after using the positive source smooth-coordinate identity. -/
def associatedSphereKernelParameterPositiveSourceIdentityStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterPairedLimits s g sums coordinates kernel) hPhiPlus
      (associatedSphereKernelParameterPositiveSourceIdentityEq s g sums coordinates kernel))

/-- The comparison after using the positive source smooth-coordinate identity. -/
def associatedSphereKernelParameterPositiveSourceIdentity :
    PLift (associatedSphereKernelParameterPositiveSourceIdentityStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterPositiveSourceIdentityStage
    s g sums coordinates kernel).down⟩

end KernelParameter

end AtiyahSinger
