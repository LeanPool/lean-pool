/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterHorizontalNativeLimit

/-!
# First horizontal paired limit

Transport the convergent horizontal native row to the prescribed index comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Lean Meta Elab Tactic

section CornerLimitMaps

variable {C C' D D' S S' X X' : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup C'] [Module ℂ C']
    [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup D'] [NormedSpace ℂ D']
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
    {j : C →ₗ[ℂ] D} {j' : C' →ₗ[ℂ] D'} {s : C ≃ₗ[ℂ] S} {s' : C' ≃ₗ[ℂ] S'}
    {out : S →ₗ[ℂ] X} {out' : S' →ₗ[ℂ] X'}
    {q : ℕ → S →ₗ[ℂ] S'} {q' : ℕ → S' →ₗ[ℂ] S} {W : X →L[ℂ] X'}
    {J : D →L[ℂ] X} {J' : D' →L[ℂ] X'} {B : D →L[ℂ] X'} {B' : D' →L[ℂ] X}

/-- Equal composed inclusions and realizations specify the same native corner limit. -/
theorem nativeCornerLimit_eq_of_maps
    {otherJ : D →L[ℂ] X} {otherJ' : D' →L[ℂ] X'}
    {otherB : D →L[ℂ] X'} {otherB' : D' →L[ℂ] X}
    (hJ : J = otherJ) (hJ' : J' = otherJ') (hB : B = otherB) (hB' : B' = otherB') :
    HasNativeCornerLimit j j' s s' out out' q q' W J J' B B' =
      HasNativeCornerLimit j j' s s' out out' q q' W otherJ otherJ' otherB otherB' := by
  rw [hJ, hJ', hB, hB']

end CornerLimitMaps

/-- Extract the four composed maps from a native corner limit or its first premise. -/
local elab "nativeCornerLimitMaps%[" term:term "]" : term => do
  let proof ← Lean.Elab.Term.elabTerm term none
  let prop ← Lean.Meta.inferType proof
  let type ← match ← Lean.Meta.whnfUntil prop `AtiyahSinger.HasNativeCornerLimit with
    | some type => pure type
    | none => do
      let binder ← Lean.Meta.whnf prop
      unless binder.isForall do throwError "expected a native corner limit premise"
      let some type ← Lean.Meta.whnfUntil binder.bindingDomain! `AtiyahSinger.HasNativeCornerLimit
        | throwError "expected a native corner limit"
      pure type
  let args := type.getAppArgs
  unless args.size == 39 do throwError "unexpected native corner limit arity"
  let pair ← Lean.Meta.mkAppM ``Prod.mk #[args[37]!, args[38]!]
  let tail ← Lean.Meta.mkAppM ``Prod.mk #[args[36]!, pair]
  Lean.Meta.mkAppM ``Prod.mk #[args[35]!, tail]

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


variable (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

local notation "hLimitH₀Data" => kernel.horizontal₀_paired_limit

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

/-- The paired limit required by the prescribed horizontal realization in the first row. -/
def associatedSphereKernelParameterHorizontalLimit₀Expected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterResidualRows s g sums coordinates kernel)

/-- The actual composed maps of the paired native horizontal limit. -/
def associatedSphereKernelParameterHorizontalLimit₀ActualMapsType :=
  type_of% (nativeCornerLimitMaps%[(associatedSphereKernelParameterHorizontalLimit₀Native s g
      kernel.sobolevZero₀₀ kernel.sobolevZero₁₀ kernel.horizontalAdjointRealization₀
      hLimitH₀Data).down])

/-- The original composed maps in their named type. -/
def associatedSphereKernelParameterHorizontalLimit₀ActualMaps :
    associatedSphereKernelParameterHorizontalLimit₀ActualMapsType s g := by
  delta associatedSphereKernelParameterHorizontalLimit₀ActualMapsType
  exact nativeCornerLimitMaps%[(associatedSphereKernelParameterHorizontalLimit₀Native s g
      kernel.sobolevZero₀₀ kernel.sobolevZero₁₀ kernel.horizontalAdjointRealization₀
      hLimitH₀Data).down]

/-- The composed maps required by the horizontal limit premise. -/
def associatedSphereKernelParameterHorizontalLimit₀ExpectedMapsType :=
  type_of% (nativeCornerLimitMaps%[(associatedSphereKernelParameterResidualRows
    s g sums coordinates kernel).down])

/-- The original composed maps in their named type. -/
def associatedSphereKernelParameterHorizontalLimit₀ExpectedMaps :
    associatedSphereKernelParameterHorizontalLimit₀ExpectedMapsType s g := by
  delta associatedSphereKernelParameterHorizontalLimit₀ExpectedMapsType
  exact nativeCornerLimitMaps%[(associatedSphereKernelParameterResidualRows
    s g sums coordinates kernel).down]

/-- The source inclusion is the same map in both formulations. -/
def associatedSphereKernelParameterHorizontalLimit₀SourceInclusionEqProp : Prop :=
    (associatedSphereKernelParameterHorizontalLimit₀ActualMaps s g sums kernel).1 =
      (associatedSphereKernelParameterHorizontalLimit₀ExpectedMaps
        s g sums kernel).1

/-- The corresponding composed maps are equal. -/
theorem associatedSphereKernelParameterHorizontalLimit₀SourceInclusionEq :
    associatedSphereKernelParameterHorizontalLimit₀SourceInclusionEqProp s g sums kernel := by
  delta associatedSphereKernelParameterHorizontalLimit₀SourceInclusionEqProp
  rfl

/-- The target inclusion is the same map in both formulations. -/
def associatedSphereKernelParameterHorizontalLimit₀TargetInclusionEqProp : Prop :=
    (associatedSphereKernelParameterHorizontalLimit₀ActualMaps s g sums kernel).2.1 =
      (associatedSphereKernelParameterHorizontalLimit₀ExpectedMaps
        s g sums kernel).2.1

/-- The corresponding composed maps are equal. -/
theorem associatedSphereKernelParameterHorizontalLimit₀TargetInclusionEq :
    associatedSphereKernelParameterHorizontalLimit₀TargetInclusionEqProp s g sums kernel := by
  delta associatedSphereKernelParameterHorizontalLimit₀TargetInclusionEqProp
  rfl

/-- The forward operator is the same map in both formulations. -/
def associatedSphereKernelParameterHorizontalLimit₀ForwardMapEqProp : Prop :=
    (associatedSphereKernelParameterHorizontalLimit₀ActualMaps s g sums kernel).2.2.1 =
      (associatedSphereKernelParameterHorizontalLimit₀ExpectedMaps
        s g sums kernel).2.2.1

/-- The corresponding composed maps are equal. -/
theorem associatedSphereKernelParameterHorizontalLimit₀ForwardMapEq :
    associatedSphereKernelParameterHorizontalLimit₀ForwardMapEqProp s g sums kernel := by
  delta associatedSphereKernelParameterHorizontalLimit₀ForwardMapEqProp
  rfl

/-- The adjoint operator is the same map in both formulations. -/
def associatedSphereKernelParameterHorizontalLimit₀AdjointMapEqProp : Prop :=
    (associatedSphereKernelParameterHorizontalLimit₀ActualMaps s g sums kernel).2.2.2 =
      (associatedSphereKernelParameterHorizontalLimit₀ExpectedMaps
        s g sums kernel).2.2.2

/-- The corresponding composed maps are equal. -/
theorem associatedSphereKernelParameterHorizontalLimit₀AdjointMapEq :
    associatedSphereKernelParameterHorizontalLimit₀AdjointMapEqProp s g sums kernel := by
  delta associatedSphereKernelParameterHorizontalLimit₀AdjointMapEqProp
  rfl

/-- The required premise is the paired Hilbert-space limit on the selected corner. -/
theorem associatedSphereKernelParameterHorizontalLimit₀PremiseEq :
    (associatedSphereKernelParameterHorizontalLimit₀Native s g
      kernel.sobolevZero₀₀ kernel.sobolevZero₁₀ kernel.horizontalAdjointRealization₀
      hLimitH₀Data).statement =
      associatedSphereKernelParameterHorizontalLimit₀Expected s g sums coordinates kernel := by
  run_tac
    let target ← Lean.Elab.Tactic.getMainTarget
    let some (_, lhs, rhs) := target.eq? | throwError "expected equality"
    let some left ← Lean.Meta.whnfUntil lhs `AtiyahSinger.HasNativeCornerLimit
      | throwError "could not expose the native proof predicate"
    let some right ← Lean.Meta.whnfUntil rhs `AtiyahSinger.HasNativeCornerLimit
      | throwError "could not expose the expected predicate"
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Elab.Tactic.replaceMainGoal [← goal.change (← Lean.Meta.mkEq left right)]
  exact nativeCornerLimit_eq_of_maps
    (associatedSphereKernelParameterHorizontalLimit₀SourceInclusionEq s g sums kernel)
    (associatedSphereKernelParameterHorizontalLimit₀TargetInclusionEq s g sums kernel)
    (associatedSphereKernelParameterHorizontalLimit₀ForwardMapEq s g sums kernel)
    (associatedSphereKernelParameterHorizontalLimit₀AdjointMapEq s g sums kernel)

/-- The proposition and proof after using the prescribed horizontal paired limit. -/
def associatedSphereKernelParameterHorizontalLimit₀Stage : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterResidualRows s g sums coordinates kernel)
    (associatedSphereKernelParameterHorizontalLimit₀Native s g
      kernel.sobolevZero₀₀ kernel.sobolevZero₁₀ kernel.horizontalAdjointRealization₀
      hLimitH₀Data).down
    (associatedSphereKernelParameterHorizontalLimit₀PremiseEq s g sums coordinates kernel))

/-- The comparison after using the prescribed horizontal paired limit. -/
def associatedSphereKernelParameterHorizontalLimit₀ :
    PLift (associatedSphereKernelParameterHorizontalLimit₀Stage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterHorizontalLimit₀Stage
    s g sums coordinates kernel).down⟩

end KernelParameter

end AtiyahSinger
