/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterGradedRangeKernels

/-!
# A small cutoff with the original Green kernel index

Public module ID: M0124.

Given a positive threshold below which the supplied cutoff family is elliptic,
the four corner approximations give a parameter within that threshold whose
coordinate index equals the difference of the original Green kernel dimensions.
The original native models, coordinate maps and metric-adjoint pair are retained.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Lean Meta Elab Tactic
open Filter

private def implicationConclusion {P Q : Prop} (_ : P → Q) : Prop := Q

private structure CoordinateOperatorCarrier where
  carrier : Type*
  additive : AddCommGroup carrier
  scalar : letI := additive; Module ℂ carrier
  topology : TopologicalSpace carrier

private def coordinateOperatorType (source target : CoordinateOperatorCarrier) : Type _ :=
  letI := source.additive
  letI := source.scalar
  letI := source.topology
  letI := target.additive
  letI := target.scalar
  letI := target.topology
  source.carrier →L[ℂ] target.carrier

private def coordinateOperatorFredholm (source target : CoordinateOperatorCarrier)
    (operator : coordinateOperatorType source target) : Prop :=
  letI := source.additive
  letI := source.scalar
  letI := source.topology
  letI := target.additive
  letI := target.scalar
  letI := target.topology
  operator.IsFredholm

private def coordinateOperatorIndex (source target : CoordinateOperatorCarrier)
    (operator : coordinateOperatorType source target) : ℤ :=
  letI := source.additive
  letI := source.scalar
  letI := source.topology
  letI := target.additive
  letI := target.scalar
  letI := target.topology
  operator.index

private def coordinateTopologicalCarrier (space : AssociatedSphereCoordinateCarrier) :
    CoordinateOperatorCarrier :=
  letI := space.additive
  letI := space.scalar
  ⟨space.carrier, inferInstance, inferInstance, inferInstance⟩

private def coordinateTopologicalEquivType (source target : CoordinateOperatorCarrier) : Type _ :=
  letI := source.additive
  letI := source.scalar
  letI := source.topology
  letI := target.additive
  letI := target.scalar
  letI := target.topology
  source.carrier ≃L[ℂ] target.carrier

private def coordinateConjugation
    (nativeSource nativeTarget source target : CoordinateOperatorCarrier)
    (φ : coordinateTopologicalEquivType nativeSource source)
    (ψ : coordinateTopologicalEquivType nativeTarget target)
    (operator : coordinateOperatorType nativeSource nativeTarget) :
    coordinateOperatorType source target :=
  letI := nativeSource.additive
  letI := nativeSource.scalar
  letI := nativeSource.topology
  letI := nativeTarget.additive
  letI := nativeTarget.scalar
  letI := nativeTarget.topology
  letI := source.additive
  letI := source.scalar
  letI := source.topology
  letI := target.additive
  letI := target.scalar
  letI := target.topology
  ψ.toContinuousLinearMap.comp (operator.comp φ.symm.toContinuousLinearMap)

private theorem coordinateConjugation_heq
    {nativeSource nativeTarget source source' target target' : CoordinateOperatorCarrier}
    {φ : coordinateTopologicalEquivType nativeSource source}
    {φ' : coordinateTopologicalEquivType nativeSource source'}
    {ψ : coordinateTopologicalEquivType nativeTarget target}
    {ψ' : coordinateTopologicalEquivType nativeTarget target'}
    (hSource : source = source') (hTarget : target = target')
    (hφ : HEq φ φ') (hψ : HEq ψ ψ')
    (operator : coordinateOperatorType nativeSource nativeTarget) :
    HEq (coordinateConjugation nativeSource nativeTarget source target φ ψ operator)
      (coordinateConjugation nativeSource nativeTarget source' target' φ' ψ' operator) := by
  cases hSource
  cases hTarget
  rw [eq_of_heq hφ, eq_of_heq hψ]

-- Build the conjugation proof from the exact carrier and coordinate equalities.
local elab "coordinateConjugationHEq " "[" nativeSource:term "," nativeTarget:term ","
    sourceEq:term "," targetEq:term "," sourceCoordinateEq:term "," targetCoordinateEq:term ","
    operator:term "]" : tactic => do
  let nativeSource ← Lean.Elab.Term.elabTerm nativeSource none
  let nativeTarget ← Lean.Elab.Term.elabTerm nativeTarget none
  let hSource ← Lean.Elab.Term.elabTerm sourceEq none
  let hTarget ← Lean.Elab.Term.elabTerm targetEq none
  let hφ ← Lean.Elab.Term.elabTerm sourceCoordinateEq none
  let hψ ← Lean.Elab.Term.elabTerm targetCoordinateEq none
  let operator ← Lean.Elab.Term.elabTerm operator none
  let some (_, source, source') := (← Lean.Meta.inferType hSource).eq?
    | throwError "expected equality of the source carriers"
  let some (_, target, target') := (← Lean.Meta.inferType hTarget).eq?
    | throwError "expected equality of the target carriers"
  let some (_, φ, _, φ') := (← Lean.Meta.inferType hφ).heq?
    | throwError "expected heterogeneous equality of the source coordinates"
  let some (_, ψ, _, ψ') := (← Lean.Meta.inferType hψ).heq?
    | throwError "expected heterogeneous equality of the target coordinates"
  let declaration ← Lean.getConstInfo ``coordinateConjugation_heq
  let mut binderType := declaration.type
  let mut universes : Array (Lean.Name × Lean.Level) := #[]
  for carrier in #[nativeSource, nativeTarget, source, source', target, target'] do
    let .param parameter := binderType.bindingDomain!.getAppFn.constLevels!.head!
      | throwError "expected the carrier universe parameter"
    let level := (← Lean.Meta.inferType carrier).getAppFn.constLevels!.head!
    universes := universes.push (parameter, level)
    binderType := binderType.bindingBody!
  let levels ← declaration.levelParams.mapM fun parameter => do
    let some (_, level) := universes.find? (fun p ↦ p.1 == parameter)
      | throwError "missing the universe for the carrier"
    pure level
  let proof := mkAppN (mkConst ``coordinateConjugation_heq levels)
    #[nativeSource, nativeTarget, source, source', target, target', φ, φ', ψ, ψ',
      hSource, hTarget, hφ, hψ, operator]
  (← getMainGoal).assign proof

private theorem coordinateOperatorIndex_eq_of_heq
    {X X' Y Y' : CoordinateOperatorCarrier}
    {forward : coordinateOperatorType X Y} {otherForward : coordinateOperatorType X' Y'}
    (hX : X = X') (hY : Y = Y') (hForward : HEq forward otherForward) :
    coordinateOperatorIndex X Y forward = coordinateOperatorIndex X' Y' otherForward := by
  cases hX
  cases hY
  rw [eq_of_heq hForward]

private theorem eventualFredholmPair_eq_of_maps
    {X X' Y Y' A A' B B' : CoordinateOperatorCarrier}
    {forward : ℕ → coordinateOperatorType X Y} {otherForward : ℕ → coordinateOperatorType X' Y'}
    {reverse : ℕ → coordinateOperatorType A B} {otherReverse : ℕ → coordinateOperatorType A' B'}
    (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B')
    (hForward : ∀ m, HEq (forward m) (otherForward m))
    (hReverse : ∀ m, HEq (reverse m) (otherReverse m)) :
    (∀ᶠ m in Filter.atTop, coordinateOperatorFredholm X Y (forward m) ∧
      coordinateOperatorFredholm A B (reverse m)) =
      (∀ᶠ m in Filter.atTop, coordinateOperatorFredholm X' Y' (otherForward m) ∧
        coordinateOperatorFredholm A' B' (otherReverse m)) := by
  cases hX
  cases hY
  cases hA
  cases hB
  rw [show forward = otherForward from funext fun m ↦ eq_of_heq (hForward m),
    show reverse = otherReverse from funext fun m ↦ eq_of_heq (hReverse m)]

private theorem eventualIndexPair_eq_of_maps
    {X X' Y Y' A A' B B' : CoordinateOperatorCarrier}
    {forward : ℕ → coordinateOperatorType X Y} {otherForward : ℕ → coordinateOperatorType X' Y'}
    {reverse : ℕ → coordinateOperatorType A B} {otherReverse : ℕ → coordinateOperatorType A' B'}
    (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B')
    (hForward : ∀ m, HEq (forward m) (otherForward m))
    (hReverse : ∀ m, HEq (reverse m) (otherReverse m)) :
    (∀ᶠ m in Filter.atTop, coordinateOperatorIndex X Y (forward m) +
      coordinateOperatorIndex A B (reverse m) = 0) =
      (∀ᶠ m in Filter.atTop, coordinateOperatorIndex X' Y' (otherForward m) +
        coordinateOperatorIndex A' B' (otherReverse m) = 0) := by
  cases hX
  cases hY
  cases hA
  cases hB
  rw [show forward = otherForward from funext fun m ↦ eq_of_heq (hForward m),
    show reverse = otherReverse from funext fun m ↦ eq_of_heq (hReverse m)]

-- Recover the two operator families from the original eventual Fredholm premise.
local elab "fredholmPairMaps%[" term:term "]" : term => do
  let prop ← Lean.Elab.Term.elabTermEnsuringType term (mkSort .zero)
  let some eventual ← Lean.Meta.whnfUntil prop ``Filter.Eventually
    | throwError "expected an eventual Fredholm pair"
  Lean.Meta.lambdaTelescope eventual.getAppArgs[1]! fun xs body => do
    let some pair ← Lean.Meta.whnfUntil body ``And
      | throwError "expected two Fredholm predicates"
    let some left ← Lean.Meta.whnfUntil pair.getAppArgs[0]! ``ContinuousLinearMap.IsFredholm
      | throwError "expected a forward Fredholm operator"
    let some right ← Lean.Meta.whnfUntil pair.getAppArgs[1]! ``ContinuousLinearMap.IsFredholm
      | throwError "expected an adjoint Fredholm operator"
    Lean.Meta.mkAppM ``Prod.mk #[← Lean.Meta.mkLambdaFVars xs left.appArg!,
      ← Lean.Meta.mkLambdaFVars xs right.appArg!]

-- The Fredholm predicate records the actual additive, scalar and topological structures.
local elab "fredholmPairCarriers%[" term:term "]" : term => do
  let prop ← Lean.Elab.Term.elabTermEnsuringType term (mkSort .zero)
  let some eventual ← Lean.Meta.whnfUntil prop ``Filter.Eventually
    | throwError "expected an eventual Fredholm pair"
  let body := eventual.getAppArgs[1]!.beta #[mkNatLit 0]
  let some pair ← Lean.Meta.whnfUntil body ``And
    | throwError "expected two Fredholm predicates"
  let makeCarriers (predicate : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let some fredholm ← Lean.Meta.whnfUntil predicate ``ContinuousLinearMap.IsFredholm
      | throwError "expected a Fredholm operator"
    let args := fredholm.getAppArgs
    unless args.size == 11 do throwError "unexpected Fredholm predicate arity"
    let source ← Lean.Meta.mkAppM ``CoordinateOperatorCarrier.mk
      #[args[1]!, args[4]!, args[6]!, args[8]!]
    let target ← Lean.Meta.mkAppM ``CoordinateOperatorCarrier.mk
      #[args[2]!, args[5]!, args[7]!, args[9]!]
    Lean.Meta.mkAppM ``Prod.mk #[source, target]
  Lean.Meta.mkAppM ``Prod.mk
    #[← makeCarriers pair.getAppArgs[0]!, ← makeCarriers pair.getAppArgs[1]!]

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

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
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

local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}

local notation "N₀₀" => g.native₀₀

local notation "N₁₀" => g.native₁₀

local notation "N₀₁" => g.native₀₁

local notation "N₁₁" => g.native₁₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "L" => g.graded
local notation "La" => g.gradedAdjoint
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
local notation "KFamily" => sums.cutoffFamily

local notation "epsSeq" => associatedSphereCutoffSequence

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
   letI : TopologicalSpace (TotalSpace Unit (Nplus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber
   letI : TopologicalSpace (TotalSpace Unit (Nminus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber
   $t)

/-- The difference of the original signed Green kernel dimensions. -/
def associatedSphereKernelIndexDifference : ℤ :=
  sphereContext%[(Module.finrank ℂ (L).ker : ℤ) - Module.finrank ℂ (La).ker]

/-- Existence of a cutoff below any ellipticity threshold with the prescribed kernel index. -/
def HasAssociatedSphereSmallParameterKernelIndex : Prop :=
  ∀ (δ : ℝ) (_hδ : 0 < δ)
    (_hElliptic : ∀ ε : Eps, ε.val ≤ δ → AssociatedSphereKernelCutoffEllipticAt s g sums ε),
    ∃ ε : Eps, ε.val ≤ δ ∧
      associatedSphereKernelCoordinateIndexAt s g sums coordinates ε =
        associatedSphereKernelIndexDifference s g

private def associatedSphereKernelParameterPairedEventually : Prop :=
  ∀ᶠ m in atTop, AssociatedSphereKernelPairedIndexAt s g sums coordinates kernel (epsSeq m)

private theorem associatedSphereKernelParameterPairedEventuallyProof (δ : ℝ)
    (hsmall : ∀ᶠ m in atTop, (epsSeq m).val ≤ δ)
    (hElliptic : ∀ ε : Eps, ε.val ≤ δ → AssociatedSphereKernelCutoffEllipticAt s g sums ε) :
    associatedSphereKernelParameterPairedEventually s g sums coordinates kernel := by
  delta associatedSphereKernelParameterPairedEventually
  exact hsmall.mono fun m hm ↦
    associatedSphereKernelParameterPairedIndex s g sums coordinates kernel (epsSeq m)
      (hElliptic (epsSeq m) hm)

private def associatedSphereKernelParameterFredholmGiven : Prop :=
  implicationConclusion (fun hpaired : ∀ᶠ m in atTop,
    AssociatedSphereKernelPairedIndexAt s g sums coordinates kernel (epsSeq m) ↦
      hpaired.mono fun _ hm ↦ hm.1)

private theorem associatedSphereKernelParameterFredholmProof
    (hpaired : associatedSphereKernelParameterPairedEventually s g sums coordinates kernel) :
    associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel := by
  delta associatedSphereKernelParameterFredholmGiven
    associatedSphereKernelParameterPairedEventually implicationConclusion at *
  exact hpaired.mono fun _ hm ↦ hm.1

private def associatedSphereKernelParameterFredholmExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterRangesAndKernels s g sums coordinates kernel)

private def associatedSphereKernelParameterFredholmGivenMaps :=
  fredholmPairMaps%[associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel]

private def associatedSphereKernelParameterFredholmExpectedMaps :=
  fredholmPairMaps%[associatedSphereKernelParameterFredholmExpected s g sums coordinates kernel]

private def associatedSphereKernelParameterForwardGivenCarriers :=
  (fredholmPairCarriers%[associatedSphereKernelParameterFredholmGiven
    s g sums coordinates kernel]).1

private def associatedSphereKernelParameterForwardExpectedCarriers :=
  (fredholmPairCarriers%[associatedSphereKernelParameterFredholmExpected
    s g sums coordinates kernel]).1

private theorem associatedSphereKernelParameterForwardSourceCarrierEq :
    (associatedSphereKernelParameterForwardGivenCarriers s g sums).1 =
      (associatedSphereKernelParameterForwardExpectedCarriers s g).1 := by
  delta associatedSphereKernelParameterForwardGivenCarriers
    associatedSphereKernelParameterForwardExpectedCarriers
  rfl

private theorem associatedSphereKernelParameterForwardTargetCarrierEq :
    (associatedSphereKernelParameterForwardGivenCarriers s g sums).2 =
      (associatedSphereKernelParameterForwardExpectedCarriers s g).2 := by
  delta associatedSphereKernelParameterForwardGivenCarriers
    associatedSphereKernelParameterForwardExpectedCarriers
  rfl

private theorem associatedSphereKernelParameterForwardMapEq (m : ℕ) :
    HEq ((associatedSphereKernelParameterFredholmGivenMaps s g sums coordinates kernel).1 m)
      ((associatedSphereKernelParameterFredholmExpectedMaps s g sums coordinates kernel).1 m) := by
  delta associatedSphereKernelParameterFredholmGivenMaps
    associatedSphereKernelParameterFredholmExpectedMaps
  coordinateConjugationHEq [
    coordinateTopologicalCarrier (associatedSphereKernelPositiveSourceCarrier s g sums),
    coordinateTopologicalCarrier (associatedSphereKernelNegativeTargetCarrier s g sums),
    associatedSphereKernelParameterForwardSourceCarrierEq s g sums,
    associatedSphereKernelParameterForwardTargetCarrierEq s g sums,
    ((associatedSphereKernelPositiveSourceFixedCastHEq s g sums coordinates kernel).trans
      (heq_of_eq (associatedSphereKernelPositiveSourceCanonicalCastEq s g sums coordinates))).symm,
    ((associatedSphereKernelNegativeTargetFixedCastHEq s g sums coordinates kernel).trans
      (heq_of_eq (associatedSphereKernelNegativeTargetCanonicalCastEq s g sums coordinates))).symm,
    associatedSphereKernelNativeRealizationAt s g sums (epsSeq m)]

private def associatedSphereKernelParameterReverseGivenCarriers :=
  (fredholmPairCarriers%[associatedSphereKernelParameterFredholmGiven
    s g sums coordinates kernel]).2

private def associatedSphereKernelParameterReverseExpectedCarriers :=
  (fredholmPairCarriers%[associatedSphereKernelParameterFredholmExpected
    s g sums coordinates kernel]).2

private theorem associatedSphereKernelParameterReverseSourceCarrierEq :
    (associatedSphereKernelParameterReverseGivenCarriers s g sums).1 =
      (associatedSphereKernelParameterReverseExpectedCarriers s g).1 := by
  delta associatedSphereKernelParameterReverseGivenCarriers
    associatedSphereKernelParameterReverseExpectedCarriers
  rfl

private theorem associatedSphereKernelParameterReverseTargetCarrierEq :
    (associatedSphereKernelParameterReverseGivenCarriers s g sums).2 =
      (associatedSphereKernelParameterReverseExpectedCarriers s g).2 := by
  delta associatedSphereKernelParameterReverseGivenCarriers
    associatedSphereKernelParameterReverseExpectedCarriers
  rfl

private theorem associatedSphereKernelParameterReverseMapEq (m : ℕ) :
    HEq ((associatedSphereKernelParameterFredholmGivenMaps s g sums coordinates kernel).2 m)
      ((associatedSphereKernelParameterFredholmExpectedMaps s g sums coordinates kernel).2 m) := by
  delta associatedSphereKernelParameterFredholmGivenMaps
    associatedSphereKernelParameterFredholmExpectedMaps
  coordinateConjugationHEq [
    coordinateTopologicalCarrier (associatedSphereKernelNegativeSourceCarrier s g sums),
    coordinateTopologicalCarrier (associatedSphereKernelPositiveTargetCarrier s g sums),
    associatedSphereKernelParameterReverseSourceCarrierEq s g sums,
    associatedSphereKernelParameterReverseTargetCarrierEq s g sums,
    ((associatedSphereKernelNegativeSourceFixedCastHEq s g sums coordinates kernel).trans
      (heq_of_eq (associatedSphereKernelNegativeSourceCanonicalCastEq s g sums kernel))).symm,
    ((associatedSphereKernelPositiveTargetFixedCastHEq s g sums coordinates kernel).trans
      (heq_of_eq (associatedSphereKernelPositiveTargetCanonicalCastEq s g sums kernel))).symm,
    associatedSphereKernelAdjointNativeRealizationAt s g sums (epsSeq m)]

private theorem associatedSphereKernelParameterFredholmEq :
    associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel =
      associatedSphereKernelParameterFredholmExpected s g sums coordinates kernel := by
  exact eventualFredholmPair_eq_of_maps
    (associatedSphereKernelParameterForwardSourceCarrierEq s g sums)
    (associatedSphereKernelParameterForwardTargetCarrierEq s g sums)
    (associatedSphereKernelParameterReverseSourceCarrierEq s g sums)
    (associatedSphereKernelParameterReverseTargetCarrierEq s g sums)
    (associatedSphereKernelParameterForwardMapEq s g sums coordinates kernel)
    (associatedSphereKernelParameterReverseMapEq s g sums coordinates kernel)

private def associatedSphereKernelParameterFredholmStage
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterRangesAndKernels s g sums coordinates kernel) hFredholm
    (associatedSphereKernelParameterFredholmEq s g sums coordinates kernel))

private def associatedSphereKernelParameterFredholm
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel) :
    PLift (associatedSphereKernelParameterFredholmStage s g sums coordinates kernel
      hFredholm).statement :=
  ⟨(associatedSphereKernelParameterFredholmStage s g sums coordinates kernel hFredholm).down⟩

private def associatedSphereKernelParameterIndexGiven : Prop :=
  implicationConclusion (fun hpaired : ∀ᶠ m in atTop,
    AssociatedSphereKernelPairedIndexAt s g sums coordinates kernel (epsSeq m) ↦
      hpaired.mono fun _ hm ↦ hm.2)

private theorem associatedSphereKernelParameterIndexProof
    (hpaired : associatedSphereKernelParameterPairedEventually s g sums coordinates kernel) :
    associatedSphereKernelParameterIndexGiven s g sums coordinates kernel := by
  delta associatedSphereKernelParameterIndexGiven
    associatedSphereKernelParameterPairedEventually implicationConclusion at *
  exact hpaired.mono fun _ hm ↦ hm.2

private def associatedSphereKernelParameterIndexExpected
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel) :=
  approximationComparisonPremise
    (associatedSphereKernelParameterFredholm s g sums coordinates kernel hFredholm)

private theorem associatedSphereKernelParameterIndexEq
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel) :
    associatedSphereKernelParameterIndexGiven s g sums coordinates kernel =
      associatedSphereKernelParameterIndexExpected s g sums coordinates kernel hFredholm := by
  exact eventualIndexPair_eq_of_maps
    (associatedSphereKernelParameterForwardSourceCarrierEq s g sums)
    (associatedSphereKernelParameterForwardTargetCarrierEq s g sums)
    (associatedSphereKernelParameterReverseSourceCarrierEq s g sums)
    (associatedSphereKernelParameterReverseTargetCarrierEq s g sums)
    (associatedSphereKernelParameterForwardMapEq s g sums coordinates kernel)
    (associatedSphereKernelParameterReverseMapEq s g sums coordinates kernel)

private def associatedSphereKernelParameterIndexStage
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel)
    (hIndex : associatedSphereKernelParameterIndexGiven s g sums coordinates kernel) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterFredholm s g sums coordinates kernel hFredholm) hIndex
    (associatedSphereKernelParameterIndexEq s g sums coordinates kernel hFredholm))

private def associatedSphereKernelParameterIndex
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel)
    (hIndex : associatedSphereKernelParameterIndexGiven s g sums coordinates kernel) :
    PLift (associatedSphereKernelParameterIndexStage s g sums coordinates kernel
      hFredholm hIndex).statement :=
  ⟨(associatedSphereKernelParameterIndexStage s g sums coordinates kernel hFredholm hIndex).down⟩

private def associatedSphereKernelParameterForwardGivenIndex (m : ℕ) : ℤ :=
  coordinateOperatorIndex (associatedSphereKernelParameterForwardGivenCarriers s g sums).1
    (associatedSphereKernelParameterForwardGivenCarriers s g sums).2
    ((associatedSphereKernelParameterFredholmGivenMaps s g sums coordinates kernel).1 m)

private def associatedSphereKernelParameterForwardExpectedIndex (m : ℕ) : ℤ :=
  coordinateOperatorIndex (associatedSphereKernelParameterForwardExpectedCarriers s g).1
    (associatedSphereKernelParameterForwardExpectedCarriers s g).2
    ((associatedSphereKernelParameterFredholmExpectedMaps s g sums coordinates kernel).1 m)

private theorem associatedSphereKernelParameterForwardGivenIndexEq (m : ℕ) :
    associatedSphereKernelCoordinateIndexAt s g sums coordinates (epsSeq m) =
      associatedSphereKernelParameterForwardGivenIndex s g sums coordinates kernel m := by
  rfl

private theorem associatedSphereKernelParameterForwardExpectedIndexEq (m : ℕ) :
    associatedSphereKernelParameterForwardGivenIndex s g sums coordinates kernel m =
      associatedSphereKernelParameterForwardExpectedIndex s g sums coordinates kernel m := by
  exact coordinateOperatorIndex_eq_of_heq
    (associatedSphereKernelParameterForwardSourceCarrierEq s g sums)
    (associatedSphereKernelParameterForwardTargetCarrierEq s g sums)
    (associatedSphereKernelParameterForwardMapEq s g sums coordinates kernel m)

private theorem associatedSphereKernelParameterAdmissibleOutcome (δ : ℝ)
    (hsmall : ∀ᶠ m in atTop, (epsSeq m).val ≤ δ)
    (hFredholm : associatedSphereKernelParameterFredholmGiven s g sums coordinates kernel)
    (hIndex : associatedSphereKernelParameterIndexGiven s g sums coordinates kernel) :
    ∃ m : ℕ, (epsSeq m).val ≤ δ ∧
      associatedSphereKernelParameterForwardExpectedIndex s g sums coordinates kernel m =
        associatedSphereKernelIndexDifference s g := by
  exact (associatedSphereKernelParameterIndex s g sums coordinates kernel hFredholm hIndex).down
    (fun m ↦ (epsSeq m).val ≤ δ) hsmall

include kernel in
/-- Under the supplied small-parameter ellipticity bound, choose a cutoff whose
coordinate index is the difference of the original Green kernel dimensions. -/
theorem AssociatedSphereKernelWitness.exists_small_parameter_kernel_index :
    HasAssociatedSphereSmallParameterKernelIndex s g sums coordinates := by
  intro δ hδ hElliptic
  have hepsSeq := associatedSphereCutoffSequence_tendsto
  have hsmall : ∀ᶠ m in atTop, (epsSeq m).val ≤ δ :=
    (hepsSeq.eventually (eventually_lt_nhds hδ)).mono fun _ hm ↦ hm.le
  have hpaired := associatedSphereKernelParameterPairedEventuallyProof
    s g sums coordinates kernel δ hsmall hElliptic
  have hFredholm := associatedSphereKernelParameterFredholmProof
    s g sums coordinates kernel hpaired
  have hindex := associatedSphereKernelParameterIndexProof s g sums coordinates kernel hpaired
  obtain ⟨m, hm, hKernel⟩ := associatedSphereKernelParameterAdmissibleOutcome
    s g sums coordinates kernel δ hsmall hFredholm hindex
  exact ⟨epsSeq m, hm,
    (associatedSphereKernelParameterForwardGivenIndexEq s g sums coordinates kernel m).trans
      ((associatedSphereKernelParameterForwardExpectedIndexEq
        s g sums coordinates kernel m).trans hKernel)⟩

end KernelParameter

end AtiyahSinger
