/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCutoffSums
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereSobolevZeroComparison

/-!
# The two forward coordinates for the associated-sphere index comparison

Public module ID: M0111.

This producer preserves the four fixed Green domains and the already selected native
sums. It returns the positive order-one and negative order-zero coordinates with their
smooth-core identities. Its temporary corner completions remain local. The second
index equality itself is proved in `AssociatedSphereIndexEqualities`.
-/
@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

/-- Implementation data for two specified coordinate maps and their smooth identities.
The geometric spaces and smooth maps enter only when this record is specialized. -/
structure AssociatedSphereCoordinateData
    {E₁ : Type*} {F₁ : Type*} {E₀ : Type*} {F₀ : Type*}
    [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁]
    [TopologicalSpace F₁] [AddCommMonoid F₁] [Module ℂ F₁]
    [TopologicalSpace E₀] [AddCommMonoid E₀] [Module ℂ E₀]
    [TopologicalSpace F₀] [AddCommMonoid F₀] [Module ℂ F₀]
    {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}
    (smoothPlus : α → β → E₁) (coordinatePlus : α → β → F₁)
    (smoothMinus : γ → δ → E₀) (coordinateMinus : γ → δ → F₀) where
  /-- Forward positive coordinates and their specified smooth values. -/
  positive : { Φ : E₁ ≃L[ℂ] F₁ // ∀ a w, Φ (smoothPlus a w) = coordinatePlus a w }
  /-- Forward negative coordinates and their specified smooth values. -/
  negative : { Ψ : E₀ ≃L[ℂ] F₀ // ∀ a w, Ψ (smoothMinus a w) = coordinateMinus a w }

namespace AssociatedSphereCoordinateData

variable {E₁ : Type*} {F₁ : Type*} {E₀ : Type*} {F₀ : Type*}
  [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁]
  [TopologicalSpace F₁] [AddCommMonoid F₁] [Module ℂ F₁]
  [TopologicalSpace E₀] [AddCommMonoid E₀] [Module ℂ E₀]
  [TopologicalSpace F₀] [AddCommMonoid F₀] [Module ℂ F₀]
  {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}
  {smoothPlus : α → β → E₁} {coordinatePlus : α → β → F₁}
  {smoothMinus : γ → δ → E₀} {coordinateMinus : γ → δ → F₀}
  (data : AssociatedSphereCoordinateData smoothPlus coordinatePlus smoothMinus coordinateMinus)

/-- Forward coordinates for the specified positive source. -/
def phiPlus : E₁ ≃L[ℂ] F₁ := data.positive.val

/-- Forward coordinates for the specified negative source. -/
def psiMinus : E₀ ≃L[ℂ] F₀ := data.negative.val

/-- The positive coordinate has the specified smooth value. -/
theorem phiPlus_smooth (a : α) (w : β) :
    data.phiPlus (smoothPlus a w) = coordinatePlus a w :=
  data.positive.property a w

/-- The negative coordinate has the specified smooth value. -/
theorem psiMinus_smooth (a : γ) (w : δ) :
    data.psiMinus (smoothMinus a w) = coordinateMinus a w :=
  data.negative.property a w

end AssociatedSphereCoordinateData

private def coordinateChoice {Equivalence : Type*} {property : Equivalence → Prop}
    (witness : ∃ equivalent, property equivalent) : { equivalent // property equivalent } :=
  ⟨witness.choose, witness.choose_spec⟩

private theorem exists_second_coordinate {First : Type*} {Second : Type*}
    {firstProperty : First → Prop} {secondProperty : Second → Prop}
    (coordinates : ∃ first second, firstProperty first ∧ secondProperty second) :
    ∃ second, secondProperty second := by
  obtain ⟨_, second, _, hsecond⟩ := coordinates
  exact ⟨second, hsecond⟩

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

/- The notation quotation precheck lacks handlers for projections and letI in this Lean
version. Only those notation declarations bypass it; elaboration and kernel checking remain. -/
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
local notation "S₀₀" => g.sectionEquiv₀₀

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "l₁₀" => g.atlasMetric₁₀
local notation "e₁₀" => g.nativeIso₁₀
local notation "he₁₀" => g.nativeIso₁₀_smooth
local notation "hi₁₀" => g.nativeIso₁₀_symm_smooth
local notation "hk₁₀" => g.nativeIso₁₀_isometry
local notation "hl₁₀" => g.atlasMetric₁₀_smooth
local notation "S₁₀" => g.sectionEquiv₁₀

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "l₀₁" => g.atlasMetric₀₁
local notation "e₀₁" => g.nativeIso₀₁
local notation "he₀₁" => g.nativeIso₀₁_smooth
local notation "hi₀₁" => g.nativeIso₀₁_symm_smooth
local notation "hk₀₁" => g.nativeIso₀₁_isometry
local notation "hl₀₁" => g.atlasMetric₀₁_smooth
local notation "S₀₁" => g.sectionEquiv₀₁

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "l₁₁" => g.atlasMetric₁₁
local notation "e₁₁" => g.nativeIso₁₁
local notation "he₁₁" => g.nativeIso₁₁_smooth
local notation "hi₁₁" => g.nativeIso₁₁_symm_smooth
local notation "hk₁₁" => g.nativeIso₁₁_isometry
local notation "hl₁₁" => g.atlasMetric₁₁_smooth
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "qfull" => s.fiberFullSymbol
local notation "hqfixed" => s.fiberFullSymbol_invariant
local notation "hqfull" => s.fiberFullSymbol_elliptic
local notation "hQpr" => s.fiberOperator_principal
local notation "hk" => s.fiberSourceMetric_invariant
local notation "hk'" => s.fiberTargetMetric_invariant
local notation "hνinv" => s.fiberMeasure_invariant
local notation "hCell" => s.localization_elliptic
local notation "hJA" => g.fiberAtlasAdjoint_equivariant
local notation "hJV'" => s.basePartition_subordinate
local notation "split" => EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
local notation "L" => g.graded
local notation "La" => g.gradedAdjoint
local notation "Even" => g.Even
local notation "Odd" => g.Odd
local notation "β₀" => g.baseAdjointCutoff₀
local notation "hβ₀" => g.baseAdjointCutoff₀_smooth
local notation "hsβ₀" => g.baseAdjointCutoff₀_support
local notation "hβ₀one" => g.baseAdjointCutoff₀_one
local notation "H₀'" => g.horizontalPieceAdjoint₀
local notation "hH₀formula" => g.horizontalPieceAdjoint₀_formula
local notation "H₀a" => g.horizontalAdjoint₀
local notation "hH₀sum" => g.horizontalAdjoint₀_sum
local notation "hH₀" => g.horizontal₀_adjoint
local notation "hV₀" => g.vertical₀_adjoint
local notation "V₀a" => g.verticalAdjoint₀
local notation "β₁" => g.baseAdjointCutoff₁
local notation "hβ₁" => g.baseAdjointCutoff₁_smooth
local notation "hsβ₁" => g.baseAdjointCutoff₁_support
local notation "hβ₁one" => g.baseAdjointCutoff₁_one
local notation "H₁'" => g.horizontalPieceAdjoint₁
local notation "hH₁formula" => g.horizontalPieceAdjoint₁_formula
local notation "H₁a" => g.horizontalAdjoint₁
local notation "hH₁sum" => g.horizontalAdjoint₁_sum
local notation "hH₁" => g.horizontal₁_adjoint
local notation "hV₁" => g.vertical₁_adjoint
local notation "V₁a" => g.verticalAdjoint₁
local notation "i₀₀" => g.inclusion₀₀
local notation "hkPure₀₀" => g.nativeIso₀₀_pairing_tmul
local notation "i₁₀" => g.inclusion₁₀
local notation "hkPure₁₀" => g.nativeIso₁₀_pairing_tmul
local notation "i₀₁" => g.inclusion₀₁
local notation "hkPure₀₁" => g.nativeIso₀₁_pairing_tmul
local notation "i₁₁" => g.inclusion₁₁
local notation "hkPure₁₁" => g.nativeIso₁₁_pairing_tmul
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
local notation "ePlus" => sums.sumPlus
local notation "eMinus" => sums.sumMinus
local notation "hPlus₀" => sums.plus₀_smooth
local notation "hPlus₁" => sums.plus₁_smooth
local notation "hMinus₀" => sums.minus₀_smooth
local notation "hMinus₁" => sums.minus₁_smooth
local notation "kPlus" => sums.metricPlus
local notation "kMinus" => sums.metricMinus
local notation "Dplus" => sums.presentationPlus
local notation "Dminus" => sums.presentationMinus
local notation "DD" => sums.cornerPresentationsPlus
local notation "HH" => sums.cornerPresentationsMinus
local notation "KFamily" => sums.cutoffFamily
local notation "hKmodel" => sums.cutoff_blocks
local notation "hKadjmodel" => sums.adjoint_cutoff_blocks
local notation "Φplus" => smoothSectionSumEquiv sums.sumPlus.linearEquiv hPlus₀ hPlus₁
local notation "Φminus" => smoothSectionSumEquiv sums.sumMinus.linearEquiv hMinus₀ hMinus₁

local notation "X₀₀" => g.nativeMetric₀₀.L2SectionSpace η
local notation "X₁₀" => g.nativeMetric₁₀.L2SectionSpace η
local notation "X₀₁" => g.nativeMetric₀₁.L2SectionSpace η
local notation "X₁₁" => g.nativeMetric₁₁.L2SectionSpace η
local notation "epsSeq" => associatedSphereCutoffSequence

section CoordinateWitnessTypes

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

local instance : IsSmoothPositiveMeasure (n := r) ν := s.fiberMeasure_smooth

local instance : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereCoordinateWitnessBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereCoordinateWitnessBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereCoordinateWitnessSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereCoordinateWitnessSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

local instance : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

local instance : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

local instance : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

local instance : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

local instance (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

local instance (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

local instance (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

local instance (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereCoordinateWitnessSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereCoordinateWitnessTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereCoordinateWitnessSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereCoordinateWitnessTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereCoordinateWitnessNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereCoordinateWitnessNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereCoordinateWitnessNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereCoordinateWitnessNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

local instance (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

local instance (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

local instance : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

local instance : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

local instance (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

local instance (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereCoordinateWitnessNativeEvenTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereCoordinateWitnessNativeOddTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

/-- The original smooth section of the even source in its first-order Sobolev space. -/
def associatedSphereCoordinateSmoothPlus : sphereContext%[
    (A₀₀).smoothSections → (A₁₁).smoothSections → (Dplus).SobolevSpace 1] :=
  sphereContext%[fun a w ↦ (Dplus).smoothToSobolev 1 (Φplus (S₀₀ a, S₁₁ w))]

/-- The prescribed pair of first-order Sobolev corner coordinates of an even smooth section. -/
def associatedSphereCoordinatePlus : sphereContext%[
    (A₀₀).smoothSections → (A₁₁).smoothSections →
      WithLp 2 ((Li).SobolevSpace 1 × (Lo₁).SobolevSpace 1)] :=
  sphereContext%[fun a w ↦
    WithLp.toLp 2 ((Li).smoothToSobolev 1 a, (Lo₁).smoothToSobolev 1 w)]

/-- The original smooth section of the odd target in its zero-order Sobolev space. -/
def associatedSphereCoordinateSmoothMinus : sphereContext%[
    (A₁₀).smoothSections → (A₀₁).smoothSections → (Dminus).SobolevSpace 0] :=
  sphereContext%[fun a w ↦ (Dminus).smoothToSobolev 0 (Φminus (S₁₀ a, S₀₁ w))]

/-- The two prescribed Green inclusions of an odd smooth section. -/
def associatedSphereCoordinateMinus : sphereContext%[
    (A₁₀).smoothSections → (A₀₁).smoothSections → Odd] :=
  sphereContext%[fun a w ↦ WithLp.toLp 2 (i₁₀ a, i₀₁ w)]

/-- The two forward coordinates needed for the second index equality.
The smooth identities also allow the third equality to use these exact maps. -/
abbrev AssociatedSphereCoordinateWitness : Type _ :=
  sphereContext%[AssociatedSphereCoordinateData
    (associatedSphereCoordinateSmoothPlus s g sums)
    (associatedSphereCoordinatePlus s g)
    (associatedSphereCoordinateSmoothMinus s g sums)
    (associatedSphereCoordinateMinus s g)]

private def associatedSphereCoordinatePlusData :=
  sphereContext%[coordinateChoice (exists_sobolevEquiv_of_atlas_native_sum (μ := η)
    A₀₀ Li A₁₁ Lo₁ N₀₀ N₁₁ Nplus (DD 0) (DD 1) Dplus 1
    e₀₀ he₀₀ hi₀₀ e₁₁ he₁₁ hi₁₁ (ePlus).linearEquiv hPlus₀ hPlus₁)]

private theorem associatedSphereCoordinatePlusData_smooth : sphereContext%[
    ∀ a w, (associatedSphereCoordinatePlusData s g sums).val
      (associatedSphereCoordinateSmoothPlus s g sums a w) =
        associatedSphereCoordinatePlus s g a w] :=
  sphereContext%[by
    intro a w
    let coordinate := associatedSphereCoordinatePlusData s g sums
    have exact_value := coordinate.property a w
    delta associatedSphereCoordinateSmoothPlus associatedSphereCoordinatePlus
      AssociatedSphereGreenSelection.sectionEquiv₀₀ AssociatedSphereGreenSelection.sectionEquiv₁₁
      AssociatedSphereGreenPair.sectionEquiv₀₀ AssociatedSphereGreenPair.sectionEquiv₁₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exact_value]

private theorem exists_associatedSphereCoordinateMinus : sphereContext%[
    ∃ Ψ : (Dminus).SobolevSpace 0 ≃L[ℂ] Odd,
      ∀ a w, Ψ (associatedSphereCoordinateSmoothMinus s g sums a w) =
        associatedSphereCoordinateMinus s g a w] :=
  sphereContext%[by
    have corner₁₀ := exists_associatedSphereSobolevZeroComparison₁₀ s g
    have corner₀₁ := exists_associatedSphereSobolevZeroComparison₀₁ s g
    have coordinates := exists_sobolev_and_nativeL2_coordinates_of_atlas_native_sum (μ := η)
      A₁₀ Lo A₀₁ Li₁ N₁₀ N₀₁ Nminus (HH 0) (HH 1) Dminus
      corner₁₀.choose corner₀₁.choose i₁₀ i₀₁ corner₁₀.choose_spec corner₀₁.choose_spec
      e₁₀ he₁₀ hi₁₀ e₀₁ he₀₁ hi₀₁ (eMinus).linearEquiv hMinus₀ hMinus₁
    delta associatedSphereCoordinateSmoothMinus associatedSphereCoordinateMinus
      AssociatedSphereGreenSelection.sectionEquiv₁₀ AssociatedSphereGreenSelection.sectionEquiv₀₁
      AssociatedSphereGreenPair.sectionEquiv₁₀ AssociatedSphereGreenPair.sectionEquiv₀₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exists_second_coordinate coordinates]

private def associatedSphereCoordinatePlusNamed : sphereContext%[
    { Φ : (Dplus).SobolevSpace 1 ≃L[ℂ] WithLp 2 ((Li).SobolevSpace 1 × (Lo₁).SobolevSpace 1) //
      ∀ a w, Φ (associatedSphereCoordinateSmoothPlus s g sums a w) =
        associatedSphereCoordinatePlus s g a w }] :=
  sphereContext%[⟨(associatedSphereCoordinatePlusData s g sums).val,
    associatedSphereCoordinatePlusData_smooth s g sums⟩]

private def associatedSphereCoordinateMinusData :=
  coordinateChoice (exists_associatedSphereCoordinateMinus s g sums)

private def associatedSphereCoordinateWitnessData :=
  sphereContext%[AssociatedSphereCoordinateData.mk
    (associatedSphereCoordinatePlusNamed s g sums)
    (associatedSphereCoordinateMinusData s g sums)]

/-- Construct the minimal coordinate witnesses over the fixed Green models and native sums. -/
theorem nonempty_associatedSphereCoordinateWitness :
    Nonempty (AssociatedSphereCoordinateWitness s g sums) :=
  ⟨associatedSphereCoordinateWitnessData s g sums⟩

end CoordinateWitnessTypes

/-- The selected coordinate witnesses retain the prescribed common data. -/
def associatedSphereCoordinateWitness : AssociatedSphereCoordinateWitness s g sums :=
  Classical.choice (nonempty_associatedSphereCoordinateWitness s g sums)

end AtiyahSinger
