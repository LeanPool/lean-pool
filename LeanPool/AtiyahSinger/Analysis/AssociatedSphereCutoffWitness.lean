/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexAuxiliary

/-!
# Native corner families for the associated-sphere cutoff

Public module ID: M0114.

The four chosen native approximation families retain their original witnesses
and full certificates, including the shared sphere quantization residual for
both vertical rows.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section SixChoice

universe u v w u₁ v₁ w₁

variable {α : Type u} {β : Type v} {γ : Type w}
  {δ : Type u₁} {ε : Type v₁} {ζ : Type w₁}
  {p : α → β → γ → δ → ε → ζ → Prop}

/-- Package six witness types and their predicate inferred from an existence proof.
An inhabitant is any tuple satisfying that predicate. `sixChoiceData h` selects
the designated tuple from the proof, in the original witness order. -/
abbrev SixChoiceData
    (_h : ∃ (a : α) (b : β) (c : γ) (d : δ) (e : ε) (f : ζ), p a b c d e f) :
    Type (max u v w u₁ v₁ w₁) :=
  {t : α × β × γ × δ × ε × ζ //
    p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2}

/-- Package the original six choices directly, retaining their original order and predicate. -/
noncomputable def sixChoiceData
    (h : ∃ (a : α) (b : β) (c : γ) (d : δ) (e : ε) (f : ζ), p a b c d e f) :
    SixChoiceData h where
  val := (h.choose,
    h.choose_spec.choose,
    h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  property := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- Package the five original horizontal witnesses and their common certificate. -/
abbrev FiveChoiceData {predicate : α → β → γ → δ → ε → Prop}
    (_h : ∃ (a : α) (b : β) (c : γ) (d : δ) (e : ε), predicate a b c d e) :
    Type (max u v w u₁ v₁) :=
  {t : α × β × γ × δ × ε // predicate t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}

/-- Retain the prescribed five choices in their original witness order. -/
noncomputable def fiveChoiceData {predicate : α → β → γ → δ → ε → Prop}
    (h : ∃ (a : α) (b : β) (c : γ) (d : δ) (e : ε), predicate a b c d e) :
    FiveChoiceData h where
  val := (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  property := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

end SixChoice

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

local instance : IsSmoothPositiveMeasure (n := r) ν := s.fiberMeasure_smooth
local instance : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereCutoffWitnessBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereCutoffWitnessBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereCutoffWitnessSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereCutoffWitnessSphereTargetTopology :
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
local instance associatedSphereCutoffWitnessSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D
/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereCutoffWitnessTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D
/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereCutoffWitnessSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'
/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereCutoffWitnessTargetTargetCornerTopology :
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
local instance associatedSphereCutoffWitnessNativeSourceSourceTopology :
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
local instance associatedSphereCutoffWitnessNativeTargetSourceTopology :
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
local instance associatedSphereCutoffWitnessNativeSourceTargetTopology :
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
local instance associatedSphereCutoffWitnessNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

/-! The cross-stage objects are fixed once; the remaining row certificates stay local. -/

/-- The one original fiber quantization used by both vertical rows and the cutoff threshold. -/
def associatedSphereFiberQuantization : AtlasQuantizationPresentation A A' := by
  exact Classical.choice (nonempty_atlasQuantizationPresentation A A')

local notation "Rq" => associatedSphereFiberQuantization s
local notation "Lq" => fun j : Fin (AtlasQuantizationPresentation.size Rq) ↦
  AtlasQuantizationPatch.toPiece (AtlasQuantizationPresentation.patch Rq j) qa

omit [MeasurableSpace Z] [BorelSpace Z] in
omit [T2Space Z] [CompactSpace Z] [SecondCountableTopology Z] in
/-- The original quantization residual has its bounded sphere H⁰-to-H⁰ realization. -/
theorem exists_associatedSphereFiberResidualRealization :
    ∃ Rres : (L₀).toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
      (L₁).toAtlasBundlePresentation.SobolevSpace 0,
      ∀ w : (A).smoothSections,
        Rres ((L₀).toAtlasBundlePresentation.smoothToSobolev 0 w) =
          (L₁).toAtlasBundlePresentation.smoothToSobolev 0
            (((QA).toLinearMap - ∑ j, (Lq j).toLinearMap) w) := by
  classical
  -- The fixed original Rq family differs from QA by an actual order-zero PDO.
  have hQqa : (QA).principalSymbol = atlasGlobalPrincipalSymbolClass A A' 1 qa :=
    (Q).principalSymbol_toAtlasPseudodifferentialOperator
      s.fiberFullSymbol s.fiberOperator_principal
  have hresidualOrder : IsAtlasPseudodifferentialOperator A A' 0
      ((QA).toLinearMap - ((Rq).quantize qa).toLinearMap) := by
    have hpr : (QA).principalSymbol = ((Rq).quantize qa).principalSymbol :=
      hQqa.trans ((Rq).principalSymbol_quantize qa).symm
    simpa only [sub_self] using
      (AtlasPseudodifferentialOperator.principalSymbol_eq_iff A A' QA
        ((Rq).quantize qa)).mp hpr
  let Qres : AtlasPseudodifferentialOperator A A' 0 :=
    ⟨(QA).toLinearMap - ((Rq).quantize qa).toLinearMap, hresidualOrder⟩
  -- Normalize only the zero target order of this same Sobolev extension.
  have hR : ∃ Rres : (L₀).toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
      (L₁).toAtlasBundlePresentation.SobolevSpace (0 - 0),
      ∀ w : (A).smoothSections,
        Rres ((L₀).toAtlasBundlePresentation.smoothToSobolev 0 w) =
          (L₁).toAtlasBundlePresentation.smoothToSobolev (0 - 0)
            (((QA).toLinearMap - ∑ j, (Lq j).toLinearMap) w) :=
    (Qres.existsUnique_sobolevExtension (L₀).toAtlasBundlePresentation
      (L₁).toAtlasBundlePresentation 0).exists
  exact Eq.mp (congrArg (fun t : ℝ ↦
    ∃ Rres : (L₀).toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
      (L₁).toAtlasBundlePresentation.SobolevSpace t,
      ∀ w : (A).smoothSections,
        Rres ((L₀).toAtlasBundlePresentation.smoothToSobolev 0 w) =
          (L₁).toAtlasBundlePresentation.smoothToSobolev t
            (((QA).toLinearMap - ∑ j, (Lq j).toLinearMap) w)) (sub_self (0 : ℝ))) hR

/-- One sphere residual and its smooth identity, shared by both vertical provider calls. -/
def associatedSphereFiberResidualRealization :
    {Rres : (L₀).toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
      (L₁).toAtlasBundlePresentation.SobolevSpace 0 //
      ∀ w : (A).smoothSections,
        Rres ((L₀).toAtlasBundlePresentation.smoothToSobolev 0 w) =
          (L₁).toAtlasBundlePresentation.smoothToSobolev 0
            (((QA).toLinearMap - ∑ j, (Lq j).toLinearMap) w)} := by
  exact ⟨(exists_associatedSphereFiberResidualRealization s).choose,
    (exists_associatedSphereFiberResidualRealization s).choose_spec⟩

local notation "Rres" => Subtype.val (associatedSphereFiberResidualRealization s)
local notation "hRres" => Subtype.property (associatedSphereFiberResidualRealization s)

/- These are exactly the original provider applications. Consumers recover certificates
from their fixed choice paths; they never eliminate the whole existence statement again. -/
local notation "horizontalRow₀" =>
  s.localization.exists_horizontalLift_native_regularization S s.baseSource.Fiber A σ
    s.baseTarget.Fiber hA JH
    Li Lo η N₀₀ N₁₀ e₀₀ e₁₀ he₀₀ hi₀₀ he₁₀ hi₁₀
local notation "horizontalRow₁" =>
  s.localization.exists_horizontalLift_native_regularization S s.baseSource.Fiber A' σ'
    s.baseTarget.Fiber hA' JH'
    Li₁ Lo₁ η N₀₁ N₁₁ e₀₁ e₁₁ he₀₁ hi₀₁ he₁₁ hi₁₁
local notation "verticalRow₀" =>
  exists_associatedSphereTensorVertical_native_approximation
    S s.baseSource.Fiber F F' σ σ' hσ hσ' k k' ν L₀ L₁ JV b hJV
    QA hQA (AtlasQuantizationPresentation.size Rq) Lq Rres hRres
    Li Li₁ l₀₀ hl₀₀ l₀₁ hl₀₁ N₀₀ N₀₁ k₀₀ k₀₁ η
    e₀₀ he₀₀ hi₀₀ e₀₁ he₀₁ hi₀₁ hk₀₀ hk₀₁
local notation "verticalRow₁" =>
  exists_associatedSphereTensorVertical_native_approximation
    S s.baseTarget.Fiber F F' σ σ' hσ hσ' k k' ν L₀ L₁ JV' b (fun j ↦ hJV j)
    QA hQA (AtlasQuantizationPresentation.size Rq) Lq Rres hRres
    Lo Lo₁ l₁₀ hl₁₀ l₁₁ hl₁₁ N₁₀ N₁₁ k₁₀ k₁₁ η
    e₁₀ he₁₀ hi₁₀ e₁₁ he₁₁ hi₁₁ hk₁₀ hk₁₁

/-- The five original horizontal choices and their full certificate for row ₀. -/
def associatedSphereHorizontalSelection₀ : sphereContext%[FiveChoiceData horizontalRow₀] := by
  exact sphereContext%[fiveChoiceData horizontalRow₀]

/-- The five original horizontal choices and their full certificate for row ₁. -/
def associatedSphereHorizontalSelection₁ : sphereContext%[FiveChoiceData horizontalRow₁] := by
  exact sphereContext%[fiveChoiceData horizontalRow₁]

/-- The designated horizontal native family in row ₀, over the fixed Green models. -/
def associatedSphereHorizontalFamily₀ : sphereContext%[
    Eps → PseudodifferentialOperator (n := n + r)
      (r := (N₀₀).rank) (q := (N₁₀).rank) (N₀₀).Fiber (N₁₀).Fiber η 1] := by
  exact sphereContext%[(associatedSphereHorizontalSelection₀ s g).val.2.2.2.1]

/-- The full horizontal realization selected together with row ₀'s native family. -/
def associatedSphereHorizontalRealization₀ :=
  sphereContext%[(associatedSphereHorizontalSelection₀ s g).val.1]

/-- The designated horizontal native family in row ₁, over the fixed Green models. -/
def associatedSphereHorizontalFamily₁ : sphereContext%[
    Eps → PseudodifferentialOperator (n := n + r)
      (r := (N₀₁).rank) (q := (N₁₁).rank) (N₀₁).Fiber (N₁₁).Fiber η 1] := by
  exact sphereContext%[(associatedSphereHorizontalSelection₁ s g).val.2.2.2.1]

/-- The full horizontal realization selected together with row ₁'s native family. -/
def associatedSphereHorizontalRealization₁ :=
  sphereContext%[(associatedSphereHorizontalSelection₁ s g).val.1]

/-- The six original choices and their full certificate for vertical row ₀. -/
def associatedSphereVerticalSelection₀ : sphereContext%[SixChoiceData verticalRow₀] := by
  exact sphereContext%[sixChoiceData verticalRow₀]

/-- The six original choices and their full certificate for vertical row ₁. -/
def associatedSphereVerticalSelection₁ : sphereContext%[SixChoiceData verticalRow₁] := by
  exact sphereContext%[sixChoiceData verticalRow₁]

/-- The designated vertical native family in row ₀, using the common fiber residual. -/
def associatedSphereVerticalFamily₀ : sphereContext%[
    Eps → PseudodifferentialOperator (n := n + r)
      (r := (N₀₀).rank) (q := (N₀₁).rank) (N₀₀).Fiber (N₀₁).Fiber η 1] := by
  exact sphereContext%[(associatedSphereVerticalSelection₀ s g).val.2.2.1]

/-- The native L² realization selected for the same total residual in vertical row ₀. -/
def associatedSphereVerticalResidualRealization₀ : sphereContext%[
    (k₀₀).L2SectionSpace η →L[ℂ] (k₀₁).L2SectionSpace η] := by
  exact sphereContext%[(associatedSphereVerticalSelection₀ s g).val.2.2.2.2.2]

/-- The designated vertical native family in row ₁, using the common fiber residual. -/
def associatedSphereVerticalFamily₁ : sphereContext%[
    Eps → PseudodifferentialOperator (n := n + r)
      (r := (N₁₀).rank) (q := (N₁₁).rank) (N₁₀).Fiber (N₁₁).Fiber η 1] := by
  exact sphereContext%[(associatedSphereVerticalSelection₁ s g).val.2.2.1]

/-- The native L² realization selected for the same total residual in vertical row ₁. -/
def associatedSphereVerticalResidualRealization₁ : sphereContext%[
    (k₁₀).L2SectionSpace η →L[ℂ] (k₁₁).L2SectionSpace η] := by
  exact sphereContext%[(associatedSphereVerticalSelection₁ s g).val.2.2.2.2.2]


end AtiyahSinger
