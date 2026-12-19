/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedAdjointGreenMetricRealizations
public import LeanPool.AtiyahSinger.Analysis.AssociatedAdjointGreenOperatorIdentities
public import LeanPool.AtiyahSinger.Analysis.AssociatedAdjointGreenRealizations
public import LeanPool.AtiyahSinger.Analysis.AssociatedCoefficientEllipticity
public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelL2Embedding
public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelMetricAdjoint
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGreenKernelRealization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorNativeVerticalAdjoint
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalGreenIdentity
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalL2Realization
public import LeanPool.AtiyahSinger.Analysis.AtlasNativeEllipticConjugate
public import LeanPool.AtiyahSinger.Analysis.ClosedJointGreenBound
public import LeanPool.AtiyahSinger.Analysis.EquivariantGreenAtlasData
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasCovariantSobolev

/-!
# The original reverse horizontal joint kernel through actual Green maps

Public module ID: M0132.

Use the original native sphere metric adjoint, its actual kernel projection
and Green operator. The original reverse horizontal map is retained through
its integral adjunction and is identified on the same full-kernel evaluation
with the native coefficient metric adjoint. Actual completion embeddings and
vertical extensions then give regularity and closed range of the prescribed
reverse joint graph, in its original vertical-first output order.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

private theorem nativeConjugate_isElliptic_of_sectionMap {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := n) Source} {B : SmoothComplexBundleAtlas (n := n) Target}
    {m : ℝ} (P : AtlasPseudodifferentialOperator A B m) (hP : P.IsElliptic)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (e : SmoothAtlasNativeComparison A N₀) (f : SmoothAtlasNativeComparison B N₁)
    (Q : PseudodifferentialOperator (n := n) (r := N₀.rank) (q := N₁.rank) N₀.Fiber N₁.Fiber μ m)
    (hQ : Q.toLinearMap = (SmoothAtlasNativeComparison.sectionEquiv B N₁ f).toLinearMap.comp
      (P.toLinearMap.comp (SmoothAtlasNativeComparison.sectionEquiv A N₀ e).symm.toLinearMap)) :
    Q.IsElliptic := by
  obtain ⟨R, hR, hEll⟩ := P.exists_elliptic_native_conjugate (μ := μ) hP N₀ N₁
    e.iso f.iso e.smooth_to_native e.smooth_from_native f.smooth_to_native f.smooth_from_native
  have heq : Q.toLinearMap = R.toLinearMap := hQ.trans hR.symm
  have heq' : Q = R := by
    cases Q
    cases R
    cases heq
    rfl
  exact heq'.symm ▸ hEll

variable {n r a a' : ℕ} {P : Type u} {B : Type v}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type w) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type w') [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z
local notation "C" => fun b : B ↦ E b ⊗[ℂ] K b
local notation "C'" => fun b : B ↦ E' b ⊗[ℂ] K b

private theorem HasCoefficientMetricAdjointComparison.for_models
    {n dimension : ℕ} {Base Total : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [CompactSpace Base] [T2Space Base]
    [SecondCountableTopology Base]
    [MeasurableSpace Base] [BorelSpace Base]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) Total]
    [MeasurableSpace Total]
    (η : Measure Total)
    {T₀₀ T₁₀ T₀₁ T₁₁ : Total → Type*} {C₀ C₁ : Base → Type*}
    [∀ z, AddCommGroup (T₀₀ z)] [∀ z, Module ℂ (T₀₀ z)]
    [TopologicalSpace (TotalSpace Unit T₀₀)]
    [∀ z, AddCommGroup (T₁₀ z)] [∀ z, Module ℂ (T₁₀ z)]
    [TopologicalSpace (TotalSpace Unit T₁₀)]
    [∀ z, AddCommGroup (T₀₁ z)] [∀ z, Module ℂ (T₀₁ z)]
    [TopologicalSpace (TotalSpace Unit T₀₁)]
    [∀ z, AddCommGroup (T₁₁ z)] [∀ z, Module ℂ (T₁₁ z)]
    [TopologicalSpace (TotalSpace Unit T₁₁)]
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    {m : ℝ}
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) T₀₀)
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) T₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) T₀₁)
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) T₁₁)
    (AC₀ : SmoothComplexBundleAtlas (n := n) C₀)
    (AC₁ : SmoothComplexBundleAtlas (n := n) C₁)
    (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC₀ AC₁ m)
    (paired₀ : ContinuousHermitianMetric T₀₁ → Prop)
    (paired₁ : ContinuousHermitianMetric T₁₁ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (finish : ((AC₀.smoothSections ≃ₗ[ℂ] V₀a.ker) →
      (AC₁.smoothSections ≃ₗ[ℂ] V₁a.ker) → Prop) → Prop)
    (data : HasCoefficientMetricAdjointComparison μ η A₀₀ A₁₀ A₀₁ A₁₁ AC₀ AC₁
      H₁ V₀ V₁ V₀a V₁a Pc paired₀ paired₁ gram₀ gram₁ finish)
    (l₀₀ : ContinuousHermitianMetric T₀₀) (l₁₀ : ContinuousHermitianMetric T₁₀)
    (l₀₁ : ContinuousHermitianMetric T₀₁) (l₁₁ : ContinuousHermitianMetric T₁₁)
    (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
    (model₀₀ : NativeGreenMetricModel A₀₀ l₀₀)
    (model₀ : NativeGreenMetricModel AC₀ c₀) (model₁ : NativeGreenMetricModel AC₁ c₁)
    (hl₀₁ : A₀₁.IsSmoothHermitianMetric l₀₁) (hl₁₁ : A₁₁.IsSmoothHermitianMetric l₁₁)
    (hpure₀ : paired₀ l₀₁) (hpure₁ : paired₁ l₁₁)
    (hgram₀ : gram₀ c₀) (hgram₁ : gram₁ c₁)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (hH₁ : IsIntegralSectionAdjoint η
      (fun u v z ↦ (l₀₁.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l₁₁.toCore z).inner (u.val z) (v.val z)) H₁ H₁a)
    (hV₀ : IsIntegralSectionAdjoint η
      (fun u v z ↦ (l₀₀.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l₀₁.toCore z).inner (u.val z) (v.val z)) V₀ V₀a)
    (hV₁ : IsIntegralSectionAdjoint η
      (fun u v z ↦ (l₁₀.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l₁₁.toCore z).inner (u.val z) (v.val z)) V₁ V₁a) :
    let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC₀ model₀.bundle model₀.comparison
    let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC₁ model₁.bundle model₁.comparison
    finish (fun Φ Ψ ↦ HasNativeCoefficientJointKernel (μ := μ) model₀.bundle model₁.bundle
      model₀.metric model₁.metric S₀ S₁ (V₀a.ker.subtype.comp Φ.toLinearMap)
      (V₁a.ker.subtype.comp Ψ.toLinearMap) Pc.toLinearMap H₁a V₁a m) := by
  let := modelTopology (EuclideanSpace ℂ (Fin model₀₀.bundle.rank)) model₀₀.bundle.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin model₀.bundle.rank)) model₀.bundle.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin model₁.bundle.rank)) model₁.bundle.Fiber
  exact data l₀₀ l₁₀ l₀₁ l₁₁ c₀ c₁ model₀₀.bundle model₀.bundle model₁.bundle
    model₀₀.metric model₀.metric model₁.metric model₀₀.comparison model₀.comparison
    model₁.comparison hl₀₁ hl₁₁ model₀₀.pairing model₀.pairing model₁.pairing
    hpure₀ hpure₁ hgram₀ hgram₁ H₁a hH₁ hV₀ hV₁

/-- The native reverse joint graph uses the specified atlas and coefficient metric data. -/
def HasAdjointGreenMetricComparison {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (paired₀ : ContinuousHermitianMetric F₀ → Prop) (paired₁ : ContinuousHermitianMetric F₁ → Prop)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop) : Prop :=
      ∀ (_Γ₀ : AtlasBundlePresentation AT) (_Γ₁ : AtlasBundlePresentation AU)
        (_Γ₂ : AtlasBundlePresentation AT') (_Γ₃ : AtlasBundlePresentation AU')
        (l₀ : ContinuousHermitianMetric F₀) (l₁ : ContinuousHermitianMetric F₁)
        (l₂ : ContinuousHermitianMetric F₂) (l₃ : ContinuousHermitianMetric F₃)
        (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
        (modelC₀ : NativeGreenMetricModel AC c₀) (modelC₁ : NativeGreenMetricModel AC' c₁)
        (_model₀ : NativeGreenMetricModel AT l₀) (model₁ : NativeGreenMetricModel AU l₁)
        (model₂ : NativeGreenMetricModel AT' l₂) (model₃ : NativeGreenMetricModel AU' l₃),
        AT.IsSmoothHermitianMetric l₀ → AU.IsSmoothHermitianMetric l₁ →
        AT'.IsSmoothHermitianMetric l₂ → AU'.IsSmoothHermitianMetric l₃ →
        paired₀ l₀ → paired₁ l₁ → paired₂ l₂ → paired₃ l₃ → gram₀ c₀ → gram₁ c₁ →
        ∀ H₁a : AU'.smoothSections →ₗ[ℂ] AT'.smoothSections,
          (∀ u v, (∫ z, (l₃.toCore z).inner ((H u).val z) (v.val z) ∂η) =
            ∫ z, (l₂.toCore z).inner (u.val z) ((H₁a v).val z) ∂η) →
        let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC modelC₀.bundle modelC₀.comparison
        let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC' modelC₁.bundle modelC₁.comparison
        let i₁ := model₁.toL2 η
        let i₂ := model₂.toL2 η
        let i₃ := model₃.toL2 η
        ∀ R : model₃.metric.L2SectionSpace η →ₗ.[ℂ]
            (model₁.metric.L2SectionSpace η × model₂.metric.L2SectionSpace η),
          R.graph = (i₃.prod ((i₁.comp Va').prod (i₂.comp H₁a))).range.topologicalClosure →
          ∃ ev : Evaluation, eval ev ∧
            ∃ (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va)
              (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va'),
              eval₀ ev Φ ∧ eval₁ ev Ψ ∧
              ∃ Pn : PseudodifferentialOperator (n := n)
                  (r := modelC₀.bundle.rank) (q := modelC₁.bundle.rank)
                  modelC₀.bundle.Fiber modelC₁.bundle.Fiber μ 1,
                Pn.toLinearMap = S₁.toLinearMap.comp (Pc.toLinearMap.comp S₀.symm.toLinearMap) ∧
                Pn.IsElliptic ∧
                ∃ κ : (Pn.metricFormalAdjoint modelC₀.metric modelC₁.metric).toLinearMap.ker
                    ≃ₗ[ℂ] R.ker,
                  (∀ u, (κ u).val = i₃ (Ψ (S₁.symm u.val)).val) ∧
                  ∃ cBound : ℝ, 0 ≤ cBound ∧
                    (∀ u : R.domain, (u : model₃.metric.L2SectionSpace η) ∈ R.ker.orthogonal →
                      ‖(u : model₃.metric.L2SectionSpace η)‖ ≤ cBound * ‖R u‖) ∧
                    IsClosed (R.toFun.range : Set
                      (model₁.metric.L2SectionSpace η × model₂.metric.L2SectionSpace η)) ∧
                    FiniteDimensional ℂ R.ker

/-- Comparison in the specified atlas models of the original operator and its adjoint. -/
private def HasAssociatedGreenCoefficientData
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_Q : AtlasPseudodifferentialOperator A A' 1)
      (_hQ : _Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  exact HasAssociatedCoefficientMetricAdjoint S E E' A' σ' hA' A σ hA ρ C₀
    h h' ν hν k'.toContinuousHermitianMetric Q hQ Qa hQa e →
    HasCoefficientMetricAdjointComparison μ η AT AU AT' AU' AC AC' H V V' Va Va' Pc
      (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
      (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
      (IsAssociatedKernelGramPairing S E ρ h.pairing
        (fun s t ↦ ∫ y, k'.pairing y
          ((e s).val.val y) ((e t).val.val y) ∂ν))
      (IsAssociatedKernelGramPairing S E' ρ h'.pairing
        (fun s t ↦ ∫ y, k'.pairing y
          ((e s).val.val y) ((e t).val.val y) ∂ν))
      (HasCoefficientKernelEvaluation (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val))

private theorem prepares_associatedGreenCoefficientData
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedGreenCoefficientData S E E' F F' σ σ' ρ μ ν hν C₀ h h' k'
        A A' hA hA' Q hQ Qa hQa e := by
  intro A A' hA hA' Q hQ Qa hQa e
  unfold HasAssociatedGreenCoefficientData
  dsimp only
  intro original
  unfold HasAssociatedCoefficientMetricAdjoint HasAssociatedCoefficientMetricAdjointWithCompletion
    at original
  exact original

/-- The reverse Green comparison in the prescribed sphere atlases. -/
def HasAssociatedAdjointGreenKernelRealizationInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_Q : AtlasPseudodifferentialOperator A A' 1)
      (_hQ : _Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let _V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  exact HasAdjointGreenMetricComparison (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' H Va Va' Pc
        (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
        (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
        (IsAssociatedKernelGramPairing S E ρ h.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelGramPairing S E' ρ h'.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val)

/-- The prescribed reverse Green-kernel comparison in the original metric models. -/
def HasAssociatedAdjointGreenKernelRealization
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
        (e (ρ.representation g v)).val.val (g • y) =
          σ'.linearMap g y ((e v).val.val y)) →
      HasAssociatedAdjointGreenKernelRealizationInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private def HasPreparedAdjointGreenCoefficientComparison
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedCoefficientMetricAdjoint S E E' A' σ' hA' A σ hA ρ C₀
        h h' ν hν k'.toContinuousHermitianMetric Q hQ Qa hQa e →
      HasAssociatedAdjointGreenKernelRealizationInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private theorem swappedClosedGraph {X Y₁ Y₂ V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [AddCommGroup V] [Module ℂ V]
    (inclusion : V →ₗ[ℂ] X) (first : V →ₗ[ℂ] Y₁) (second : V →ₗ[ℂ] Y₂)
    (R : X →ₗ.[ℂ] Y₁ × Y₂)
    (hR : R.graph = (inclusion.prod (first.prod second)).range.topologicalClosure) :
    let swap := ContinuousLinearEquiv.prodComm ℂ Y₁ Y₂
    let Rs := swap.toLinearMap.compPMap R
    Rs.graph = (inclusion.prod (second.prod first)).range.topologicalClosure ∧
      Rs.ker = R.ker := by
  let swap := ContinuousLinearEquiv.prodComm ℂ Y₁ Y₂
  let Rs := swap.toLinearMap.compPMap R
  let swapGraph := (ContinuousLinearEquiv.refl ℂ X).prodCongr swap
  have hRsmap : Rs.graph = R.graph.map swapGraph.toLinearMap := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, hRu⟩ := Rs.mem_graph_iff.mp hz
      refine ⟨(u.val, R u), R.mem_graph u, ?_⟩
      exact Prod.ext hu hRu
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu, hRu⟩ := R.mem_graph_iff.mp hz
      exact Rs.mem_graph_iff.mpr ⟨u, hu, congrArg swap hRu⟩
  have hRs : Rs.graph =
      (inclusion.prod (second.prod first)).range.topologicalClosure := by
    rw [hRsmap, hR]
    have hclosure :
        ((inclusion.prod (first.prod second)).range.topologicalClosure).map
            swapGraph.toLinearMap =
          ((inclusion.prod (first.prod second)).range.map
            swapGraph.toLinearMap).topologicalClosure := by
      ext z
      change z ∈ swapGraph '' closure (↑(inclusion.prod
        (first.prod second)).range : Set _) ↔
          z ∈ closure (swapGraph '' (↑(inclusion.prod
            (first.prod second)).range : Set _))
      exact Set.ext_iff.mp (swapGraph.toHomeomorph.image_closure _) z
    rw [hclosure]
    congr 1
    rw [← LinearMap.range_comp]
    rfl
  have hRsKer : Rs.ker = R.ker := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hRu⟩ := Rs.mem_ker_iff.mp hx
      exact R.mem_ker_iff.mpr ⟨u, hu, swap.injective (hRu.trans swap.map_zero.symm)⟩
    · intro hx
      obtain ⟨u, hu, hRu⟩ := R.mem_ker_iff.mp hx
      exact Rs.mem_ker_iff.mpr ⟨u, hu, (congrArg swap hRu).trans swap.map_zero⟩
  exact ⟨hRs, hRsKer⟩

private theorem exists_nativeCoefficientGreenKernelReverse {n : ℕ} {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (NC₀ NC₁ : SmoothFiniteComplexBundle (n := n) B)
    (kC₀ : SmoothHermitianMetric (n := n) (r := NC₀.rank) NC₀.Fiber)
    (kC₁ : SmoothHermitianMetric (n := n) (r := NC₁.rank) NC₁.Fiber)
    {Coefficient₀ Coefficient₁ Section₀ Section₁ Section₂ Hilbert₀ Hilbert₁ Hilbert₂ : Type*}
    [AddCommGroup Coefficient₀] [Module ℂ Coefficient₀]
    [AddCommGroup Coefficient₁] [Module ℂ Coefficient₁]
    [AddCommGroup Section₀] [Module ℂ Section₀] [AddCommGroup Section₁] [Module ℂ Section₁]
    [AddCommGroup Section₂] [Module ℂ Section₂]
    [NormedAddCommGroup Hilbert₀] [InnerProductSpace ℂ Hilbert₀] [CompleteSpace Hilbert₀]
    [NormedAddCommGroup Hilbert₁] [NormedSpace ℂ Hilbert₁] [CompleteSpace Hilbert₁]
    [NormedAddCommGroup Hilbert₂] [NormedSpace ℂ Hilbert₂] [CompleteSpace Hilbert₂]
    (S₀ : Coefficient₀ ≃ₗ[ℂ] smoothSections (n := n) (r := NC₀.rank) NC₀.Fiber)
    (S₁ : Coefficient₁ ≃ₗ[ℂ] smoothSections (n := n) (r := NC₁.rank) NC₁.Fiber)
    (H : Section₀ →ₗ[ℂ] Section₁) (V : Section₀ →ₗ[ℂ] Section₂)
    (J₀ : Section₀ →ₗ[ℂ] Section₀) (J₁ : Section₁ →ₗ[ℂ] Section₁)
    (G₀ : Section₂ →ₗ[ℂ] Section₀)
    (Φ : Coefficient₀ ≃ₗ[ℂ] V.ker) (Ψ : Coefficient₁ →ₗ[ℂ] Section₁)
    (Pc : Coefficient₀ →ₗ[ℂ] Coefficient₁)
    (Pn : PseudodifferentialOperator (n := n) (r := NC₀.rank) (q := NC₁.rank)
      NC₀.Fiber NC₁.Fiber μ 1)
    (hPn : Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap))
    (hEll : Pn.IsElliptic)
    (hH : ∀ u, H (Φ u).val = Ψ (Pc u))
    (hJker : ∀ s, J₀ s ∈ V.ker) (hcommute : ∀ s, J₁ (H s) = H (J₀ s))
    (hgreen : ∀ s, G₀ (V s) = s - J₀ s)
    (i₀ : Section₀ →ₗ[ℂ] Hilbert₀) (i₁ : Section₁ →ₗ[ℂ] Hilbert₁)
    (i₂ : Section₂ →ₗ[ℂ] Hilbert₂) (hi₀ : Function.Injective i₀)
    (R : Hilbert₀ →ₗ.[ℂ] (Hilbert₂ × Hilbert₁))
    (hR : R.graph = (i₀.prod ((i₂.comp V).prod (i₁.comp H))).range.topologicalClosure)
    (P₀ : Hilbert₀ →L[ℂ] Hilbert₀) (P₁ : Hilbert₁ →L[ℂ] Hilbert₁) (G₁ : Hilbert₂ →L[ℂ] Hilbert₀)
    (hP₀ : ∀ s, P₀ (i₀ s) = i₀ (J₀ s)) (hP₁ : ∀ s, P₁ (i₁ s) = i₁ (J₁ s))
    (hG₁ : ∀ s, G₁ (i₂ s) = i₀ (G₀ s))
    (e₀ : kC₀.L2SectionSpace μ →ₗᵢ[ℂ] Hilbert₀) (e₁ : kC₁.L2SectionSpace μ →ₗᵢ[ℂ] Hilbert₁)
    (he₀ : ∀ u, e₀ (kC₀.smoothToL2 μ (S₀ u)) = i₀ (Φ u).val)
    (he₁ : ∀ u, e₁ (kC₁.smoothToL2 μ (S₁ u)) = i₁ (Ψ u)) :
    ∃ κ : Pn.toLinearMap.ker ≃ₗ[ℂ] R.ker,
      (∀ u, (κ u).val = i₀ (Φ (S₀.symm u.val)).val) ∧
      ∃ c : ℝ, 0 ≤ c ∧
        (∀ u : R.domain, (u : Hilbert₀) ∈ R.ker.orthogonal → ‖(u : Hilbert₀)‖ ≤ c * ‖R u‖) ∧
        IsClosed (R.toFun.range : Set (Hilbert₂ × Hilbert₁)) ∧ FiniteDimensional ℂ R.ker := by
  let swap := ContinuousLinearEquiv.prodComm ℂ Hilbert₂ Hilbert₁
  let Rs := swap.toLinearMap.compPMap R
  have swapped := swappedClosedGraph i₀ (i₂.comp V) (i₁.comp H) R hR
  have hRs := swapped.1
  have hRsKer := swapped.2
  have comparison := exists_nativeCoefficientGreenKernel μ NC₀ NC₁ kC₀ kC₁ S₀ S₁
    H V J₀ J₁ G₀ Φ Ψ Pc Pn hPn hEll hH hJker hcommute hgreen i₀ i₁ i₂ hi₀ Rs hRs
    P₀ P₁ G₁ hP₀ hP₁ hG₁ e₀ e₁ he₀ he₁
  obtain ⟨κr, hκr, cBound, hcBound, hbound, hclosed, hfinite⟩ :=
    HasNativeGreenKernelRange.for_operator μ NC₀ NC₁ S₀ S₁ Pc Rs
      (fun u ↦ i₀ (Φ u).val) Pn hPn comparison
  let κ := κr.trans (LinearEquiv.ofEq _ _ hRsKer)
  refine ⟨κ, hκr, cBound, hcBound, ?_, ?_, ?_⟩
  · intro u hu
    have hn := hbound u (hRsKer.symm ▸ hu)
    change ‖(u : Hilbert₀)‖ ≤ cBound * max ‖(R u).2‖ ‖(R u).1‖ at hn
    exact hn.trans_eq (congrArg (fun t : ℝ ↦ cBound * t)
      (max_comm ‖(R u).2‖ ‖(R u).1‖))
  · have hrange : Rs.toFun.range = R.toFun.range.map swap.toLinearMap :=
      LinearMap.range_comp _ _
    have himage := swap.symm.toHomeomorph.isClosedMap _ hclosed
    have heq : swap.symm '' (Rs.toFun.range : Set _) = R.toFun.range := by
      rw [hrange]
      ext y
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        change swap.symm (swap w) ∈ (R.toFun.range : Set _)
        exact (swap.symm_apply_apply w).symm ▸ hw
      · intro hy
        exact ⟨swap y, ⟨y, hy, rfl⟩, swap.symm_apply_apply y⟩
    exact heq ▸ himage
  · exact hRsKer ▸ hfinite

private def HasAdjointGreenOperatorIdentities {Source Target Image : Type*}
    [AddCommGroup Source] [Module ℂ Source]
    [AddCommGroup Target] [Module ℂ Target]
    [AddCommGroup Image] [Module ℂ Image]
    (horizontal : Source →ₗ[ℂ] Target) (adjoint : Target →ₗ[ℂ] Image)
    (sourceProjection : Source →ₗ[ℂ] Source) (targetProjection : Target →ₗ[ℂ] Target)
    (green : Image →ₗ[ℂ] Target) : Prop :=
  (∀ s, targetProjection (horizontal s) = horizontal (sourceProjection s)) ∧
  (∀ s, targetProjection s ∈ adjoint.ker) ∧
  (∀ s, green (adjoint s) = s - targetProjection s)

private structure AdjointGreenCoreData {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold (𝓡 m) ∞ Total] [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (paired₀ : ContinuousHermitianMetric F₀ → Prop) (paired₁ : ContinuousHermitianMetric F₁ → Prop)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop) where
  V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections
  V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections
  hPc : Pc.IsElliptic
  data : HasCoefficientMetricAdjointComparison μ η AT AU AT' AU' AC AC' H V V' Va Va' Pc
    paired₂ paired₃ gram₀ gram₁ (HasCoefficientKernelEvaluation eval eval₀ eval₁)
  hV₀ : ∀ l₀ l₂, AT.IsSmoothHermitianMetric l₀ → AT'.IsSmoothHermitianMetric l₂ →
    paired₀ l₀ → paired₂ l₂ → IsIntegralSectionAdjoint η
      (fun u v z ↦ (l₀.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l₂.toCore z).inner (u.val z) (v.val z)) V Va
  hV₁ : ∀ l₁ l₃, AU.IsSmoothHermitianMetric l₁ → AU'.IsSmoothHermitianMetric l₃ →
    paired₁ l₁ → paired₃ l₃ → IsIntegralSectionAdjoint η
      (fun u v z ↦ (l₁.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l₃.toCore z).inner (u.val z) (v.val z)) V' Va'

private def HasAdjointGreenOperatorRealizations {m : ℕ} {Total : Type*}
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    {F₁ F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (J₀ : AT'.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (J₁ : AU'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (G₀ : AU.smoothSections →ₗ[ℂ] AU'.smoothSections) : Prop :=
  (∀ (_Γ : AtlasBundlePresentation AU') l, AU'.IsSmoothHermitianMetric l →
    HasNativeAtlasL2Estimate AU' AU' l l (fun i o ↦ HasLinearMapCompletionRealization i o J₁)) ∧
  (∀ (_Γ : AtlasBundlePresentation AT') l, AT'.IsSmoothHermitianMetric l →
    HasNativeAtlasL2Estimate AT' AT' l l (fun i o ↦ HasLinearMapCompletionRealization i o J₀)) ∧
  (∀ (_Γ₁ : AtlasBundlePresentation AU) (_Γ₃ : AtlasBundlePresentation AU')
    l₁, AU.IsSmoothHermitianMetric l₁ → ∀ l₃, AU'.IsSmoothHermitianMetric l₃ →
    HasNativeAtlasL2Estimate AU AU' l₁ l₃ (fun i o ↦ HasLinearMapCompletionRealization i o G₀))

private structure AdjointGreenOperatorData {m : ℕ} {Total : Type*}
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold (𝓡 m) ∞ Total] [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {F₁ F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop)
    (paired₃ : ContinuousHermitianMetric F₃ → Prop) where
  J₀ : AT'.smoothSections →ₗ[ℂ] AT'.smoothSections
  J₁ : AU'.smoothSections →ₗ[ℂ] AU'.smoothSections
  G₀ : AU.smoothSections →ₗ[ℂ] AU'.smoothSections
  realizations : HasAdjointGreenOperatorRealizations AU AT' AU' J₀ J₁ G₀
  projectionAdjoint₀ : ∀ l, AT'.IsSmoothHermitianMetric l → paired₂ l →
    IsIntegralSectionAdjoint η (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z)) J₀ J₀
  projectionAdjoint₁ : ∀ l, AU'.IsSmoothHermitianMetric l → paired₃ l →
    IsIntegralSectionAdjoint η (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z))
      (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z)) J₁ J₁
  identities : HasAdjointGreenOperatorIdentities H Va' J₀ J₁ G₀

private structure AdjointGreenMetricData {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold (𝓡 m) ∞ Total] [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (paired₀ : ContinuousHermitianMetric F₀ → Prop) (paired₁ : ContinuousHermitianMetric F₁ → Prop)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop) extends
    AdjointGreenCoreData μ η AT AU AT' AU' AC AC' H Va Va' Pc
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁,
    AdjointGreenEvaluationData μ η AC AC' AT' AU' Va.ker Va'.ker
      paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁,
    AdjointGreenOperatorData η AU AT' AU' H Va' paired₂ paired₃ where

private theorem HasAdjointGreenMetricComparison.of_data {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold (𝓡 m) ∞ Total] [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (paired₀ : ContinuousHermitianMetric F₀ → Prop) (paired₁ : ContinuousHermitianMetric F₁ → Prop)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop)
    (greenData : AdjointGreenMetricData μ η AT AU AT' AU' AC AC' H Va Va' Pc
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁) :
    HasAdjointGreenMetricComparison μ η AT AU AT' AU' AC AC' H Va Va' Pc
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁ := by
  obtain ⟨⟨V, V', hPc, data, hV₀, hV₁⟩, ⟨evaluation₀, evaluation₁⟩,
    ⟨J₀, J₁, G₀, realizations, projectionAdjoint₀, projectionAdjoint₁, identities⟩⟩ := greenData
  obtain ⟨prepareProjection₃, prepareProjection₂, prepareGreen⟩ := realizations
  obtain ⟨hforward, hJker, hgreen⟩ := identities
  have nativeAdjoint := HasCoefficientMetricAdjointComparison.for_models μ η
    AT AU AT' AU' AC AC' H V V' Va Va' Pc paired₂ paired₃ gram₀ gram₁ _ data
  delta HasAdjointGreenMetricComparison
  classical
  intro Γ₀ Γ₁ Γ₂ Γ₃ l₀ l₁ l₂ l₃ c₀ c₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
    hl₀ hl₁ hl₂ hl₃ hpure₀ hpure₁ hpure₂ hpure₃ hgram₀ hgram₁ H₁a hH₁a
    S₀ S₁ i₁ i₂ i₃ R hR
  let NC₀ := modelC₀.bundle
  let NC₁ := modelC₁.bundle
  let N₁ := model₁.bundle
  let N₂ := model₂.bundle
  let N₃ := model₃.bundle
  let kC₀ := modelC₀.metric
  let kC₁ := modelC₁.metric
  let k₂ := model₂.metric
  let k₃ := model₃.metric
  let := modelTopology (EuclideanSpace ℂ (Fin NC₀.rank)) NC₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₁.rank)) NC₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  let coefficientSource := modelC₀.comparison
  let coefficientTarget := modelC₁.comparison
  let T₂ := SmoothAtlasNativeComparison.sectionEquiv AT' N₂ model₂.comparison
  let T₃ := SmoothAtlasNativeComparison.sectionEquiv AU' N₃ model₃.comparison
  -- Native adjunction supplies both original vertical pairing identities.
  have adjointComparison := nativeAdjoint l₀ l₁ l₂ l₃ c₀ c₁ model₀ modelC₀ modelC₁
    hl₂ hl₃ hpure₂ hpure₃ hgram₀ hgram₁ H₁a hH₁a
    (hV₀ l₀ l₂ hl₀ hl₂ hpure₀ hpure₂) (hV₁ l₁ l₃ hl₁ hl₃ hpure₁ hpure₃)
  let ev := adjointComparison.choose
  have hev := adjointComparison.choose_spec.1
  have comparison₀ := adjointComparison.choose_spec.2
  let Φ := comparison₀.choose
  have comparison₁ := comparison₀.choose_spec
  let Ψ := comparison₁.choose
  have comparison₂ := comparison₁.choose_spec
  have hΦ := comparison₂.1
  have hΨ := comparison₂.2.1
  have nativeComparison := comparison₂.2.2
  let Pn := nativeComparison.choose
  have hPn := nativeComparison.choose_spec.1
  have hreverse := nativeComparison.choose_spec.2.1
  -- The coefficient action is exactly the elliptic conjugate under these same native maps.
  have hEll := nativeConjugate_isElliptic_of_sectionMap Pc hPc NC₀ NC₁
    coefficientSource coefficientTarget Pn hPn
  let Pa := Pn.metricFormalAdjoint kC₀ kC₁
  have hPaEll : Pa.IsElliptic := (Pn.isElliptic_metricFormalAdjoint_iff kC₀ kC₁).mpr hEll
  -- Use the actual Green map of the original sphere adjoint, with its fixed presentations.
  have projection₃ := prepareProjection₃ Γ₃ l₃ hl₃
  have projection₂ := prepareProjection₂ Γ₂ l₂ hl₂
  have extensionGreen := prepareGreen Γ₁ Γ₃ l₁ hl₁ l₃ hl₃
  obtain ⟨P₀, hP₀⟩ := projection₃.specialize_operator η model₃ model₃ J₁
  obtain ⟨P₁, hP₁⟩ := projection₂.specialize_operator η model₂ model₂ J₀
  obtain ⟨G₁, hG₁⟩ := extensionGreen.specialize_operator η model₁ model₃ G₀
  -- The original evaluation and Gram pairings extend these exact Phi/Psi witnesses.
  have evaluationAt₀ := evaluation₀ ev Φ hev hΦ l₂ c₀ hl₂ hpure₂ hgram₀
  have evaluationAt₁ := evaluation₁ ev Ψ hev hΨ l₃ c₁ hl₃ hpure₃ hgram₁
  obtain ⟨e₀, he₀⟩ := HasNativeGreenEvaluation.specialize_models μ η AC AT' c₀ l₂
    (Va.ker.subtype.comp Φ.toLinearMap) modelC₀ model₂ evaluationAt₀
  obtain ⟨e₁, he₁⟩ := HasNativeGreenEvaluation.specialize_models μ η AC' AU' c₁ l₃
    (Va'.ker.subtype.comp Ψ.toLinearMap) modelC₁ model₃ evaluationAt₁
  have hJ₀adj := projectionAdjoint₀ l₂ hl₂ hpure₂
  have hJ₁adj := projectionAdjoint₁ l₃ hl₃ hpure₃
  have hsep (u v : AT'.smoothSections)
      (huv : ∀ s : AT'.smoothSections,
        (∫ z, (l₂.toCore z).inner (s.val z) (u.val z) ∂η) =
          ∫ z, (l₂.toCore z).inner (s.val z) (v.val z) ∂η) : u = v := by
    apply T₂.injective
    have heq : (show k₂.SmoothL2Section η from T₂ u) = T₂ v := by
      apply ext_inner_left ℂ
      intro w
      obtain ⟨s, rfl⟩ := T₂.surjective w
      change k₂.sectionPairing η (T₂ s) (T₂ u) = k₂.sectionPairing η (T₂ s) (T₂ v)
      calc
        _ = ∫ z, (l₂.toCore z).inner (s.val z) (u.val z) ∂η := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z ↦ model₂.pairing z (s.val z) (u.val z)
        _ = ∫ z, (l₂.toCore z).inner (s.val z) (v.val z) ∂η := huv s
        _ = _ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z ↦ (model₂.pairing z (s.val z) (v.val z)).symm
    exact heq
  -- Commute the reverse horizontal map with the fixed projection by testing against all sections.
  have hcommute (s : AU'.smoothSections) : J₀ (H₁a s) = H₁a (J₁ s) := by
    apply hsep
    intro u
    calc
      _ = ∫ z, (l₂.toCore z).inner ((J₀ u).val z) ((H₁a s).val z) ∂η :=
        (hJ₀adj u (H₁a s)).symm
      _ = ∫ z, (l₃.toCore z).inner ((H (J₀ u)).val z) (s.val z) ∂η :=
        (hH₁a (J₀ u) s).symm
      _ = ∫ z, (l₃.toCore z).inner ((J₁ (H u)).val z) (s.val z) ∂η := by
        rw [hforward]
      _ = ∫ z, (l₃.toCore z).inner ((H u).val z) ((J₁ s).val z) ∂η :=
        hJ₁adj (H u) s
      _ = _ := hH₁a u (J₁ s)
  let PcA := S₀.symm.toLinearMap.comp (Pa.toLinearMap.comp S₁.toLinearMap)
  have hPa : Pa.toLinearMap = S₀.toLinearMap.comp (PcA.comp S₁.symm.toLinearMap) := by
    ext u
    simp [PcA]
  have hH (u : AC'.smoothSections) : H₁a (Ψ u).val =
      (Φ (PcA u)).val := by
    calc
      _ = H₁a (Ψ (S₁.symm (S₁ u))).val :=
        congrArg (fun w : AC'.smoothSections ↦ H₁a (Ψ w).val) (S₁.symm_apply_apply u).symm
      _ = _ := hreverse (S₁ u)
  have hi₃ : Function.Injective i₃ := (k₃.smoothToL2_injective η).comp T₃.injective
  have comparison := exists_nativeCoefficientGreenKernelReverse μ NC₁ NC₀ kC₁ kC₀ S₁ S₀
    H₁a Va' J₁ J₀ G₀ Ψ (Va.ker.subtype.comp Φ.toLinearMap) PcA Pa hPa hPaEll
    hH hJker hcommute hgreen i₃ i₂ i₁ hi₃ R hR P₀ P₁ G₁ hP₀ hP₁ hG₁ e₁ e₀ he₁ he₀
  exact ⟨ev, hev, Φ, Ψ, hΦ, hΨ, Pn, hPn, hEll, comparison⟩


private def HasAssociatedAdjointGreenCoreDataInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_Q : AtlasPseudodifferentialOperator A A' 1)
      (_hQ : _Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let _V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  exact Nonempty (AdjointGreenCoreData (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' H Va Va' Pc
        (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
        (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
        (IsAssociatedKernelGramPairing S E ρ h.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelGramPairing S E' ρ h'.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val))

private def HasAssociatedAdjointGreenOperatorDataInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa hQa
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  exact Nonempty (AdjointGreenOperatorData η AU AT' AU' H Va'
    (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
    (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore))

private def HasAssociatedAdjointGreenDataInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_Q : AtlasPseudodifferentialOperator A A' 1)
      (_hQ : _Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let _V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  exact Nonempty (AdjointGreenMetricData (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' H Va Va' Pc
        (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
        (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
        (IsAssociatedKernelGramPairing S E ρ h.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelGramPairing S E' ρ h'.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val))

private def HasPreparedAdjointGreenData
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedCoefficientMetricAdjoint S E E' A' σ' hA' A σ hA ρ C₀
        h h' ν hν k'.toContinuousHermitianMetric Q hQ Qa hQa e →
      HasAssociatedAdjointGreenDataInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private theorem associatedAdjointGreenKernelRealizationInAtlas_of_data
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedAdjointGreenDataInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e →
      HasAssociatedAdjointGreenKernelRealizationInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e prepared
  delta HasAssociatedAdjointGreenDataInAtlas at prepared
  delta HasAssociatedAdjointGreenKernelRealizationInAtlas
  dsimp only at prepared ⊢
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  apply HasAdjointGreenMetricComparison.of_data
  exact Classical.choice prepared

private def HasAssociatedAdjointGreenCorePackets
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedCoefficientMetricAdjoint S E E' A' σ' hA' A σ hA ρ C₀
        h h' ν hν k'.toContinuousHermitianMetric Q hQ Qa hQa e →
      HasAssociatedAdjointGreenCoreDataInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private theorem prepares_associatedAdjointGreenCorePackets
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore) :
    HasAssociatedAdjointGreenCorePackets S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  delta HasAssociatedAdjointGreenCorePackets
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hAdjointData
  have preparedData := prepares_associatedGreenCoefficientData S E E' F F' σ σ' ρ
    μ ν hν C₀ h h' k' A A' hA hA' Q hQ Qa hQa e hAdjointData
  have hV₀ := hV₀Data.choose_spec.choose_spec
  have hV₁ := hV₁Data.choose_spec.choose_spec
  unfold HasAssociatedSphereTensorVerticalAdjunctionAtAtlas at hV₀ hV₁
  have hPc := C₀.coefficientOperator_isElliptic S E E' ρ hC
  delta HasAssociatedAdjointGreenCoreDataInAtlas
  intro _ _ _ _ _ _ _ _ _ _ _ _ η _ AT AT' AU AU' AC AC' H V V' Va Va' Pc
  refine ⟨{ V := V, V' := V', hPc := hPc, data := ?_, hV₀ := ?_, hV₁ := ?_ }⟩
  · with_reducible_and_instances exact preparedData
  · intro l₀ l₂ hl₀ hl₂ hpure₀ hpure₂
    exact hV₀ l₀ l₂ hl₀ hl₂ hpure₀ hpure₂
  · intro l₁ l₃ hl₁ hl₃ hpure₁ hpure₃
    exact hV₁ l₁ l₃ hl₁ hl₃ hpure₁ hpure₃


omit [MeasurableSpace Z] [BorelSpace Z] [T2Space Z] [CompactSpace Z]
  [SecondCountableTopology Z] in
private theorem prepares_associatedAdjointGreenOperatorIdentities
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1) (J : AtlasPseudodifferentialOperator A' A' 0)
      (Green : AtlasPseudodifferentialOperator A A' (-1))
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA) (hJ : J.IsEquivariant IG σ' σ' hA' hA')
      (hGreen : Green.IsEquivariant IG σ σ' hA hA'),
      Qa.toLinearMap.comp J.toLinearMap = 0 →
      Green.toLinearMap.comp Qa.toLinearMap = LinearMap.id - J.toLinearMap →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
      letI : TopologicalSpace (TotalSpace Unit T') :=
        pullbackTensorTotalTopology πS E D'
      letI : TopologicalSpace (TotalSpace Unit U) :=
        pullbackTensorTotalTopology πS E' D
      letI : TopologicalSpace (TotalSpace Unit U') :=
        pullbackTensorTotalTopology πS E' D'
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      let H := C₀.horizontalLift S E A' σ' E' hA'
      let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
      let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
      let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A' σ' hA' J hJ
      let G₀ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Green hGreen
      HasAdjointGreenOperatorIdentities H Va' J₀ J₁ G₀ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa J Green hQa hJ hGreen hQaJ hGQa
  have hforward := prepares_associatedAdjointGreenProjectionCommutes (a := a) (a' := a')
    S E E' F' σ' hσ' μ C₀ J hJ
  have hJker := prepares_associatedAdjointGreenProjectionKernel (a := a')
    S E' F F' σ σ' hσ hσ' Qa J hQa hJ hQaJ
  have hgreen := prepares_associatedAdjointGreenCompositionIdentity (a := a')
    S E' F F' σ σ' hσ hσ' Qa J Green hQa hJ hGreen hGQa
  unfold HasAssociatedAdjointGreenProjectionCommutes at hforward
  unfold HasAssociatedAdjointGreenProjectionKernel at hJker
  unfold HasAssociatedAdjointGreenCompositionIdentity at hgreen
  exact ⟨LinearMap.congr_fun hforward, hJker, LinearMap.congr_fun hgreen⟩

omit [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
private theorem prepares_associatedAdjointGreenOperatorRealizations
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (J : AtlasPseudodifferentialOperator A' A' 0)
      (Green : AtlasPseudodifferentialOperator A A' (-1))
      (hJ : J.IsEquivariant IG σ' σ' hA' hA') (hGreen : Green.IsEquivariant IG σ σ' hA hA')
      (Rzero : L₀.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L₁.toAtlasBundlePresentation.SobolevSpace 0)
      (Jzero : L₁.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L₁.toAtlasBundlePresentation.SobolevSpace 0),
      (∀ u, Rzero (L₀.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L₁.toAtlasBundlePresentation.smoothToSobolev 0 (Green.toLinearMap u)) →
      (∀ u, Jzero (L₁.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L₁.toAtlasBundlePresentation.smoothToSobolev 0 (J.toLinearMap u)) →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
      letI : TopologicalSpace (TotalSpace Unit T') :=
        pullbackTensorTotalTopology πS E D'
      letI : TopologicalSpace (TotalSpace Unit U) :=
        pullbackTensorTotalTopology πS E' D
      letI : TopologicalSpace (TotalSpace Unit U') :=
        pullbackTensorTotalTopology πS E' D'
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
      let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
      let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
      let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A' σ' hA' J hJ
      let G₀ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Green hGreen
      HasAdjointGreenOperatorRealizations AU AT' AU' J₀ J₁ G₀ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' J Green hJ hGreen Rzero Jzero hRzero hJzero
  have prepareProjection₃ := prepares_associatedAdjointGreenProjectionLift (a := a')
    S E' F' σ' hσ' ν k' L₁ Jbase' b' hJbase' J hJ Jzero hJzero
  have prepareProjection₂ := prepares_associatedAdjointGreenProjectionLift (a := a)
    S E F' σ' hσ' ν k' L₁ Jbase b hJbase J hJ Jzero hJzero
  have prepareGreen := prepares_associatedAdjointGreenOperatorLift (a := a')
    S E' F F' σ σ' hσ hσ' ν k k' L₀ L₁ Jbase' b' hJbase' Green hGreen Rzero hRzero
  unfold HasAssociatedAdjointGreenProjectionLift at prepareProjection₃ prepareProjection₂
  unfold HasAssociatedAdjointGreenOperatorLift at prepareGreen
  exact ⟨prepareProjection₃, prepareProjection₂, prepareGreen⟩

private theorem prepares_associatedAdjointGreenOperatorData
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (_ : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedAdjointGreenMetricPackets S E E' F F' σ σ' hσ hσ' ρ
        μ ν hν h h' k k' Qn hQn L₀ L₁ hGreenData →
      HasAssociatedAdjointGreenOperatorDataInAtlas S E E' F F' σ σ' μ ν hν C₀ h h' k'
        A A' hA hA' Qa hQa := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa hQa e metricPacket
  let greenData := Classical.choice hGreenData
  let Green := greenData.val.1
  let J := greenData.val.2
  let hGreen := greenData.property.1
  let hJ := greenData.property.2.1
  let hQaJ := greenData.property.2.2.2.1
  let hGQa := greenData.property.2.2.2.2.1
  let residualData := greenData.property.2.2.2.2.2
  let Rzero := residualData.choose
  let hRzero := residualData.choose_spec.1
  let Jzero := residualData.choose_spec.2.choose
  let hJzero := residualData.choose_spec.2.choose_spec
  have realizations := prepares_associatedAdjointGreenOperatorRealizations
    S E E' F F' σ σ' hσ hσ' ν k k' L₀ L₁ Jbase Jbase' b b' hJbase hJbase'
    J Green hJ hGreen Rzero Jzero hRzero hJzero
  have identities := prepares_associatedAdjointGreenOperatorIdentities
    S E E' F F' σ σ' hσ hσ' μ C₀ Qa J Green hQa hJ hGreen hQaJ hGQa
  unfold HasAssociatedAdjointGreenMetricPackets at metricPacket
  have metricLifts := metricPacket hQa e
  unfold HasAssociatedAdjointGreenKernelMetricLifts at metricLifts
  have projectionAdjoint₀ := metricLifts.1
  have projectionAdjoint₁ := metricLifts.2.1
  have coreEq : k'.toContinuousHermitianMetric.toCore = k'.toCore := rfl
  delta HasAssociatedAdjointGreenOperatorDataInAtlas
  intro _ _ _ _ _ _ _ _ _ η _ AT' AU AU' H Va'
  let sourceOperator := associatedSphereTensorVerticalOperator (a := a)
    S E A' σ' hA' A' σ' hA' J hJ
  let targetOperator := associatedSphereTensorVerticalOperator (a := a')
    S E' A' σ' hA' A' σ' hA' J hJ
  let greenOperator := associatedSphereTensorVerticalOperator (a := a')
    S E' A σ hA A' σ' hA' Green hGreen
  refine ⟨{
    J₀ := sourceOperator,
    J₁ := targetOperator,
    G₀ := greenOperator,
    realizations := ?realizations,
    projectionAdjoint₀ := ?projectionAdjoint₀,
    projectionAdjoint₁ := ?projectionAdjoint₁,
    identities := ?identities
  }⟩
  case realizations => with_reducible_and_instances exact realizations
  case projectionAdjoint₀ =>
    intro l hl hp
    rw [← coreEq] at hp
    with_reducible_and_instances exact projectionAdjoint₀ l hl hp
  case projectionAdjoint₁ =>
    intro l hl hp
    rw [← coreEq] at hp
    with_reducible_and_instances exact projectionAdjoint₁ l hl hp
  case identities => with_reducible_and_instances exact identities

private theorem prepares_associated_adjointGreenData_of_coefficientComparison
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasPreparedAdjointGreenData S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  delta HasPreparedAdjointGreenData
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hAdjointData
  have core : HasAssociatedAdjointGreenCoreDataInAtlas S E E' F F' σ σ' ρ
      μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e :=
    prepares_associatedAdjointGreenCorePackets S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ hC h h' k k' hk hk' Qn hQng hV₀Data hV₁Data e hAdjointData
  have metricPacket := prepares_associatedAdjointGreenMetricPackets S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν h h' k k' Qn hQn L₀ L₁ hGreenData
  have operatorData : HasAssociatedAdjointGreenOperatorDataInAtlas S E E' F F' σ σ'
      μ ν hν C₀ h h' k' A A' hA hA' Qa hQa :=
    prepares_associatedAdjointGreenOperatorData S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQn hQng L₀ L₁ Jbase Jbase' b b' hJbase hJbase'
      hGreenData e metricPacket
  unfold HasAssociatedAdjointGreenMetricPackets at metricPacket
  have metricLifts := metricPacket hQa e
  unfold HasAssociatedAdjointGreenKernelMetricLifts at metricLifts
  have evaluationData := metricLifts.2.2
  delta HasAssociatedAdjointGreenDataInAtlas
  intro _ _ _ _ _ _ _ _ _ _ _ _ η _ AT AT' AU AU' AC AC' H V V' Va Va' Pc
  refine ⟨{
    toAdjointGreenCoreData := ?core,
    toAdjointGreenEvaluationData := ?evaluation,
    toAdjointGreenOperatorData := ?operators
  }⟩
  case core =>
    unfold HasAssociatedAdjointGreenCoreDataInAtlas at core
    exact Classical.choice core
  case evaluation => exact Classical.choice evaluationData
  case operators =>
    unfold HasAssociatedAdjointGreenOperatorDataInAtlas at operatorData
    exact Classical.choice operatorData


private theorem exists_associated_adjointGreenKernelRealization_of_coefficientComparison
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasPreparedAdjointGreenCoefficientComparison S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  have prepared := prepares_associated_adjointGreenData_of_coefficientComparison
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ hC h h' k k' hk hk' Qn hQn hQng
    L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hV₀Data hV₁Data hGreenData
  delta HasPreparedAdjointGreenCoefficientComparison
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hAdjointData
  exact associatedAdjointGreenKernelRealizationInAtlas_of_data S E E' F F' σ σ' ρ
    μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e (prepared e hAdjointData)

private theorem exists_associated_adjointGreenKernelRealization_of_data
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasAssociatedAdjointGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  delta HasAssociatedAdjointGreenKernelRealization
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e he
  have hAdjointData := C₀.exists_associated_coefficientMetricAdjoint
    S E E' A' σ' hA' A σ hA ρ h h' ν hν
    k'.toContinuousHermitianMetric k'.isSmoothHermitianMetric_nativeAtlas Q hQ Qa hQa e he
  exact exists_associated_adjointGreenKernelRealization_of_coefficientComparison
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ hC h h' k k' hk hk' Qn hQn hQng
    L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hV₀Data hV₁Data hGreenData e hAdjointData


/-- Actual Green maps identify the original reverse joint kernel and give closed range. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_adjointGreenKernelRealization
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    HasAssociatedAdjointGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  classical
  -- Obtain vertical integral adjunction and ellipticity of the native sphere adjoint.
  have hV₀Data := associatedSphereTensorNativeVertical_integral_adjoint (a := a)
    S E F F' σ σ' hσ hσ' k k' hk hk' μ ν hν Qn hQng h.toCore
  have hV₁Data := associatedSphereTensorNativeVertical_integral_adjoint (a := a')
    S E' F F' σ σ' hσ hσ' k k' hk hk' μ ν hν Qn hQng h'.toCore
  let Qna := Qn.metricFormalAdjoint k k'
  have hQna : Qna.IsElliptic := (Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn
  have hQnag : Qna.IsEquivariant IG σ' σ hσ' hσ :=
    Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng
  have hGreenData := Qna.exists_equivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' k
    hk' hk ν hν hQnag L₁ L₀ hQna
  exact exists_associated_adjointGreenKernelRealization_of_data
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ hC h h' k k' hk hk' Qn hQn hQng
    L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hV₀Data hV₁Data hGreenData

end AtiyahSinger
