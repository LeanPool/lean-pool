/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorAdjointGreenKernelRealization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGreenKernelRealization

/-!
# Two actual Green kernel comparisons for one coefficient operator

Public module ID: M0177.

The full kernel of the specified sphere metric adjoint gives one associated
coefficient PDO. Its smooth kernel and its metric-adjoint kernel identify the
two prescribed closed joint kernels in the same four upstairs native models.
The two original Green constructions are compared through their complete PDO
actions and their values on every original associated representative. No model,
metric, representation, or joint graph is reselected.

This is the pair used twice in the four-corner associated product assembly.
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

/-- The forward and reverse kernel identifications use one coefficient operator and evaluation. -/
def HasPairedGreenMetricComparison {n m : ℕ} {Base Total Evaluation : Type*}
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
        (model₀ : NativeGreenMetricModel AT l₀) (model₁ : NativeGreenMetricModel AU l₁)
        (model₂ : NativeGreenMetricModel AT' l₂) (model₃ : NativeGreenMetricModel AU' l₃),
          AT.IsSmoothHermitianMetric l₀ → AU.IsSmoothHermitianMetric l₁ →
          AT'.IsSmoothHermitianMetric l₂ → AU'.IsSmoothHermitianMetric l₃ →
          paired₀ l₀ → paired₁ l₁ → paired₂ l₂ → paired₃ l₃ → gram₀ c₀ → gram₁ c₁ →
          ∀ H₁a : AU'.smoothSections →ₗ[ℂ] AT'.smoothSections,
            (∀ u v, (∫ z, (l₃.toCore z).inner ((H u).val z) (v.val z) ∂η) =
              ∫ z, (l₂.toCore z).inner (u.val z) ((H₁a v).val z) ∂η) →
          let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC modelC₀.bundle modelC₀.comparison
          let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC' modelC₁.bundle modelC₁.comparison
          let i₀ := model₀.toL2 η
          let i₁ := model₁.toL2 η
          let i₂ := model₂.toL2 η
          let i₃ := model₃.toL2 η
          ∀ Rf : model₂.metric.L2SectionSpace η →ₗ.[ℂ]
              (model₃.metric.L2SectionSpace η × model₀.metric.L2SectionSpace η),
            Rf.graph = (i₂.prod ((i₃.comp H).prod (i₀.comp Va))).range.topologicalClosure →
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
                  ∃ (κf : Pn.toLinearMap.ker ≃ₗ[ℂ] Rf.ker)
                    (κ : (Pn.metricFormalAdjoint modelC₀.metric modelC₁.metric).toLinearMap.ker
                      ≃ₗ[ℂ] R.ker),
                    (∀ u, (κf u).val = i₂ (Φ (S₀.symm u.val)).val) ∧
                    (∀ u, (κ u).val = i₃ (Ψ (S₁.symm u.val)).val) ∧
                    ∃ cForward cReverse : ℝ, 0 ≤ cForward ∧ 0 ≤ cReverse ∧
                      (∀ u : Rf.domain, (u : model₂.metric.L2SectionSpace η) ∈ Rf.ker.orthogonal →
                        ‖(u : model₂.metric.L2SectionSpace η)‖ ≤ cForward * ‖Rf u‖) ∧
                      (∀ u : R.domain, (u : model₃.metric.L2SectionSpace η) ∈ R.ker.orthogonal →
                        ‖(u : model₃.metric.L2SectionSpace η)‖ ≤ cReverse * ‖R u‖) ∧
                      IsClosed (Rf.toFun.range : Set
                        (model₃.metric.L2SectionSpace η × model₀.metric.L2SectionSpace η)) ∧
                      IsClosed (R.toFun.range : Set
                        (model₁.metric.L2SectionSpace η × model₂.metric.L2SectionSpace η)) ∧
                      FiniteDimensional ℂ Rf.ker ∧ FiniteDimensional ℂ R.ker

private theorem HasPairedGreenMetricComparison.of_comparisons
    {n m : ℕ} {Base Total Evaluation : Type*}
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
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop)
    (evalUnique : ∀ ev ev', eval ev → eval ev' → ev = ev')
    (targetUnique : ∀ ev Ψ Ψ', eval₁ ev Ψ → eval₁ ev Ψ' → Ψ = Ψ')
    (forward : HasGreenMetricKernelComparison μ η AT' AU' AT AU AC AC' H Va Va' Pc.toLinearMap
      paired₂ paired₃ gram₀ gram₁
      (HasCoefficientKernelEvaluation (Evaluation := Evaluation)
        (Source := AtlasCoefficientKernelEquiv AC AT' AT Va)
        (Target := AtlasCoefficientKernelEquiv AC' AU' AU Va') eval eval₀ eval₁))
    (reverse : HasAdjointGreenMetricComparison μ η AT AU AT' AU' AC AC' H Va Va' Pc
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁) :
    HasPairedGreenMetricComparison μ η AT AU AT' AU' AC AC' H Va Va' Pc
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁ := by
  intro Γ₀ Γ₁ Γ₂ Γ₃ l₀ l₁ l₂ l₃ c₀ c₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
    hl₀ hl₁ hl₂ hl₃ hpure₀ hpure₁ hpure₂ hpure₃ hgram₀ hgram₁ H₁a hH₁a
    S₀ S₁ i₀ i₁ i₂ i₃ Rf hRf R hR
  obtain ⟨evf, hevf, Φf, Ψf, hΦf, hΨf, Pf, hPf, hPfEll, hfc⟩ :=
    forward Γ₂ Γ₃ Γ₀ l₂ l₃ l₀ c₀ c₁ modelC₀ modelC₁ model₂ model₃ model₀
      hl₂ hl₃ hl₀ hpure₂ hpure₃ hgram₀ hgram₁ Rf hRf
  obtain ⟨ev, hev, Φ, Ψ, hΦ, hΨ, Pr, hPr, hPrEll, hrc⟩ :=
    reverse Γ₀ Γ₁ Γ₂ Γ₃ l₀ l₁ l₂ l₃ c₀ c₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
      hl₀ hl₁ hl₂ hl₃ hpure₀ hpure₁ hpure₂ hpure₃ hgram₀ hgram₁ H₁a hH₁a R hR
  have hPDOext (P₁ P₂ : PseudodifferentialOperator
      (n := n) (r := modelC₀.bundle.rank) (q := modelC₁.bundle.rank)
      modelC₀.bundle.Fiber modelC₁.bundle.Fiber μ 1)
      (heq : P₁.toLinearMap = P₂.toLinearMap) : P₁ = P₂ := by
    cases P₁
    cases P₂
    cases heq
    rfl
  have hPrPf : Pr = Pf := hPDOext Pr Pf (hPr.trans hPf.symm)
  rw [hPrPf] at hrc
  have hevEq : ev = evf := evalUnique ev evf hev hevf
  rw [hevEq] at hΨ
  have hsections : Ψ = Ψf := targetUnique evf Ψ Ψf hΨ hΨf
  rw [hsections] at hrc
  obtain ⟨κf, hκf, cf, hcf, hfBound, hfRange, hfFinite⟩ := hfc
  obtain ⟨κ, hκ, cr, hcr, hrBound, hrRange, hrFinite⟩ := hrc
  exact ⟨evf, hevf, Φf, Ψf, hΦf, hΨf, Pf, hPf, hPfEll, κf, κ, hκf, hκ,
    cf, cr, hcf, hcr, hfBound, hrBound, hfRange, hrRange, hfFinite, hrFinite⟩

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

/-- The paired comparison using the specified original atlases and kernel coordinates. -/
def HasAssociatedKernelPairGreenRealizationInAtlas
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
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  letI : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  letI : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  letI : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  letI : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  letI : IsSmoothPositiveMeasure (n := n + r) η :=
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
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  let gram (s t : Fin ρ.dimension → ℂ) :=
    ∫ y, k'.pairing y ((e s).val.val y) ((e t).val.val y) ∂ν
  exact HasPairedGreenMetricComparison (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' H Va Va' Pc
        (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
        (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
        (IsAssociatedKernelGramPairing S E ρ h.pairing gram)
        (IsAssociatedKernelGramPairing S E' ρ h'.pairing gram)
        (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val)

/-- Both Green-kernel comparisons in the same original metric models. -/
def HasAssociatedKernelPairGreenRealization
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
      HasAssociatedKernelPairGreenRealizationInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private theorem HasAssociatedKernelPairGreenRealizationInAtlas.of_comparisons
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
 :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1) (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1) (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedGreenKernelRealizationInAtlasWithCompletion S E E' F' F σ' σ ρ
        μ ν hν C₀ h h' k' false A' A hA' hA Qa hQa e →
      HasAssociatedAdjointGreenKernelRealizationInAtlas S E E' F F' σ σ' ρ
        μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e →
      HasAssociatedKernelPairGreenRealizationInAtlas S E E' F F' σ σ' ρ
        μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hforward hreverse
  delta HasAssociatedKernelPairGreenRealizationInAtlas
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  intro AT AT' AU AU' AC AC' H Va Va' Pc gram
  refine HasPairedGreenMetricComparison.of_comparisons
    (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D') (μ := μ) (η := η)
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    AT AU AT' AU' AC AC' H Va Va' Pc
    (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
    (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
    (IsAssociatedKernelGramPairing S E ρ h.pairing gram)
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing gram)
    (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
    (fun ev Φ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
    (fun ev Ψ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val)
    ?_ ?_ ?_ ?_
  · intro ev evf hev hevf
    apply Hom.ext
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := (associatedVectorFiberMk_bijective S.toIsPrincipalBundle
        ρ.representation z.1 rfl).2 v
      exact (hev z.1 z.2 w).trans (hevf z.1 z.2 w).symm
  · intro ev Ψ Ψf hΨ hΨf
    apply LinearEquiv.ext
    intro u
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact (hΨ u z).trans (hΨf u z).symm
  · delta HasAssociatedGreenKernelRealizationInAtlasWithCompletion at hforward
    rw [ite_eq_right (by decide : ¬ (false : Bool) = true)] at hforward
    dsimp (config := { zetaDelta := true }) only at hforward ⊢
    exact hforward
  · delta HasAssociatedAdjointGreenKernelRealizationInAtlas at hreverse
    dsimp (config := { zetaDelta := true }) only at hreverse ⊢
    exact hreverse

private theorem associated_kernelPairGreenRealization_of_comparisons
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
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (hforward : HasAssociatedGreenKernelRealization S E E' F' F σ' σ hσ' hσ ρ
      μ ν hν C₀ h h' k' (Qn.metricFormalAdjoint k k')
      (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng))
    (hreverse : HasAssociatedAdjointGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng) :
    HasAssociatedKernelPairGreenRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  delta HasAssociatedKernelPairGreenRealization
  intro A A' hA hA' Q hQ Qa hQa e he
  exact HasAssociatedKernelPairGreenRealizationInAtlas.of_comparisons
    S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e
    (hforward e he) (hreverse e he)

/-- One actual coefficient PDO gives both prescribed joint-kernel comparisons and bounds. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_kernelPairGreenRealization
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
    HasAssociatedKernelPairGreenRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  classical
  -- Both constructions retain the given sphere PDO and its literal metric adjoint.
  let Qna := Qn.metricFormalAdjoint k k'
  have hQna : Qna.IsElliptic := (Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn
  have hQnag : Qna.IsEquivariant IG σ' σ hσ' hσ :=
    Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng
  have hforward := C₀.exists_associated_greenKernelRealization
    S E E' F' F σ' σ hσ' hσ ρ μ ν hν hC h h' k' k hk' hk Qna hQna hQnag
      L₁ L₀ Jbase Jbase' b b' hJbase hJbase'
  have hreverse := C₀.exists_associated_adjointGreenKernelRealization
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν hC h h' k k' hk hk' Qn hQn hQng
      L₀ L₁ Jbase Jbase' b b' hJbase hJbase'
  exact associated_kernelPairGreenRealization_of_comparisons
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ h h' k k' hk hk' Qn hQng hforward hreverse

end AtiyahSinger
