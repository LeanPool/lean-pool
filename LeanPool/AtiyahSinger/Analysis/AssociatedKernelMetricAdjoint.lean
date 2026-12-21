/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelEvaluationMetric
public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelL2Embedding
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorJointL2Realization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalVerticalCommutation
public import LeanPool.AtiyahSinger.Analysis.AtlasBundleIsoPseudodifferential
public import LeanPool.AtiyahSinger.Analysis.KernelMetricAdjoint
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasPseudodifferential
public import LeanPool.AtiyahSinger.Geometry.AssociatedProductDensity
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereTensorMetric
public import LeanPool.AtiyahSinger.Geometry.AtlasNativeMetric

/-!
# The same associated coefficient PDO and its odd metric adjoint

Public module ID: M0102.

The specified full kernel evaluation, its integral Gram metrics and the
specified native coefficient models identify the reverse horizontal action
with the metric formal adjoint of the original coefficient PDO. Native
transport keeps the actual smooth bundle isomorphisms; the whole-fiber
pairing comparison keeps the original associated product measure.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w' u' v'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule
  associatedVectorTotalTopology tensorTopology continuousSMul_orthogonalSphere
  lieGroup_orthogonalGroup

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
  {F : OrthogonalSphere r → Type u'} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
  {F' : OrthogonalSphere r → Type v'} [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℂ (F' y)] [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')
  (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
  (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
  {μ : MeasureTheory.Measure B} [IsSmoothPositiveMeasure (n := n) μ]
  [MeasureTheory.IsFiniteMeasure μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z

variable
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "C" => fun b : B ↦ E b ⊗[ℂ] K b
local notation "C'" => fun b : B ↦ E' b ⊗[ℂ] K b

private theorem conjugate_comp_with_section_equivs
    {Source SourceChart Target TargetChart NativeSource NativeTarget : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup SourceChart] [Module ℂ SourceChart]
    [AddCommGroup Target] [Module ℂ Target] [AddCommGroup TargetChart] [Module ℂ TargetChart]
    [AddCommGroup NativeSource] [Module ℂ NativeSource]
    [AddCommGroup NativeTarget] [Module ℂ NativeTarget]
    (e₀ : Source ≃ₗ[ℂ] SourceChart) (e₁ : Target ≃ₗ[ℂ] TargetChart)
    (i₀ : SourceChart ≃ₗ[ℂ] NativeSource) (i₁ : TargetChart ≃ₗ[ℂ] NativeTarget)
    (P : Source →ₗ[ℂ] Target) (U₀ : SourceChart →ₗ[ℂ] Source) (U₁ : Target →ₗ[ℂ] TargetChart)
    (h₀ : U₀ = e₀.symm.toLinearMap) (h₁ : U₁ = e₁.toLinearMap) :
    i₁.toLinearMap.comp ((U₁.comp (P.comp U₀)).comp i₀.symm.toLinearMap) =
      (e₁.trans i₁).toLinearMap.comp (P.comp (e₀.trans i₀).symm.toLinearMap) := by
  subst U₀ U₁
  rfl

private theorem conjugated_action_of_intertwiner
    {Source Target NativeSource NativeTarget HorizontalSource HorizontalTarget : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    [AddCommGroup NativeSource] [Module ℂ NativeSource]
    [AddCommGroup NativeTarget] [Module ℂ NativeTarget]
    (e₀ : Source ≃ₗ[ℂ] NativeSource) (e₁ : Target ≃ₗ[ℂ] NativeTarget)
    (Φ : Source → HorizontalSource) (Ψ : Target → HorizontalTarget)
    (H : HorizontalSource → HorizontalTarget) (Pc : Source →ₗ[ℂ] Target)
    (Pn : NativeSource →ₗ[ℂ] NativeTarget)
    (hP : ∀ u, H (Φ u) = Ψ (Pc u))
    (hPn : Pn = e₁.toLinearMap.comp (Pc.comp e₀.symm.toLinearMap)) (u : NativeSource) :
    H (Φ (e₀.symm u)) = Ψ (e₁.symm (Pn u)) := by
  rw [hP, hPn]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

private theorem eq_zero_of_transported_pairing {Source Target : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (e : Source ≃ₗ[ℂ] Target) (pairing : Source → Source → ℂ) (diagonal : Target → ℂ)
    (transport : ∀ v, diagonal (e v) = pairing v v)
    (positive : ∀ v, diagonal v = 0 ↔ v = 0) (v : Source)
    (orthogonal : ∀ u, pairing u v = 0) : v = 0 :=
  e.map_eq_zero_iff.mp ((positive (e v)).mp ((transport v).trans (orthogonal v)))

private theorem pairing_of_section_equiv {Source Target Value : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (e : Source ≃ₗ[ℂ] Target) (evaluate : Source → Value)
    (p : Value → Value → ℂ) (q : Target → Target → ℂ)
    (h : ∀ u v, p (evaluate u) (evaluate v) = q (e u) (e v)) (u v : Target) :
    p (evaluate (e.symm u)) (evaluate (e.symm v)) = q u v :=
  (h (e.symm u) (e.symm v)).trans (congrArg₂ q (e.apply_symm_apply u) (e.apply_symm_apply v))

omit [IsFiniteMeasure μ] [IsManifold (𝓡 n) ∞ B] [T2Space B] [SecondCountableTopology B]
  [CompactSpace B] [BorelSpace B] [IsSmoothPositiveMeasure (n := n) μ] in
private theorem nativeCoefficientSectionEquiv_sectionPairing
    {Source : B → Type*} [∀ b, AddCommGroup (Source b)] [∀ b, Module ℂ (Source b)]
    [TopologicalSpace (TotalSpace Unit Source)] (AC : SmoothComplexBundleAtlas (n := n) Source)
    (N : SmoothFiniteComplexBundle (n := n) B) (comparison : SmoothAtlasNativeComparison AC N)
    (l : ContinuousHermitianMetric Source)
    (k : SmoothHermitianMetric (n := n) (r := N.rank) N.Fiber)
    (pairing : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      ∀ b v w, k.pairing b (comparison.iso.linearEquiv b v) (comparison.iso.linearEquiv b w) =
        (l.toCore b).inner v w)
    (u v : AC.smoothSections) :
    k.sectionPairing μ (SmoothAtlasNativeComparison.sectionEquiv AC N comparison u)
        (SmoothAtlasNativeComparison.sectionEquiv AC N comparison v) =
      ∫ b, atlasSectionPairing AC l u v b ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall fun b ↦ pairing b (u.val b) (v.val b))

omit [IsFiniteMeasure μ] [IsManifold (𝓡 n) ∞ B] in
private theorem eq_zero_of_forall_atlasSectionPairing_eq_zero
    {Source : B → Type*} [∀ b, AddCommGroup (Source b)] [∀ b, Module ℂ (Source b)]
    [TopologicalSpace (TotalSpace Unit Source)] (AC : SmoothComplexBundleAtlas (n := n) Source)
    (N : SmoothFiniteComplexBundle (n := n) B) (comparison : SmoothAtlasNativeComparison AC N)
    (l : ContinuousHermitianMetric Source)
    (k : SmoothHermitianMetric (n := n) (r := N.rank) N.Fiber)
    (pairing : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      ∀ b v w, k.pairing b (comparison.iso.linearEquiv b v) (comparison.iso.linearEquiv b w) =
        (l.toCore b).inner v w) :
    ∀ x, (∀ u, (∫ b, atlasSectionPairing AC l u x b ∂μ) = 0) → x = 0 :=
  eq_zero_of_transported_pairing (SmoothAtlasNativeComparison.sectionEquiv AC N comparison)
    (fun u v ↦ ∫ b, atlasSectionPairing AC l u v b ∂μ) (fun v ↦ k.sectionPairing μ v v)
    (fun v ↦ nativeCoefficientSectionEquiv_sectionPairing (μ := μ) AC N comparison l k pairing v v)
    (k.sectionPairing_self_eq_zero_iff μ)


omit [T2Space B] [SecondCountableTopology B]
  [IsSmoothPositiveMeasure (n := n) μ] [SecondCountableTopology Z] in
private theorem associatedTensorKernelEvaluation_nativePairing
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (k : ContinuousHermitianMetric F) (hk : A.IsSmoothHermitianMetric k)
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (f : (Fin ρ.dimension → ℂ) →ₗ[ℂ] A.smoothSections)
    (ev : Hom ((πS : Z → B) *ᵖ K) D)
    (hev : ∀ (p : P) (y : OrthogonalSphere r) (v : Fin ρ.dimension → ℂ),
      ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((f v).val y)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    ∀ (l : ContinuousHermitianMetric T) (c : ContinuousHermitianMetric C),
      AT.IsSmoothHermitianMetric l →
      IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore l →
      IsAssociatedKernelGramPairing S E ρ h.pairing
        (fun s t ↦ ∫ y, (k.toCore y).inner ((f s).val y) ((f t).val y) ∂ν) c →
      ∀ (N : SmoothFiniteComplexBundle (n := n) B) (comparison : SmoothAtlasNativeComparison AC N)
        (kC : SmoothHermitianMetric (n := n) (r := N.rank) N.Fiber),
        (letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
          ∀ b v w, kC.pairing b (comparison.iso.linearEquiv b v)
            (comparison.iso.linearEquiv b w) = (c.toCore b).inner v w) →
        ∀ (u v : AC.smoothSections) (s t : AT.smoothSections),
          (∀ z, s.val z = TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (πS z))) →
          (∀ z, t.val z = TensorProduct.map LinearMap.id (ev.linearMap z) (v.val (πS z))) →
          (∫ z, (l.toCore z).inner (s.val z) (t.val z)
            ∂associatedProductMeasure S.toIsPrincipalBundle μ ν hν) =
            kC.sectionPairing μ (SmoothAtlasNativeComparison.sectionEquiv AC N comparison u)
              (SmoothAtlasNativeComparison.sectionEquiv AC N comparison v) := by
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let := associatedSphereChartedSpace S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  intro AT AC l c hl hlPair hgram N comparison kC hkC u v s t hs ht
  exact (associatedTensorKernelEvaluation_integral S E A σ hσ ρ h k hk μ ν hν
    f ev hev l c hl hlPair hgram u v s t hs ht).trans
      (nativeCoefficientSectionEquiv_sectionPairing (μ := μ) AC N comparison c kC hkC u v).symm


omit [IsFiniteMeasure μ] in
private def nativeCoefficientConjugate {m : ℝ}
    {Source Target : B → Type*}
    [∀ b, AddCommGroup (Source b)] [∀ b, Module ℂ (Source b)]
    [∀ b, AddCommGroup (Target b)] [∀ b, Module ℂ (Target b)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AC₀ : SmoothComplexBundleAtlas (n := n) Source)
    (AC₁ : SmoothComplexBundleAtlas (n := n) Target)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) B)
    (coefficientSource : SmoothAtlasNativeComparison AC₀ N₀)
    (coefficientTarget : SmoothAtlasNativeComparison AC₁ N₁)
    (Pc : AtlasPseudodifferentialOperator AC₀ AC₁ m) :
    { Pn : PseudodifferentialOperator
        (n := n) (r := N₀.rank) (q := N₁.rank) N₀.Fiber N₁.Fiber μ m //
      Pn.toLinearMap =
        (SmoothAtlasNativeComparison.sectionEquiv AC₁ N₁ coefficientTarget).toLinearMap.comp
          (Pc.toLinearMap.comp
            (SmoothAtlasNativeComparison.sectionEquiv AC₀ N₀ coefficientSource).symm.toLinearMap)
    } := by
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let BN₀ := nativeSmoothComplexBundleAtlas (n := n) (r := N₀.rank) N₀.Fiber
  let BN₁ := nativeSmoothComplexBundleAtlas (n := n) (r := N₁.rank) N₁.Fiber
  let e₀ := coefficientSource.iso
  let e₁ := coefficientTarget.iso
  have hi₀ := coefficientSource.smooth_from_native
  have he₁ := coefficientTarget.smooth_to_native
  have hU₀exists := exists_atlasPseudodifferentialOperator_bundleMap
    (n := n) (M := B) (E := N₀.Fiber) (F := Source) BN₀ AC₀
    e₀.symm.toHom.linearMap hi₀
  let U₀ := hU₀exists.choose_spec.choose
  have hU₀ := hU₀exists.choose_spec.choose_spec.1
  have hU₁exists := exists_atlasPseudodifferentialOperator_bundleMap
    (n := n) (M := B) (E := Target) (F := N₁.Fiber) AC₁ BN₁ e₁.toHom.linearMap he₁
  let U₁ := hU₁exists.choose_spec.choose
  have hU₁ := hU₁exists.choose_spec.choose_spec.1
  let Pa : AtlasPseudodifferentialOperator BN₀ BN₁ m :=
    ⟨(U₁.comp (Pc.comp U₀)).toLinearMap, by
      simpa only [zero_add, add_zero] using (U₁.comp (Pc.comp U₀)).isPseudodifferentialOperator⟩
  let i₀ := nativeSmoothSectionLinearEquiv (n := n) (r := N₀.rank) N₀.Fiber
  let i₁ := nativeSmoothSectionLinearEquiv (n := n) (r := N₁.rank) N₁.Fiber
  let Pmap := i₁.toLinearMap.comp (Pa.toLinearMap.comp i₀.symm.toLinearMap)
  have hPa : IsPseudodifferentialOperator N₀.Fiber N₁.Fiber μ m Pmap := by
    apply (isAtlasPseudodifferentialOperator_native_iff μ m Pmap).mp
    have heq : i₁.symm.toLinearMap.comp (Pmap.comp i₀.toLinearMap) = Pa.toLinearMap := by
      ext u
      simp only [Pmap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        i₀.symm_apply_apply, i₁.symm_apply_apply]
    rw [heq]
    exact Pa.isPseudodifferentialOperator
  let Pn : PseudodifferentialOperator
      (n := n) (r := N₀.rank) (q := N₁.rank) N₀.Fiber N₁.Fiber μ m := ⟨Pmap, hPa⟩
  let comp₀ := atlasSmoothSectionEquiv AC₀ BN₀ e₀ coefficientSource.smooth_to_native hi₀
  let comp₁ := atlasSmoothSectionEquiv AC₁ BN₁ e₁ he₁ coefficientTarget.smooth_from_native
  have hMap₀ : U₀.toLinearMap = comp₀.symm.toLinearMap := hU₀
  have hMap₁ : U₁.toLinearMap = comp₁.toLinearMap := hU₁
  refine ⟨Pn, ?_⟩
  exact conjugate_comp_with_section_equivs comp₀ comp₁ i₀ i₁ Pc.toLinearMap
    U₀.toLinearMap U₁.toLinearMap hMap₀ hMap₁

/-- The given coefficient action and reverse kernel are the native metric adjoint. -/
def HasNativeCoefficientJointKernel
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) B)
    (k₀ : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k₁ : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    {CoefficientSource CoefficientTarget HorizontalSource HorizontalTarget VerticalTarget : Type*}
    [AddCommGroup CoefficientSource] [Module ℂ CoefficientSource]
    [AddCommGroup CoefficientTarget] [Module ℂ CoefficientTarget]
    [AddCommGroup HorizontalSource] [Module ℂ HorizontalSource]
    [AddCommGroup HorizontalTarget] [Module ℂ HorizontalTarget]
    [AddCommGroup VerticalTarget] [Module ℂ VerticalTarget]
    (S₀ : CoefficientSource ≃ₗ[ℂ] smoothSections (n := n) (r := N₀.rank) N₀.Fiber)
    (S₁ : CoefficientTarget ≃ₗ[ℂ] smoothSections (n := n) (r := N₁.rank) N₁.Fiber)
    (Φ : CoefficientSource →ₗ[ℂ] HorizontalSource) (Ψ : CoefficientTarget →ₗ[ℂ] HorizontalTarget)
    (Pc : CoefficientSource →ₗ[ℂ] CoefficientTarget)
    (H : HorizontalTarget →ₗ[ℂ] HorizontalSource) (W : HorizontalTarget →ₗ[ℂ] VerticalTarget)
    (m : ℝ) : Prop :=
  ∃ Pn : PseudodifferentialOperator
      (n := n) (r := N₀.rank) (q := N₁.rank) N₀.Fiber N₁.Fiber μ m,
    Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap) ∧
    (∀ v, H (Ψ (S₁.symm v)) =
      Φ (S₀.symm ((Pn.metricFormalAdjoint k₀ k₁).toLinearMap v))) ∧
    ∃ κ : (Pn.metricFormalAdjoint k₀ k₁).toLinearMap.ker ≃ₗ[ℂ] ↥(H.ker ⊓ W.ker),
      ∀ v, (κ v).val = Ψ (S₁.symm v.val)

omit [IsFiniteMeasure μ] in
private theorem exists_native_coefficient_jointKernel {m : ℝ}
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) B)
    (k₀ : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k₁ : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    {C₀ C₁ X₀₀ X₁₀ X₀₁ X₁₁ : Type*}
    [addC₀ : AddCommGroup C₀] [moduleC₀ : Module ℂ C₀]
    [addC₁ : AddCommGroup C₁] [moduleC₁ : Module ℂ C₁]
    [addX₀₀ : AddCommGroup X₀₀] [moduleX₀₀ : Module ℂ X₀₀]
    [addX₁₀ : AddCommGroup X₁₀] [moduleX₁₀ : Module ℂ X₁₀]
    [addX₀₁ : AddCommGroup X₀₁] [moduleX₀₁ : Module ℂ X₀₁]
    [addX₁₁ : AddCommGroup X₁₁] [moduleX₁₁ : Module ℂ X₁₁]
    (S₀ : C₀ ≃ₗ[ℂ] smoothSections (n := n) (r := N₀.rank) N₀.Fiber)
    (S₁ : C₁ ≃ₗ[ℂ] smoothSections (n := n) (r := N₁.rank) N₁.Fiber)
    (H₀ : X₀₀ →ₗ[ℂ] X₁₀) (H₁ : X₀₁ →ₗ[ℂ] X₁₁) (H₁a : X₁₁ →ₗ[ℂ] X₀₁)
    (V₀ : X₀₀ →ₗ[ℂ] X₀₁) (V₀a : X₀₁ →ₗ[ℂ] X₀₀)
    (V₁ : X₁₀ →ₗ[ℂ] X₁₁) (V₁a : X₁₁ →ₗ[ℂ] X₁₀)
    (p₀₀ : X₀₀ → X₀₀ → ℂ) (p₁₀ : X₁₀ → X₁₀ → ℂ)
    (p₀₁ : X₀₁ → X₀₁ → ℂ) (p₁₁ : X₁₁ → X₁₁ → ℂ)
    (hp₀₀ : ∀ x, (∀ u, p₀₀ u x = 0) → x = 0) (hp₁₀ : ∀ u, p₁₀ u 0 = 0)
    (hH₁ : ∀ u v, p₁₁ (H₁ u) v = p₀₁ u (H₁a v))
    (hV₀ : ∀ u v, p₀₁ (V₀ u) v = p₀₀ u (V₀a v))
    (hV₁ : ∀ u v, p₁₁ (V₁ u) v = p₁₀ u (V₁a v))
    (hcomm : ∀ u, H₁ (V₀ u) = V₁ (H₀ u))
    (Φ : C₀ ≃ₗ[ℂ] V₀a.ker) (Ψ : C₁ ≃ₗ[ℂ] V₁a.ker)
    (Pc : C₀ →ₗ[ℂ] C₁)
    (Pn : PseudodifferentialOperator (n := n) (r := N₀.rank) (q := N₁.rank) N₀.Fiber N₁.Fiber μ m)
    (hPn : Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap))
    (hP : ∀ u, H₁ (Φ u).val = (Ψ (Pc u)).val)
    (hΦ : ∀ u v, p₀₁ (Φ u).val (Φ v).val = k₀.sectionPairing μ (S₀ u) (S₀ v))
    (hΨ : ∀ u v, p₁₁ (Ψ u).val (Ψ v).val = k₁.sectionPairing μ (S₁ u) (S₁ v)) :
    HasNativeCoefficientJointKernel (μ := μ) N₀ N₁ k₀ k₁ S₀ S₁
      (V₀a.ker.subtype.comp Φ.toLinearMap) (V₁a.ker.subtype.comp Ψ.toLinearMap) Pc H₁a V₁a m := by
  let includeEval (v : C₀) := (Φ v).val
  let includeOutput (v : C₁) := (Ψ v).val
  have hPnative := conjugated_action_of_intertwiner S₀ S₁
    includeEval includeOutput H₁ Pc Pn.toLinearMap hP hPn
  have hΦn := pairing_of_section_equiv S₀ includeEval p₀₁ (k₀.sectionPairing μ) hΦ
  have hΨn := pairing_of_section_equiv S₁ includeOutput p₁₁ (k₁.sectionPairing μ) hΨ
  obtain ⟨_, hrestrict, κ, hκ⟩ := Pn.exists_adjoint_jointKernelEquiv k₀ k₁ H₀ H₁ H₁a V₀ V₀a V₁ V₁a
    p₀₀ p₁₀ p₀₁ p₁₁ hp₀₀ hp₁₀ hH₁ hV₀ hV₁ hcomm
    (S₀.symm.trans Φ) (S₁.symm.trans Ψ) hPnative hΦn hΨn
  exact ⟨Pn, hPn, hrestrict, κ, hκ⟩

omit [IsFiniteMeasure μ] in
private theorem exists_atlas_native_coefficient_jointKernel {m : ℝ} {dimension : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [MeasurableSpace M] (η : Measure M)
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) E₀₀)
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) E₀₁)
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) E₁₁)
    (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) B)
    (k₀ : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k₁ : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    {Source Target : Type*} [AddCommGroup Source] [Module ℂ Source]
    [AddCommGroup Target] [Module ℂ Target]
    (S₀ : Source ≃ₗ[ℂ] smoothSections (n := n) (r := N₀.rank) N₀.Fiber)
    (S₁ : Target ≃ₗ[ℂ] smoothSections (n := n) (r := N₁.rank) N₁.Fiber)
    (H₀ : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (hnondeg : ∀ x, (∀ u, (∫ z, atlasSectionPairing A₀₀ l₀₀ u x z ∂η) = 0) → x = 0)
    (hH₁ : IsIntegralSectionAdjoint η (atlasSectionPairing A₀₁ l₀₁)
      (atlasSectionPairing A₁₁ l₁₁) H₁ H₁a)
    (hV₀ : IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l₀₀)
      (atlasSectionPairing A₀₁ l₀₁) V₀ V₀a)
    (hV₁ : IsIntegralSectionAdjoint η (atlasSectionPairing A₁₀ l₁₀)
      (atlasSectionPairing A₁₁ l₁₁) V₁ V₁a)
    (hcomm : ∀ u, H₁ (V₀ u) = V₁ (H₀ u))
    (Φ : Source ≃ₗ[ℂ] V₀a.ker) (Ψ : Target ≃ₗ[ℂ] V₁a.ker) (Pc : Source →ₗ[ℂ] Target)
    (Pn : PseudodifferentialOperator (n := n) (r := N₀.rank) (q := N₁.rank) N₀.Fiber N₁.Fiber μ m)
    (hPn : Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap))
    (hP : ∀ u, H₁ (Φ u).val = (Ψ (Pc u)).val)
    (hΦ : ∀ u v, (∫ z, atlasSectionPairing A₀₁ l₀₁ (Φ u).val (Φ v).val z ∂η) =
      k₀.sectionPairing μ (S₀ u) (S₀ v))
    (hΨ : ∀ u v, (∫ z, atlasSectionPairing A₁₁ l₁₁ (Ψ u).val (Ψ v).val z ∂η) =
      k₁.sectionPairing μ (S₁ u) (S₁ v)) :
    HasNativeCoefficientJointKernel (μ := μ) N₀ N₁ k₀ k₁ S₀ S₁
      (V₀a.ker.subtype.comp Φ.toLinearMap) (V₁a.ker.subtype.comp Ψ.toLinearMap) Pc H₁a V₁a m := by
  let p₀₀ u v := ∫ z, atlasSectionPairing A₀₀ l₀₀ u v z ∂η
  let p₁₀ u v := ∫ z, atlasSectionPairing A₁₀ l₁₀ u v z ∂η
  let p₀₁ u v := ∫ z, atlasSectionPairing A₀₁ l₀₁ u v z ∂η
  let p₁₁ u v := ∫ z, atlasSectionPairing A₁₁ l₁₁ u v z ∂η
  exact exists_native_coefficient_jointKernel N₀ N₁ k₀ k₁ S₀ S₁ H₀ H₁ H₁a V₀ V₀a V₁ V₁a
    p₀₀ p₁₀ p₀₁ p₁₁ hnondeg (integral_atlasSectionPairing_zero_right A₁₀ l₁₀ η)
    hH₁ hV₀ hV₁ hcomm Φ Ψ Pc Pn hPn hP hΦ hΨ

/-- The prescribed native metrics and integral adjoints determine the coefficient comparison. -/
def HasCoefficientMetricAdjointComparison {n dimension : ℕ} {Base Total : Type*}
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
      (AC₁.smoothSections ≃ₗ[ℂ] V₁a.ker) → Prop) → Prop) : Prop :=
  ∀ (l₀₀ : ContinuousHermitianMetric T₀₀) (l₁₀ : ContinuousHermitianMetric T₁₀)
    (l₀₁ : ContinuousHermitianMetric T₀₁) (l₁₁ : ContinuousHermitianMetric T₁₁)
    (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
    (N₀₀ : SmoothFiniteComplexBundle (n := dimension) Total)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) Base)
    (k₀₀ : SmoothHermitianMetric (n := dimension) (r := N₀₀.rank) N₀₀.Fiber)
    (k₀ : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k₁ : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber),
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
    let _BN₀₀ := nativeSmoothComplexBundleAtlas (n := dimension) (r := N₀₀.rank) N₀₀.Fiber
    ∀ (sourceComparison : SmoothAtlasNativeComparison A₀₀ N₀₀)
      (coefficientSource : SmoothAtlasNativeComparison AC₀ N₀)
      (coefficientTarget : SmoothAtlasNativeComparison AC₁ N₁),
      let e₀₀ := sourceComparison.iso
      let e₀ := coefficientSource.iso
      let e₁ := coefficientTarget.iso
      A₀₁.IsSmoothHermitianMetric l₀₁ → A₁₁.IsSmoothHermitianMetric l₁₁ →
      (∀ z v w, k₀₀.pairing z (e₀₀.linearEquiv z v) (e₀₀.linearEquiv z w) =
        (l₀₀.toCore z).inner v w) →
      (∀ b v w, k₀.pairing b (e₀.linearEquiv b v) (e₀.linearEquiv b w) =
        (c₀.toCore b).inner v w) →
      (∀ b v w, k₁.pairing b (e₁.linearEquiv b v) (e₁.linearEquiv b w) =
        (c₁.toCore b).inner v w) →
      paired₀ l₀₁ →
      paired₁ l₁₁ →
      gram₀ c₀ → gram₁ c₁ →
      ∀ H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections,
        IsIntegralSectionAdjoint η
          (fun u v z ↦ (l₀₁.toCore z).inner (u.val z) (v.val z))
          (fun u v z ↦ (l₁₁.toCore z).inner (u.val z) (v.val z)) H₁ H₁a →
        IsIntegralSectionAdjoint η
          (fun u v z ↦ (l₀₀.toCore z).inner (u.val z) (v.val z))
          (fun u v z ↦ (l₀₁.toCore z).inner (u.val z) (v.val z)) V₀ V₀a →
        IsIntegralSectionAdjoint η
          (fun u v z ↦ (l₁₀.toCore z).inner (u.val z) (v.val z))
          (fun u v z ↦ (l₁₁.toCore z).inner (u.val z) (v.val z)) V₁ V₁a →
        let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC₀ N₀ coefficientSource
        let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC₁ N₁ coefficientTarget
        finish
          (fun Φ Ψ ↦ HasNativeCoefficientJointKernel (μ := μ) N₀ N₁ k₀ k₁ S₀ S₁
              (V₀a.ker.subtype.comp Φ.toLinearMap) (V₁a.ker.subtype.comp Ψ.toLinearMap)
              Pc.toLinearMap H₁a V₁a m)

private theorem HasCoefficientMetricAdjointComparison.of_kernel_evaluation
    {n dimension : ℕ} {Base Total Evaluation : Type*}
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
    (evaluation : Evaluation → Prop)
    (sourceValues : Evaluation → (AC₀.smoothSections ≃ₗ[ℂ] V₀a.ker) → Prop)
    (targetValues : Evaluation → (AC₁.smoothSections ≃ₗ[ℂ] V₁a.ker) → Prop)
    (kernel : HasCoefficientKernelEvaluation evaluation sourceValues targetValues
      (fun Φ Ψ ↦ ∀ u, H₁ (Φ u).val = (Ψ (Pc.toLinearMap u)).val))
    (complete : HasCoefficientMetricAdjointComparison μ η A₀₀ A₁₀ A₀₁ A₁₁ AC₀ AC₁
      H₁ V₀ V₁ V₀a V₁a Pc paired₀ paired₁ gram₀ gram₁
      (fun conclusion ↦ ∀ ev Φ Ψ, evaluation ev → sourceValues ev Φ → targetValues ev Ψ →
        (∀ u, H₁ (Φ u).val = (Ψ (Pc.toLinearMap u)).val) → conclusion Φ Ψ)) :
    HasCoefficientMetricAdjointComparison μ η A₀₀ A₁₀ A₀₁ A₁₁ AC₀ AC₁
      H₁ V₀ V₁ V₀a V₁a Pc paired₀ paired₁ gram₀ gram₁
      (HasCoefficientKernelEvaluation evaluation sourceValues targetValues) := by
  intro l₀₀ l₁₀ l₀₁ l₁₁ c₀ c₁ N₀₀ N₀ N₁ k₀₀ k₀ k₁ BN₀₀
    sourceComparison coefficientSource coefficientTarget e₀₀ e₀ e₁
    hl₀₁ hl₁₁ hk₀₀ hk₀ hk₁ hpure₀ hpure₁ hgram₀ hgram₁ H₁a hH₁ hV₀ hV₁ S₀ S₁
  apply HasCoefficientKernelEvaluation.map_conclusion
  · exact kernel
  exact complete l₀₀ l₁₀ l₀₁ l₁₁ c₀ c₁ N₀₀ N₀ N₁ k₀₀ k₀ k₁
    sourceComparison coefficientSource coefficientTarget
    hl₀₁ hl₁₁ hk₀₀ hk₀ hk₁ hpure₀ hpure₁ hgram₀ hgram₁ H₁a hH₁ hV₀ hV₁

/-- With a given kernel evaluation the comparison constructs its native joint adjoint kernel.
The other case retains the existence of a common kernel evaluation as part of the conclusion. -/
def HasAssociatedCoefficientMetricAdjointWithCompletion
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (k : ContinuousHermitianMetric F)
    (Q : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (J : AtlasPseudodifferentialOperator A A' d)
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] J.toLinearMap.ker) (complete : Bool) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
    letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
    letI : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
    let A₀₀ := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    let _A₁₀ := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hσ'
    let A₀₁ := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let A₁₁ := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let AC₀ := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    let AC₁ := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
      (associatedOrthogonalRepresentationAtlas S ρ)
    let _H₀ := C₀.horizontalLift S E A' σ' E' hσ'
    let H₁ := C₀.horizontalLift S E A σ E' hσ
    let V₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hσ' A σ hσ Q hQ
    let V₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hσ' A σ hσ Q hQ
    let V₀a := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' J hJ
    let V₁a := associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' J hJ
    let Pc := C₀.coefficientOperator S E E' ρ
    let gram (s t : Fin ρ.dimension → ℂ) :=
      ∫ y, (k.toCore y).inner ((e s).val.val y) ((e t).val.val y) ∂ν
    HasCoefficientMetricAdjointComparison μ η A₀₀ _A₁₀ A₀₁ A₁₁ AC₀ AC₁
      H₁ V₀ V₁ V₀a V₁a Pc
      (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
      (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
      (IsAssociatedKernelGramPairing S E ρ h.pairing gram)
      (IsAssociatedKernelGramPairing S E' ρ h'.pairing gram)
      (if complete then
        fun conclusion ↦
          ∀ ev (Φ : AC₀.smoothSections ≃ₗ[ℂ] V₀a.ker)
            (Ψ : AC₁.smoothSections ≃ₗ[ℂ] V₁a.ker),
            IsAssociatedKernelEvaluation S σ ρ (fun v ↦ (e v).val.val) ev →
            (∀ u, IsAssociatedTensorEvaluationSection S E σ ρ ev u.val (Φ u).val.val) →
            (∀ u, IsAssociatedTensorEvaluationSection S E' σ ρ ev u.val (Ψ u).val.val) →
            (∀ u, H₁ (Φ u).val = (Ψ (Pc.toLinearMap u)).val) → conclusion Φ Ψ
       else HasCoefficientKernelEvaluation
          (IsAssociatedKernelEvaluation S σ ρ (fun v ↦ (e v).val.val))
          (fun ev Φ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E σ ρ ev u.val (Φ u).val.val)
          (fun ev Ψ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E' σ ρ ev u.val (Ψ u).val.val))

/-- The metric-adjoint kernel of the specified native coefficient PDO identifies with
the joint kernel of the reverse horizontal and vertical actions. -/
def HasAssociatedCoefficientMetricAdjoint
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (k : ContinuousHermitianMetric F)
    (Q : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (J : AtlasPseudodifferentialOperator A A' d)
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] J.toLinearMap.ker) : Prop :=
  HasAssociatedCoefficientMetricAdjointWithCompletion (μ := μ) S E E' A σ hσ A' σ' hσ' ρ
    C₀ h h' ν hν k Q hQ J hJ e false

private theorem associated_coefficientMetricAdjoint_complete
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (k : ContinuousHermitianMetric F) (hk : A.IsSmoothHermitianMetric k)
    (Q : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (J : AtlasPseudodifferentialOperator A A' d)
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] J.toLinearMap.ker)
    :
    HasAssociatedCoefficientMetricAdjointWithCompletion S E E' A σ hσ A' σ' hσ' ρ
      C₀ h h' ν hν k Q hQ J hJ e true := by
  delta HasAssociatedCoefficientMetricAdjointWithCompletion
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η A₀₀ A₁₀ A₀₁ A₁₁ AC₀ AC₁ H₀ H₁ V₀ V₁ V₀a V₁a Pc gram
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  delta HasCoefficientMetricAdjointComparison
  intro l₀₀ l₁₀ l₀₁ l₁₁ c₀ c₁ N₀₀ N₀ N₁ k₀₀ k₀ k₁
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  intro BN₀₀ sourceComparison coefficientSource coefficientTarget e₀₀ e₀ e₁
    hl₀₁ hl₁₁ hk₀₀ hk₀ hk₁ hpure₀ hpure₁ hgram₀ hgram₁ H₁a hH₁ hV₀ hV₁ S₀ S₁
  simp only [ite_true]
  intro ev Φ Ψ hev hΦ hΨ hP
  let conjugate := nativeCoefficientConjugate (μ := μ) AC₀ AC₁ N₀ N₁
    coefficientSource coefficientTarget Pc
  let Pn := conjugate.val
  have hPn := conjugate.property
  -- Each coefficient integral is the same whole-fiber evaluation pairing.
  let f := J.toLinearMap.ker.subtype.comp e.toLinearMap
  have hpair₀ (u v : AC₀.smoothSections) :=
    associatedTensorKernelEvaluation_nativePairing (μ := μ)
      S E A σ hσ ρ h k hk ν hν f ev hev l₀₁ c₀ hl₀₁ hpure₀ hgram₀
      N₀ coefficientSource k₀ hk₀ u v (Φ u).val (Φ v).val (hΦ u) (hΦ v)
  have hpair₁ (u v : AC₁.smoothSections) :=
    associatedTensorKernelEvaluation_nativePairing (μ := μ)
      S E' A σ hσ ρ h' k hk ν hν f ev hev l₁₁ c₁ hl₁₁ hpure₁ hgram₁
      N₁ coefficientTarget k₁ hk₁ u v (Ψ u).val (Ψ v).val (hΨ u) (hΨ v)
  -- Nondegeneracy uses the supplied lower-left model, without replacing its metric.
  have hnondeg := eq_zero_of_forall_atlasSectionPairing_eq_zero
    (n := n + r) (B := Z) (Source := T') (μ := η)
    A₀₀ N₀₀ sourceComparison l₀₀ k₀₀ hk₀₀
  have hcomm (u : A₀₀.smoothSections) : H₁ (V₀ u) = V₁ (H₀ u) :=
    (DFunLike.congr_fun (C₀.horizontalLift_vertical_commute
      S E A' σ' hσ' A σ hσ E' Q hQ) u).symm
  refine exists_atlas_native_coefficient_jointKernel (M := Z) (dimension := n + r)
    (E₀₀ := T') (E₁₀ := U') (E₀₁ := T) (E₁₁ := U)
    η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    N₀ N₁ k₀ k₁ S₀ S₁ H₀ H₁ H₁a V₀ V₀a V₁ V₁a hnondeg hH₁ hV₀ hV₁ hcomm
    Φ Ψ Pc.toLinearMap Pn hPn hP ?_ ?_
  · intro u v
    exact hpair₀ u v
  · intro u v
    exact hpair₁ u v


private theorem associated_coefficientMetricAdjoint_of_kernel
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (k : ContinuousHermitianMetric F) (hk : A.IsSmoothHermitianMetric k)
    (Q : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (J : AtlasPseudodifferentialOperator A A' d)
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] J.toLinearMap.ker)
    (kernel : HasHorizontalLiftCoefficientKernelRealization S E E' A σ hσ A' σ' hσ' ρ C₀ J hJ e) :
    HasAssociatedCoefficientMetricAdjoint S E E' A σ hσ A' σ' hσ' ρ C₀ h h' ν hν k Q hQ J hJ e := by
  have complete := associated_coefficientMetricAdjoint_complete S E E' A σ hσ A' σ' hσ' ρ
    C₀ h h' ν hν k hk Q hQ J hJ e
  delta HasAssociatedCoefficientMetricAdjoint HasAssociatedCoefficientMetricAdjointWithCompletion
  classical
  delta HasHorizontalLiftCoefficientKernelRealization at kernel
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η A₀₀ A₁₀ A₀₁ A₁₁ AC₀ AC₁ H₀ H₁ V₀ V₁ V₀a V₁a Pc gram
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let ev := kernel.choose
  have hev := kernel.choose_spec.1
  let evaluations := kernel.choose_spec.2
  let Φ := evaluations.choose
  let Ψ := evaluations.choose_spec.choose
  have hΦ := evaluations.choose_spec.choose_spec.1
  have hΨ := evaluations.choose_spec.choose_spec.2.1
  have hP := evaluations.choose_spec.choose_spec.2.2
  delta HasCoefficientMetricAdjointComparison
  intro l₀₀ l₁₀ l₀₁ l₁₁ c₀ c₁ N₀₀ N₀ N₁ k₀₀ k₀ k₁
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  intro BN₀₀ sourceComparison coefficientSource coefficientTarget e₀₀ e₀ e₁
    hl₀₁ hl₁₁ hk₀₀ hk₀ hk₁ hpure₀ hpure₁ hgram₀ hgram₁ H₁a hH₁ hV₀ hV₁ S₀ S₁
  simp only [Bool.false_eq_true, ite_false]
  refine ⟨ev, hev, Φ, Ψ, hΦ, hΨ, ?_⟩
  exact complete l₀₀ l₁₀ l₀₁ l₁₁ c₀ c₁ N₀₀ N₀ N₁ k₀₀ k₀ k₁
    sourceComparison coefficientSource coefficientTarget hl₀₁ hl₁₁ hk₀₀ hk₀ hk₁
    hpure₀ hpure₁ hgram₀ hgram₁ H₁a hH₁ hV₀ hV₁ ev Φ Ψ hev hΦ hΨ hP

/-- The metric-adjoint kernel of the specified coefficient PDO is the original joint kernel. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_coefficientMetricAdjoint
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)
    (k : ContinuousHermitianMetric F) (hk : A.IsSmoothHermitianMetric k)
    (Q : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (J : AtlasPseudodifferentialOperator A A' d)
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] J.toLinearMap.ker)
    (he : ∀ (g : G) (y : OrthogonalSphere r) (v : Fin ρ.dimension → ℂ),
      (e (ρ.representation g v)).val.val (g • y) =
        σ.linearMap g y ((e v).val.val y)) :
    HasAssociatedCoefficientMetricAdjoint S E E' A σ hσ A' σ' hσ' ρ C₀ h h' ν hν k Q hQ J hJ e := by
  have kernel := C₀.exists_horizontalLift_coefficientKernelRealization
    S E E' A σ hσ A' σ' hσ' ρ J hJ e he
  exact associated_coefficientMetricAdjoint_of_kernel S E E' A σ hσ A' σ' hσ' ρ
    C₀ h h' ν hν k hk Q hQ J hJ e kernel

end AtiyahSinger
