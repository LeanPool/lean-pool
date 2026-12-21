/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalDualApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalSymbolFactor
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePrincipalConjugate
public import LeanPool.AtiyahSinger.Analysis.FiniteRegularizationNormBounds

/-!
# Native horizontal regularization with its tensor factor

Public module ID: M0171.

The horizontal lift has a family of native order-one operators with the cutoff
tensor-symbol representative and simultaneous positive and negative Sobolev
error bounds. The bounded limiting horizontal realization and both error
constants are chosen before the regularization parameter.

The caller supplies the native models and smooth equivalences. The estimates
use the canonical transport of this same native family through those fixed
equivalences.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

variable [T2Space B]

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable {a' : ℕ}
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)
local notation "V₁" => EuclideanSpace ℂ (Fin a')

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

variable [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

namespace PrincipalPseudodifferentialLocalization

private theorem linearMap_double_sum {Outer Inner Source Target : Type*}
    [Fintype Outer] [Fintype Inner] [AddCommMonoid Source] [Module ℂ Source]
    [AddCommMonoid Target] [Module ℂ Target]
    (evaluate : Source →ₗ[ℂ] Target) (value : Outer → Inner → Source) :
    evaluate (∑ k, ∑ j, value k j) = ∑ k, ∑ j, evaluate (value k j) := by
  exact (map_sum evaluate (fun k ↦ ∑ j, value k j) Finset.univ).trans
    (Finset.sum_congr rfl fun k _ ↦ map_sum evaluate (value k) Finset.univ)

private theorem finite_horizontal_cutoff_norm_bounds
    {Source Target High Low Output Negative Outer Inner : Type*} [Fintype Outer] [Fintype Inner]
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    [NormedAddCommGroup High] [NormedSpace ℂ High]
    [NormedAddCommGroup Low] [NormedSpace ℂ Low]
    [NormedAddCommGroup Output] [NormedSpace ℂ Output]
    [NormedAddCommGroup Negative] [NormedSpace ℂ Negative]
    (inputHigh : Source →ₗ[ℂ] High) (inputLow : Source →ₗ[ℂ] Low)
    (output : Target →ₗ[ℂ] Output) (negative : Target →ₗ[ℂ] Negative)
    (original cutoff : Source →ₗ[ℂ] Target) (pieces : Outer → Inner → Source →ₗ[ℂ] Target)
    (raw : Outer → Inner → Source → Target)
    (R Rε : High →L[ℂ] Output) (Cp Cn ε : ℝ)
    (hR : ∀ u, R (inputHigh u) = output (original u))
    (hpieces : ∀ k j u, pieces k j u = raw k j u)
    (hcutoff : cutoff = ∑ k, ∑ j, pieces k j)
    (hRε : ∀ u, Rε (inputHigh u) = output (∑ k, ∑ j, pieces k j u))
    (herror : ‖Rε - R‖ ≤ Cp * ε)
    (hnegative : ∀ u, ‖negative (original u - ∑ k, ∑ j, raw k j u)‖ ≤ Cn * ε * ‖inputLow u‖)
    (u : Source) :
    (‖output (cutoff u - original u)‖ ≤ Cp * ε * ‖inputHigh u‖) ∧
      (‖negative (cutoff u - original u)‖ ≤ Cn * ε * ‖inputLow u‖) := by
  have h := finite_regularization_paired_norm_bounds
    inputHigh inputLow output negative original original 0 (fun _ : Unit ↦ cutoff)
    (fun _ ↦ pieces) (fun _ ↦ raw) R (fun _ ↦ Rε) Cp Cn (fun _ ↦ ε)
    (add_zero _).symm hR (fun _ ↦ hpieces) (fun _ ↦ hcutoff) (fun _ ↦ hRε)
    (fun _ ↦ herror) (fun _ w ↦ by simpa only [LinearMap.zero_apply, add_zero] using hnegative w)
    () u
  simpa only [LinearMap.zero_apply, add_zero] using h

private theorem atlasHorizontalCutoff_norm_bounds
    {m : ℕ} {M Outer Inner : Type*} [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (H : A.smoothSections →ₗ[ℂ] B.smoothSections) (U : AtlasPseudodifferentialOperator A B 1)
    (Q : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
    (raw : Outer → Inner → A.smoothSections →ₗ[ℂ] B.smoothSections)
    (R Rε : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0) (Cp Cn ε : ℝ)
    (hR : ∀ u, R (Li.smoothToSobolev 1 u) = Lo.smoothToSobolev 0 (H u))
    (hQ : ∀ k j, (Q k j).toLinearMap = raw k j)
    (hU : U.toLinearMap = ∑ k, ∑ j, (Q k j).toLinearMap)
    (hRε : ∀ u, Rε (Li.smoothToSobolev 1 u) =
      Lo.smoothToSobolev 0 (∑ k, ∑ j, (Q k j).toLinearMap u))
    (herror : ‖Rε - R‖ ≤ Cp * ε)
    (hnegative : ∀ u, ‖Lo.smoothToSobolev (-1) (H u - ∑ k, ∑ j, raw k j u)‖ ≤
      Cn * ε * ‖Li.smoothToSobolev 0 u‖) :
    ∀ u, (‖Lo.smoothToSobolev 0 (U.toLinearMap u - H u)‖ ≤ Cp * ε * ‖Li.smoothToSobolev 1 u‖) ∧
      (‖Lo.smoothToSobolev (-1) (U.toLinearMap u - H u)‖ ≤ Cn * ε * ‖Li.smoothToSobolev 0 u‖) :=
  @finite_horizontal_cutoff_norm_bounds A.smoothSections B.smoothSections
    (Li.SobolevSpace 1) (Li.SobolevSpace 0) (Lo.SobolevSpace 0) (Lo.SobolevSpace (-1))
    Outer Inner _ _ _ _ _ _ (Li.sobolevNormedAddCommGroup 1) (Li.sobolevNormedSpace 1)
    (Li.sobolevNormedAddCommGroup 0) (Li.sobolevNormedSpace 0)
    (Lo.sobolevNormedAddCommGroup 0) (Lo.sobolevNormedSpace 0)
    (Lo.sobolevNormedAddCommGroup (-1)) (Lo.sobolevNormedSpace (-1))
    (Li.smoothToSobolev 1) (Li.smoothToSobolev 0) (Lo.smoothToSobolev 0) (Lo.smoothToSobolev (-1))
    H U.toLinearMap (fun k j ↦ (Q k j).toLinearMap) (fun k j w ↦ raw k j w) R Rε Cp Cn ε hR
    (fun k j w ↦ LinearMap.congr_fun (hQ k j) w) hU hRε herror hnegative

/-- A family of section errors is bounded in specified source and target Sobolev norms. -/
def HasSobolevNormError {Parameter Source Target : Type*} (error : Parameter → Source → Target)
    (sourceNorm : Source → ℝ) (targetNorm : Target → ℝ)
    (scale : Parameter → ℝ) (C : ℝ) : Prop :=
  ∀ ε u, targetNorm (error ε u) ≤ C * scale ε * sourceNorm u

private theorem conjugate_section_apply {Source Target NativeSource NativeTarget : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    [AddCommGroup NativeSource] [Module ℂ NativeSource]
    [AddCommGroup NativeTarget] [Module ℂ NativeTarget]
    (input : Source ≃ₗ[ℂ] NativeSource) (output : Target ≃ₗ[ℂ] NativeTarget)
    (original : Source →ₗ[ℂ] Target) (conjugate : NativeSource →ₗ[ℂ] NativeTarget)
    (equality : conjugate = output.toLinearMap.comp (original.comp input.symm.toLinearMap))
    (sectionValue : Source) :
    output.symm (conjugate (input sectionValue)) = original sectionValue := by
  subst conjugate
  change output.symm (output (original (input.symm (input sectionValue)))) =
    original sectionValue
  rw [output.symm_apply_apply, input.symm_apply_apply]

private theorem exists_nativePrincipalConjugate_pointwise
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (U : AtlasPseudodifferentialOperator A B 1) (s : atlasGlobalSymbolSpace A B 1)
    (hs : U.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 s)
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M) :
    letI := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
    let Ai := nativeSmoothComplexBundleAtlas (n := m) (r := Nin.rank) Nin.Fiber
    let Ao := nativeSmoothComplexBundleAtlas (n := m) (r := Nout.rank) Nout.Fiber
    ∀ (ei : Iso Source Nin.Fiber) (eo : Iso Target Nout.Fiber)
      (hei : IsSmoothAtlasBundleMap A Ai ei.toHom.linearMap)
      (hii : IsSmoothAtlasBundleMap Ai A ei.symm.toHom.linearMap)
      (heo : IsSmoothAtlasBundleMap B Ao eo.toHom.linearMap)
      (hio : IsSmoothAtlasBundleMap Ao B eo.symm.toHom.linearMap),
      let Si := (atlasSmoothSectionEquiv A Ai ei hei hii).trans
        (nativeSmoothSectionLinearEquiv (n := m) (r := Nin.rank) Nin.Fiber)
      let So := (atlasSmoothSectionEquiv B Ao eo heo hio).trans
        (nativeSmoothSectionLinearEquiv (n := m) (r := Nout.rank) Nout.Fiber)
      ∃ (p : globalSymbolSpace (n := m) (r := Nin.rank) (q := Nout.rank) Nin.Fiber Nout.Fiber 1)
        (P : PseudodifferentialOperator (n := m) (r := Nin.rank) (q := Nout.rank)
          Nin.Fiber Nout.Fiber η 1),
        (∀ z ξ w, p.val z ξ (ei.linearEquiv z w) = eo.linearEquiv z (s.val z ξ w)) ∧
        (∀ w, So.symm (P.toLinearMap (Si w)) = U.toLinearMap w) ∧
        P.principalSymbol = globalPrincipalSymbolClass Nin.Fiber Nout.Fiber 1 p := by
  let := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  intro Ai Ao ei eo hei hii heo hio Si So
  obtain ⟨p, P, hp, hP, hprincipal, _⟩ :=
    U.exists_native_conjugate_principalSymbol (μ := η) s hs Nin Nout ei eo hei hii heo hio
  refine ⟨p, P, ?_, conjugate_section_apply Si So U.toLinearMap P.toLinearMap hP, hprincipal⟩
  intro z ξ w
  have hvalue := LinearMap.congr_fun (hp z ξ) (ei.linearEquiv z w)
  exact hvalue.trans (congrArg (fun v ↦ eo.linearEquiv z (s.val z ξ v))
    ((ei.linearEquiv z).symm_apply_apply w))

/-- The native operators realize the prescribed symbols with two Sobolev error bounds. -/
def HasNativeCutoffRealization {Parameter Operator Symbol Realization Source Target : Type*}
    (realizesLift : Realization → Prop)
    (principalClass : Parameter → Operator → Symbol → Prop)
    (fiberFormula : Parameter → Symbol → Prop)
    (error : Operator → Source → Target) (scale : Parameter → ℝ)
    (inputZero inputOne : Source → ℝ) (outputZero outputNegative : Target → ℝ) : Prop :=
  ∃ (R : Realization) (Cp Cn : ℝ) (P : Parameter → Operator) (p : Parameter → Symbol),
    realizesLift R ∧ 0 ≤ Cp ∧ 0 ≤ Cn ∧
    (∀ ε, principalClass ε (P ε) (p ε)) ∧ (∀ ε, fiberFormula ε (p ε)) ∧
    HasSobolevNormError (fun ε ↦ error (P ε)) inputOne outputZero scale Cp ∧
    HasSobolevNormError (fun ε ↦ error (P ε)) inputZero outputNegative scale Cn

/-- Recover the principal symbol family independently of the approximation witnesses. -/
theorem HasNativeCutoffRealization.symbols
    {Parameter Operator Symbol Realization Source Target : Type*}
    {realizesLift : Realization → Prop}
    {principalClass : Parameter → Operator → Symbol → Prop}
    {fiberFormula : Parameter → Symbol → Prop}
    {error : Operator → Source → Target} {scale : Parameter → ℝ}
    {inputZero inputOne : Source → ℝ} {outputZero outputNegative : Target → ℝ}
    (data : HasNativeCutoffRealization realizesLift principalClass fiberFormula error scale
      inputZero inputOne outputZero outputNegative) :
    ∃ (P : Parameter → Operator) (p : Parameter → Symbol),
      (∀ ε, principalClass ε (P ε) (p ε)) ∧ (∀ ε, fiberFormula ε (p ε)) := by
  obtain ⟨_, _, _, P, p, _, _, _, hprincipal, hformula, _⟩ := data
  exact ⟨P, p, hprincipal, hformula⟩

/-- The native realization of an atlas symbol specified on two families of fiber generators. -/
def HasNativeLiftInAtlas {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source) (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
    (H : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    {GeneratorLeft GeneratorRight : M → Type*}
    (sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z)
    (symbolValue : ℝ → ∀ z : M, CotangentFiber (n := m) z →
      GeneratorLeft z → GeneratorRight z → Target z) : Prop := by
  refine ∀ (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M), ?_
  letI := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  let Ai := nativeSmoothComplexBundleAtlas (n := m) (r := Nin.rank) Nin.Fiber
  let Ao := nativeSmoothComplexBundleAtlas (n := m) (r := Nout.rank) Nout.Fiber
  refine ∀ (ei : Iso Source Nin.Fiber) (eo : Iso Target Nout.Fiber)
        (hei : IsSmoothAtlasBundleMap AT Ai ei.toHom.linearMap)
        (hii : IsSmoothAtlasBundleMap Ai AT ei.symm.toHom.linearMap)
        (heo : IsSmoothAtlasBundleMap AT' Ao eo.toHom.linearMap)
        (hio : IsSmoothAtlasBundleMap Ao AT' eo.symm.toHom.linearMap), ?_
  let Si := (atlasSmoothSectionEquiv AT Ai ei hei hii).trans
    (nativeSmoothSectionLinearEquiv (n := m) (r := Nin.rank) Nin.Fiber)
  let So := (atlasSmoothSectionEquiv AT' Ao eo heo hio).trans
    (nativeSmoothSectionLinearEquiv (n := m) (r := Nout.rank) Nout.Fiber)
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  let scale (ε : Eps) := ε.val
  let inputNorm (s : ℝ) (u : AT.smoothSections) :=
    letI := Li.sobolevNormedAddCommGroup s
    ‖Li.smoothToSobolev s u‖
  let outputNorm (s : ℝ) (u : AT'.smoothSections) :=
    letI := Lo.sobolevNormedAddCommGroup s
    ‖Lo.smoothToSobolev s u‖
  let inputZero := inputNorm 0
  let inputOne := inputNorm 1
  let outputZero := outputNorm 0
  let outputNegative := outputNorm (-1)
  let Operator := PseudodifferentialOperator (n := m) (r := Nin.rank) (q := Nout.rank)
    Nin.Fiber Nout.Fiber η 1
  let Symbol := globalSymbolSpace (n := m) (r := Nin.rank) (q := Nout.rank)
    Nin.Fiber Nout.Fiber 1
  let realizesLift (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0) :=
    ∀ u, R (Li.smoothToSobolev 1 u) = Lo.smoothToSobolev 0 (H u)
  let principalClass (_ε : Eps) (P : Operator) (p : Symbol) :=
    P.principalSymbol = globalPrincipalSymbolClass (n := m) (r := Nin.rank) (q := Nout.rank)
      Nin.Fiber Nout.Fiber 1 p
  let fiberFormula (ε : Eps) (p : Symbol) :=
    ∀ (z : M) ξ (u : GeneratorLeft z) (v : GeneratorRight z),
      p.val z ξ (ei.linearEquiv z (sourceVector z u v)) =
        eo.linearEquiv z (symbolValue ε.val z ξ u v)
  let error (P : Operator) (u : AT.smoothSections) := So.symm (P.toLinearMap (Si u)) - H u
  exact HasNativeCutoffRealization realizesLift principalClass fiberFormula error
    scale inputZero inputOne outputZero outputNegative

/-- The prescribed native principal symbol family on the two fiber generators. -/
structure NativeLiftSymbolFamily {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {GeneratorLeft GeneratorRight : M → Type*}
    (sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z)
    (symbolValue : ℝ → ∀ z : M, CotangentFiber (n := m) z →
      GeneratorLeft z → GeneratorRight z → Target z)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M)
    (ei : ∀ z, Source z ≃ₗ[ℂ] Nin.Fiber z) (eo : ∀ z, Target z ≃ₗ[ℂ] Nout.Fiber z) where
  /-- The native lift for every admissible cutoff. -/
  operators : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
    PseudodifferentialOperator (n := m) (r := Nin.rank) (q := Nout.rank) Nin.Fiber Nout.Fiber η 1
  /-- A full symbol realizing each principal symbol. -/
  symbols : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
    globalSymbolSpace (n := m) (r := Nin.rank) (q := Nout.rank) Nin.Fiber Nout.Fiber 1
  /-- Each full symbol represents the prescribed operator. -/
  principal : ∀ ε, (operators ε).principalSymbol =
    globalPrincipalSymbolClass (n := m) Nin.Fiber Nout.Fiber 1 (symbols ε)
  /-- The lift has the prescribed value on each pair of generators. -/
  value : ∀ ε (z : M) ξ (u : GeneratorLeft z) (v : GeneratorRight z),
    (symbols ε).val z ξ (ei z (sourceVector z u v)) = eo z (symbolValue ε.val z ξ u v)

/-- Native symbol families whose values agree with the prescribed tensor generators. -/
def HasNativeLiftSymbolFamily {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source) (AT' : SmoothComplexBundleAtlas (n := m) Target)
    {GeneratorLeft GeneratorRight : M → Type*}
    (sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z)
    (symbolValue : ℝ → ∀ z : M, CotangentFiber (n := m) z →
      GeneratorLeft z → GeneratorRight z → Target z) : Prop :=
  ∀ (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M),
    letI := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
    let Ai := nativeSmoothComplexBundleAtlas (n := m) (r := Nin.rank) Nin.Fiber
    let Ao := nativeSmoothComplexBundleAtlas (n := m) (r := Nout.rank) Nout.Fiber
    ∀ (ei : Iso Source Nin.Fiber) (eo : Iso Target Nout.Fiber)
      (_hei : IsSmoothAtlasBundleMap AT Ai ei.toHom.linearMap)
      (_hii : IsSmoothAtlasBundleMap Ai AT ei.symm.toHom.linearMap)
      (_heo : IsSmoothAtlasBundleMap AT' Ao eo.toHom.linearMap)
      (_hio : IsSmoothAtlasBundleMap Ao AT' eo.symm.toHom.linearMap),
      Nonempty (NativeLiftSymbolFamily sourceVector symbolValue η Nin Nout
        ei.linearEquiv eo.linearEquiv)

/-- Recover the principal symbols independently of the native Sobolev approximation. -/
theorem HasNativeLiftInAtlas.symbols {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source) (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
    (H : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    {GeneratorLeft GeneratorRight : M → Type*}
    (sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z)
    (symbolValue : ℝ → ∀ z : M, CotangentFiber (n := m) z →
      GeneratorLeft z → GeneratorRight z → Target z)
    (data : HasNativeLiftInAtlas AT AT' Li Lo H sourceVector symbolValue) :
    HasNativeLiftSymbolFamily AT AT' sourceVector symbolValue := by
  intro η hη Nin Nout Ai Ao ei eo hei hii heo hio
  let := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  have nativeData := data η Nin Nout ei eo hei hii heo hio
  obtain ⟨P, p, hprincipal, hvalue⟩ := HasNativeCutoffRealization.symbols nativeData
  exact ⟨⟨P, p, hprincipal, hvalue⟩⟩

/-- The actual cutoff symbol and both Sobolev bounds in the fixed native models. -/
def HasHorizontalLiftNativeRegularization
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A) : Prop := by
  letI := modelTopology V₀ E
  letI := modelTopology V₁ E'
  letI : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  letI : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
  let H := L.horizontalLift S E A σ E' hσ
  exact ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
    HasNativeLiftInAtlas AT AT' Li Lo H
      (fun (z : Z) (u : E (πS z)) (v : D z) ↦ u ⊗ₜ[ℂ] v)
      (fun ε z ξ u v ↦ horizontalCutoffFactor (a := a) (a' := a') S E A E' L J ε z ξ u ⊗ₜ[ℂ] v)

omit [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- The full finite horizontal chart symbol is identity amplification of its horizontal factor. -/
theorem horizontalCutoff_sum_eq_tensorFactor
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin L.size, BundleChartCutoff (r := a') E' (L.piece k).chart)
    (hCo : ∀ k, (L.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (L.center k)).baseSet)
    (hCoF : ∀ k, (Co k).frame = (L.piece k).output.frame)
    (hCoOne : ∀ k x, x ∈ tsupport (L.piece k).output.cutoff → (Co k).cutoff x = 1)
    (κ : Fin L.size → Fin J.size → Y → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
    (hκs : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (hκOne : ∀ k j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ k j y = 1)
    (ε : ℝ) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let Kout (k : Fin L.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
      ⟨J.frameIndex j, κ k j, hκ k j, hκK k j, hκs k j⟩
    let CP (k : Fin L.size) (j : Fin J.size) :=
      associatedSphereProductChart S (L.center k) (L.piece k).chart (J.chart j)
    let Din (k : Fin L.size) (j : Fin J.size) :=
      associatedSphereTensorChartCutoff S E A σ hσ (L.center k) (L.piece k).chart
        (L.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦
          L.piece_support k ⟨x, Or.inr hx, hxy⟩) (J.chart j) (J.chartCutoff j)
    let Dout (k : Fin L.size) (j : Fin J.size) :=
      associatedSphereTensorChartCutoff S E' A σ hσ (L.center k) (L.piece k).chart
        (Co k) (hCo k) (J.chart j) (Kout k j)
    let α (k : Fin L.size) :=
      zeroExtendedSymbol Set.univ (L.piece k).output.cutoff (L.piece k).symbol
    ∀ (g : Fin L.size → Fin J.size → atlasGlobalSymbolSpace AT AT' 1),
      (∀ k j z ξ, (g k j).val z ξ =
        compatibleChartGlobalSymbol AT AT' (CP k j) (Din k j) (Dout k j)
          (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
            (productCutoffSymbol (α k) (κ k j) ε x ξ)) z ξ) →
      ∀ (z : Z) (ξ : CotangentFiber (n := n + r) z),
        (∑ i, ∑ j, g i j).val z ξ = TensorProduct.map
          (horizontalCutoffFactor (a := a) (a' := a') S E A E' L J ε z ξ)
          (LinearMap.id : Module.End ℂ (D z)) := by
  classical
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro AT AT' Kout CP Din Dout α g hg z ξ
  let ev : atlasGlobalSymbolSpace AT AT' 1 →ₗ[ℂ] (T z →ₗ[ℂ] T' z) :=
    (LinearMap.proj ξ).comp ((LinearMap.proj z).comp
      (atlasGlobalSymbolSpace AT AT' 1).subtype)
  have heval := linearMap_double_sum ev g
  refine heval.trans ?_
  let rowFactor (i : Fin L.size) : E (πS z) →ₗ[ℂ] E' (πS z) := ∑ j,
    let chart := associatedSphereProductChart S (L.center i) (L.piece i).chart (J.chart j)
    let cov := split (covectorInChart chart z ξ)
    let weight := J.cutoff j (associatedSphereTrivialization S (L.center i) z).2 *
      productFrequencyCutoff ε ‖cov.1‖ ‖cov.2‖
    (weight : ℂ) • ((L.piece i).globalSymbolFunction (πS z)
      (covectorFromChart (L.piece i).chart (πS z) cov.1)).toLinearMap
  have hi (i : Fin L.size) :
      (∑ j, (g i j).val z ξ) =
        TensorProduct.map (rowFactor i) (LinearMap.id : Module.End ℂ (D z)) := by
    have hrow := associatedSphereTensorHorizontalSymbol_eq_finiteTensorFactor
      S E A σ E' (L.piece i) hσ (L.center i)
      (fun _ ⟨x, hx, hxy⟩ ↦ L.piece_support i ⟨x, Or.inr hx, hxy⟩)
      (fun _ ⟨x, hx, hxy⟩ ↦ L.piece_support i ⟨x, Or.inl hx, hxy⟩)
      J (Co i) (hCoF i) (hCo i) (hCoOne i) (κ i) (hκ i) (hκK i)
      (hκs i) (hκOne i) ε
    refine hrow (fun j ↦ (g i j).val) ?_ z ξ
    intro j y η'
    exact (hg i j y η').trans
      (compatibleChartGlobalSymbol_eq_extendedCoordinateOperator _ _ _ _ _ _ y η')
  change (∑ i, ∑ j, (g i j).val z ξ) = _
  rw [Finset.sum_congr rfl (fun i _ ↦ hi i)]
  change (∑ j : Fin L.size, (LinearMap.rTensorHom (R := ℂ) (D z)) _) =
    (LinearMap.rTensorHom (R := ℂ) (D z)) _
  exact (map_sum (LinearMap.rTensorHom (R := ℂ) (D z)) _ Finset.univ).symm

private def HasAtlasHorizontalRegularization {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (H : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z) : Prop :=
  ∃ (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0) (Cp Cn : ℝ),
    (∀ w, R (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (H w)) ∧
    0 ≤ Cp ∧ 0 ≤ Cn ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (U : AtlasPseudodifferentialOperator A B 1) (s : atlasGlobalSymbolSpace A B 1),
        U.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 s ∧
        (∀ z ξ, s.val z ξ = formula ε z ξ) ∧
        ∀ w, (‖Lo.smoothToSobolev 0 (U.toLinearMap w - H w)‖ ≤
            Cp * ε * ‖Li.smoothToSobolev 1 w‖) ∧
          (‖Lo.smoothToSobolev (-1) (U.toLinearMap w - H w)‖ ≤
            Cn * ε * ‖Li.smoothToSobolev 0 w‖)

private theorem HasHorizontalLiftCutoffRealization.atlasRegularization
    {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (limit : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (data : HasHorizontalLiftCutoffRealization Li Lo rankIn rankOut localize extend limit symbol)
    (negative : ∀ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
      (O : ∀ (_k : Outer) j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ]
        B.smoothSections),
      (∀ k j w z, I k j w z = localize k j w z) →
      (∀ k j v z, (O k j v).val z = extend k j v z) →
      ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (U : ∀ (_k : Outer) j,
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
            𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))),
        (∀ k j v z, U k j v z = quantize (symbol k j ε) v z) →
        ∀ w, ‖Lo.smoothToSobolev (-1) (limit w - ∑ k, ∑ j, O k j (U k j (I k j w)))‖ ≤
          Cn * ε * ‖Li.smoothToSobolev 0 w‖)
    (principal : ∀ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
      (O : ∀ (_k : Outer) j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ]
        B.smoothSections),
      (∀ k j w z, I k j w z = localize k j w z) →
      (∀ k j v z, (O k j v).val z = extend k j v z) →
      ∀ (ε : ℝ), 0 < ε → ∀ (Q : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
        (U : ∀ (_k : Outer) j,
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
            𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))),
        (∀ k j, (Q k j).toLinearMap = (O k j).comp ((U k j).toLinearMap.comp (I k j))) →
        (∀ k j v z, U k j v z = quantize (symbol k j ε) v z) →
        ∃ (P : AtlasPseudodifferentialOperator A B 1) (s : atlasGlobalSymbolSpace A B 1),
          P.toLinearMap = ∑ k, ∑ j, (Q k j).toLinearMap ∧
          P.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 s ∧
          (∀ z ξ, s.val z ξ = formula ε z ξ)) :
    HasAtlasHorizontalRegularization Li Lo limit formula := by
  obtain ⟨I, O, hI, hO, R, hR, Cp, hCp, hpositive⟩ := data
  obtain ⟨Cn, hCn, hnegative⟩ := negative I O hI hO
  refine ⟨R, Cp, Cn, hR, hCp, hCn, ?_⟩
  intro ε hε hεone
  obtain ⟨Q, Ulocal, Rε, hQ, hUlocal, hRε, herrε⟩ := hpositive ε hε hεone
  obtain ⟨P, s, hP, hs, hfactor⟩ := principal I O hI hO ε hε Q Ulocal hQ hUlocal
  have hquantitative := atlasHorizontalCutoff_norm_bounds Li Lo limit P Q
    (fun k j ↦ (O k j).comp ((Ulocal k j).toLinearMap.comp (I k j)))
    R Rε Cp Cn ε hR hQ hP hRε herrε (hnegative ε hε hεone Ulocal hUlocal)
  exact ⟨P, s, hs, hfactor, hquantitative⟩

private theorem HasNativeLiftInAtlas.of_atlas {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source) (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
    (H : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    {GeneratorLeft GeneratorRight : M → Type*}
    (sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z)
    (symbolValue : ℝ → ∀ z : M, CotangentFiber (n := m) z →
      GeneratorLeft z → GeneratorRight z → Target z)
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (atlas : HasAtlasHorizontalRegularization Li Lo H formula)
    (hformula : ∀ ε z ξ u v, formula ε z ξ (sourceVector z u v) = symbolValue ε z ξ u v) :
    HasNativeLiftInAtlas AT AT' Li Lo H sourceVector symbolValue := by
  classical
  delta HasNativeLiftInAtlas
  intro η hη Nin Nout
  let := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  intro Ai Ao ei eo hei hii heo hio Si So Eps scale inputNorm outputNorm
    inputZero inputOne outputZero outputNegative Operator Symbol realizesLift principalClass
    fiberFormula error
  delta HasNativeCutoffRealization
  obtain ⟨R, Cp, Cn, hR, hCp, hCn, hcutoff⟩ := atlas
  -- Transport each regularized operator to the fixed native models with its symbol.
  have hone (ε : Eps) :
      ∃ (p : Symbol) (P : Operator), principalClass ε P p ∧ fiberFormula ε p ∧
        (∀ u, outputZero (error P u) ≤ Cp * scale ε * inputOne u) ∧
        (∀ u, outputNegative (error P u) ≤ Cn * scale ε * inputZero u) := by
    obtain ⟨U, s, hsU, hfactor, hquantitative⟩ := hcutoff ε.val ε.property.1 ε.property.2
    have hnative := exists_nativePrincipalConjugate_pointwise η U s hsU Nin Nout
      ei eo hei hii heo hio
    let p : Symbol := hnative.choose
    let P : Operator := hnative.choose_spec.choose
    have hp := hnative.choose_spec.choose_spec.1
    have htransport := hnative.choose_spec.choose_spec.2.1
    have hprincipal := hnative.choose_spec.choose_spec.2.2
    have hvalue (z : M) (ξ : CotangentFiber (n := m) z)
        (u : GeneratorLeft z) (v : GeneratorRight z) :
        p.val z ξ (ei.linearEquiv z (sourceVector z u v)) = eo.linearEquiv z
          (symbolValue ε.val z ξ u v) :=
      (hp z ξ (sourceVector z u v)).trans (congrArg (eo.linearEquiv z)
        ((LinearMap.congr_fun (hfactor z ξ) (sourceVector z u v)).trans (hformula ε.val z ξ u v)))
    refine ⟨p, P, hprincipal, hvalue, ?_, ?_⟩
    · intro w
      have heq := congrArg (fun v : AT'.smoothSections ↦ outputZero (v - H w)) (htransport w)
      exact heq.le.trans (hquantitative w).1
    · intro w
      have heq := congrArg (fun v : AT'.smoothSections ↦ outputNegative (v - H w)) (htransport w)
      exact heq.le.trans (hquantitative w).2
  choose pn Pn hprincipal htensor hpos hneg using hone
  exact ⟨R, Cp, Cn, Pn, pn, hR, hCp, hCn, hprincipal, htensor, hpos, hneg⟩

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem exists_horizontalLift_atlas_regularization_of_cutoffs
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A)
    (regularization : HasHorizontalLiftRegularization S E A σ E' L hσ J) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    letI := linearModelChartedSpace split.symm Z
    letI := isManifold_linearModelChartedSpace split.symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let H := L.horizontalLift S E A σ E' hσ
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      HasAtlasHorizontalRegularization (m := n + r) (M := Z) Li Lo H
        (fun ε z ξ ↦ TensorProduct.map
          (horizontalCutoffFactor (a := a) (a' := a') S E A E' L J ε z ξ)
          (LinearMap.id : Module.End ℂ (D z))) := by
  classical
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro modelSplit AT AT' H Li Lo
  -- Select the finite chart construction once, before the regularization parameter.
  have hreg := regularization Li Lo
  obtain ⟨Co, hCo, κ, hκ, hκK, hκs, hCoF, hCoI, hCoOne, hκOne, positive⟩ := hreg
  refine HasHorizontalLiftCutoffRealization.atlasRegularization (m := n + r) (M := Z)
    (Outer := Fin L.size) (Inner := Fin J.size) (Source := T) (Target := T')
    (A := AT) (B := AT') Li Lo (fun j ↦ a * A.rank (J.frameIndex j))
    (fun j ↦ a' * A.rank (J.frameIndex j)) _ _ H _ (data := positive)
    (formula := fun ε z ξ ↦ TensorProduct.map
      (horizontalCutoffFactor (a := a) (a' := a') S E A E' L J ε z ξ)
      (LinearMap.id : Module.End ℂ (D z))) ?_ ?_
  · intro I O hI hO
    exact L.horizontalLift_error_sobolev_neg_one_bound S E A σ E' hσ J
      Co hCoF hCo hCoOne κ hκ hκK hκs hκOne I O hI hO Li Lo
  · intro I O hI hO ε hε Q Ulocal hQ hUlocal
    have principal := L.exists_horizontalCutoff_principalSymbol
      S E A σ E' hσ J Co hCo κ hκ hκK hκs hCoF hCoI
      I O hI hO ε hε Q Ulocal hQ hUlocal
    let g := principal.choose
    have hg := principal.choose_spec.1
    let U := principal.choose_spec.2.choose
    have hU := principal.choose_spec.2.choose_spec.1
    have hsU := principal.choose_spec.2.choose_spec.2
    let s : atlasGlobalSymbolSpace AT AT' 1 := ∑ i, ∑ j, g i j
    have hfactor := horizontalCutoff_sum_eq_tensorFactor
      S E A σ E' L hσ J Co hCo hCoF hCoOne κ hκ hκK hκs hκOne ε g hg
    exact ⟨U, s, hU, hsU, hfactor⟩


omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem exists_horizontalLift_atlas_regularization
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    letI := linearModelChartedSpace split.symm Z
    letI := isManifold_linearModelChartedSpace split.symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let H := L.horizontalLift S E A σ E' hσ
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      HasAtlasHorizontalRegularization (m := n + r) (M := Z) Li Lo H
        (fun ε z ξ ↦ TensorProduct.map
          (horizontalCutoffFactor (a := a) (a' := a') S E A E' L J ε z ξ)
          (LinearMap.id : Module.End ℂ (D z))) := by
  exact exists_horizontalLift_atlas_regularization_of_cutoffs S E A σ E' L hσ J
    (L.exists_horizontalLift_regularization S E A σ E' hσ J)

/-- One native horizontal regularization retains the actual tensor factor and
both Sobolev error estimates in the caller's fixed native models. -/
theorem exists_horizontalLift_native_regularization
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A) :
    HasHorizontalLiftNativeRegularization S E A σ E' L hσ J := by
  delta HasHorizontalLiftNativeRegularization
  classical
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro AT AT' H Li Lo
  apply HasNativeLiftInAtlas.of_atlas
  · exact exists_horizontalLift_atlas_regularization S E A σ E' L hσ J Li Lo
  · intro ε z ξ u v
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]

end PrincipalPseudodifferentialLocalization

end AtiyahSinger
