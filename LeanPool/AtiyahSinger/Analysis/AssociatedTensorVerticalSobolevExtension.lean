/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalRemainderBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalResidualL2Bound
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Equivalence
public import LeanPool.AtiyahSinger.Analysis.AtlasQuantizationAsymptotics
public import LeanPool.AtiyahSinger.Analysis.CompactLocalSymbolCalculus
public import LeanPool.AtiyahSinger.Analysis.NativePresentationChartCutoff

/-!
# The full vertical operator on specified Sobolev spaces

Public module ID: M0214.

Equality of the supplied principal class with its prescribed quantization
gives an order-zero sphere residual. The quantized finite family has an
H¹-to-H⁰ extension, and that exact residual has a global L² extension in the
same associated bundle and metric models. Adding the residual after the H¹
inclusion recovers the complete vertical operator on smooth inputs.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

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
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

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
  (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
  (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
  [T2Space B]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

private theorem exists_sobolevExtension_of_bounded_residual
    {Source Target High Low Input Output : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    [NormedAddCommGroup High] [NormedSpace ℂ High] [NormedAddCommGroup Low] [NormedSpace ℂ Low]
    [NormedAddCommGroup Input] [NormedSpace ℂ Input]
    [NormedAddCommGroup Output] [NormedSpace ℂ Output] [CompleteSpace Output]
    (i : Source →ₗ[ℂ] High) (o : Target →ₗ[ℂ] Low)
    (j : Source →ₗ[ℂ] Input) (k : Target →ₗ[ℂ] Output)
    (Ji : High →L[ℂ] Input) (Φ : Low ≃L[ℂ] Output)
    (hJi : ∀ u, Ji (i u) = j u) (hΦ : ∀ v, Φ (o v) = k v)
    (hdense : DenseRange j)
    (V part residual : Source →ₗ[ℂ] Target)
    (hV : V = part + residual) (Rb : High →L[ℂ] Low)
    (hRb : ∀ u, Rb (i u) = o (part u))
    (hbound : ∃ C : ℝ, ∀ u, ‖k (residual u)‖ ≤ C * ‖j u‖) :
    ∃ R : High →L[ℂ] Low, ∀ u, R (i u) = o (V u) := by
  let f := k.comp residual
  let WR := f.extendOfNorm j
  have hWR (u : Source) : WR (j u) = k (residual u) :=
    f.extendOfNorm_eq hdense hbound u
  let rest := Φ.symm.toContinuousLinearMap.comp (WR.comp Ji)
  refine ⟨Rb + rest, fun u ↦ Φ.injective ?_⟩
  calc
    Φ ((Rb + rest) (i u)) = Φ (Rb (i u)) + Φ (rest (i u)) := map_add Φ _ _
    _ = k (part u) + k (residual u) :=
      congrArg₂ (· + ·) ((congrArg Φ (hRb u)).trans (hΦ (part u)))
        ((Φ.apply_symm_apply (WR (Ji (i u)))).trans ((congrArg WR (hJi u)).trans (hWR u)))
    _ = k (V u) := by rw [hV, LinearMap.add_apply, map_add]
    _ = Φ (o (V u)) := (hΦ (V u)).symm

/-- Bounded extension at the specified pair of atlas Sobolev presentations. -/
def HasAtlasVerticalSobolevExtensionAt {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M]
    [MeasurableSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source)
    (B : SmoothComplexBundleAtlas (n := m) Target)
    (V : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B) : Prop :=
  ∀ (l : ContinuousHermitianMetric Source) (_hl : A.IsSmoothHermitianMetric l)
    (l' : ContinuousHermitianMetric Target) (_hl' : B.IsSmoothHermitianMetric l')
    (N N' : SmoothFiniteComplexBundle (n := m) M)
    (kGlobal : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (kGlobal' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η],
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
    ∀ (e : Iso Source N.Fiber)
      (_he : IsSmoothAtlasBundleMap A (nativeSmoothComplexBundleAtlas N.Fiber)
        e.toHom.linearMap)
      (_hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) A
        e.symm.toHom.linearMap)
      (e' : Iso Target N'.Fiber)
      (_he' : IsSmoothAtlasBundleMap B (nativeSmoothComplexBundleAtlas N'.Fiber)
        e'.toHom.linearMap)
      (_hi' : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N'.Fiber) B
        e'.symm.toHom.linearMap),
      (∀ (z : M) (v w : Source z),
        kGlobal.pairing z (e.linearEquiv z v) (e.linearEquiv z w) =
          (l.toCore z).inner v w) →
      (∀ (z : M) (v w : Target z),
        kGlobal'.pairing z (e'.linearEquiv z v) (e'.linearEquiv z w) =
          (l'.toCore z).inner v w) →
      ∃ R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0,
        ∀ u : A.smoothSections,
          R (Li.smoothToSobolev 1 u) = Lo.smoothToSobolev 0 (V u)

/-- The whole vertical map has a bounded extension in the prescribed native metric models. -/
def HasAtlasVerticalSobolevExtension {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M]
    [MeasurableSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source)
    (B : SmoothComplexBundleAtlas (n := m) Target)
    (V : A.smoothSections →ₗ[ℂ] B.smoothSections) : Prop :=
  ∀ (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B),
    HasAtlasVerticalSobolevExtensionAt A B V Li Lo

private theorem HasNativeAtlasL2Estimate.sum_bound {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source)
    (B : SmoothComplexBundleAtlas (n := m) Target)
    {Index : Type*} [Fintype Index] (W : Index → A.smoothSections →ₗ[ℂ] B.smoothSections)
    (l : ContinuousHermitianMetric Source) (l' : ContinuousHermitianMetric Target)
    (h : HasNativeAtlasL2Estimate A B l l' (fun i o ↦
      ∃ C : Index → ℝ, (∀ j, 0 ≤ C j) ∧
        (∀ j w, ‖o (W j w)‖ ≤ C j * ‖i w‖) ∧
        ∀ w, ‖o (∑ j, W j w)‖ ≤ (∑ j, C j) * ‖i w‖)) :
    HasNativeAtlasL2Estimate A B l l' (fun i o ↦
      ∃ C : ℝ, ∀ w, ‖o ((∑ j, W j) w)‖ ≤ C * ‖i w‖) := by
  classical
  intro N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair' _ _ _ _
  have estimates := h N N' kGlobal kGlobal' η e he hi e' he' hi' hpair hpair'
  refine ⟨∑ j, estimates.choose j, ?_⟩
  intro w
  simpa only [LinearMap.sum_apply] using estimates.choose_spec.2.2 w

private theorem HasAtlasVerticalSobolevExtensionAt.of_residual {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source)
    (B : SmoothComplexBundleAtlas (n := m) Target)
    (V part residual : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (Rb : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (hWV : V = part + residual)
    (hRb : ∀ u, Rb (Li.smoothToSobolev 1 u) = Lo.smoothToSobolev 0 (part u))
    (bound : ∀ (l : ContinuousHermitianMetric Source) (_hl : A.IsSmoothHermitianMetric l)
      (l' : ContinuousHermitianMetric Target) (_hl' : B.IsSmoothHermitianMetric l'),
      HasNativeAtlasL2Estimate A B l l' (fun i o ↦
        ∃ C : ℝ, ∀ w : A.smoothSections, ‖o (residual w)‖ ≤ C * ‖i w‖)) :
    HasAtlasVerticalSobolevExtensionAt A B V Li Lo := by
  classical
  delta HasAtlasVerticalSobolevExtensionAt
  intro l hl l' hl' N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair'
  let sectionEquiv :=
    (atlasSmoothSectionEquiv A (nativeSmoothComplexBundleAtlas N.Fiber) e he hi).trans
      (nativeSmoothSectionLinearEquiv N.Fiber)
  let sectionEquiv' :=
    (atlasSmoothSectionEquiv B (nativeSmoothComplexBundleAtlas N'.Fiber)
      e' he' hi').trans (nativeSmoothSectionLinearEquiv N'.Fiber)
  let inclusion := (kGlobal.smoothToL2 η).comp sectionEquiv.toLinearMap
  let inclusion' := (kGlobal'.smoothToL2 η).comp sectionEquiv'.toLinearMap
  have hbound := bound l hl l' hl' N N' kGlobal kGlobal' η
    e he hi e' he' hi' hpair hpair'
  have hΦiData := A.exists_sobolevZero_equiv_nativeL2 Li l hl N kGlobal η e he hi hpair
  let Φi := hΦiData.choose
  have hJi := hΦiData.choose_spec.2.2
  have hΦoData := B.exists_sobolevZero_equiv_nativeL2
    Lo l' hl' N' kGlobal' η e' he' hi' hpair'
  let Φo := hΦoData.choose
  have hΦo := hΦoData.choose_spec.1
  have hdense : DenseRange inclusion := by
    apply (kGlobal.denseRange_smoothToL2 η).mono
    rintro _ ⟨u, rfl⟩
    exact ⟨sectionEquiv.symm u,
      congrArg (kGlobal.smoothToL2 η) (sectionEquiv.apply_symm_apply u)⟩
  let Ji := Φi.toContinuousLinearMap.comp (Li.sobolevInclusion 1 0 (by norm_num))
  exact exists_sobolevExtension_of_bounded_residual
    (Li.smoothToSobolev 1) (Lo.smoothToSobolev 0) inclusion inclusion' Ji
    Φo hJi hΦo hdense V part residual hWV Rb hRb hbound

private theorem HasVerticalGlobalFamilyRealization.sobolevExtension {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    {rankIn rankOut : Inner → ℕ}
    {localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j))}
    {extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z}
    {original : ∀ (_k : Outer) j, SymbolFunction m (rankIn j) (rankOut j)}
    {symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j)}
    {support : Outer → Inner → Set (EuclideanSpace ℝ (Fin m))}
    {value : Outer → Inner → A.smoothSections → B.smoothSections → Prop}
    {V : A.smoothSections →ₗ[ℂ] B.smoothSections}
    {residualSupport residualValue : Outer → A.smoothSections → B.smoothSections → Prop}
    (data : HasVerticalGlobalFamilyRealization Li Lo rankIn rankOut localize extend original
      symbol support value V residualSupport residualValue)
    (bound : ∀ (W : Outer → A.smoothSections →ₗ[ℂ] B.smoothSections),
      (∀ k w, residualSupport k w (W k w)) → (∀ k w, residualValue k w (W k w)) →
      ∀ (l : ContinuousHermitianMetric Source) (_hl : A.IsSmoothHermitianMetric l)
        (l' : ContinuousHermitianMetric Target) (_hl' : B.IsSmoothHermitianMetric l'),
        HasNativeAtlasL2Estimate A B l l' (fun i o ↦
          ∃ C : Outer → ℝ, (∀ j, 0 ≤ C j) ∧
            (∀ j w, ‖o (W j w)‖ ≤ C j * ‖i w‖) ∧
            ∀ w, ‖o (∑ j, W j w)‖ ≤ (∑ j, C j) * ‖i w‖)) :
    HasAtlasVerticalSobolevExtensionAt A B V Li Lo := by
  obtain ⟨I, O, hI, hO, Tj, Rb, hTj, hRb, W, hWV, hWs, hWr, hreg⟩ := data
  exact HasAtlasVerticalSobolevExtensionAt.of_residual A B V (∑ k, ∑ j, Tj k j) (∑ j, W j)
    Li Lo Rb hWV (fun u ↦ by simpa only [LinearMap.sum_apply] using hRb u)
    (fun l hl l' hl' ↦ HasNativeAtlasL2Estimate.sum_bound A B W l l' (bound W hWs hWr l hl l' hl'))

private theorem exists_quantizationResidual_sobolevZero
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source)
    (B : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (Q : AtlasPseudodifferentialOperator A B 1) (q : atlasGlobalSymbolSpace A B 1)
    (hq : Q.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 q)
    (Rq : AtlasQuantizationPresentation A B) :
    let pieces := fun j ↦ (Rq.patch j).toPiece q
    ∃ Rres : Li.SobolevSpace 0 →L[ℂ] Lo.SobolevSpace 0,
      ∀ u, Rres (Li.smoothToSobolev 0 u) =
        Lo.smoothToSobolev 0 ((Q.toLinearMap - ∑ j, (pieces j).toLinearMap) u) := by
  have horder : IsAtlasPseudodifferentialOperator A B 0
      (Q.toLinearMap - (Rq.quantize q).toLinearMap) := by
    have hp : Q.principalSymbol = (Rq.quantize q).principalSymbol :=
      hq.trans (Rq.principalSymbol_quantize q).symm
    simpa only [sub_self] using
      (AtlasPseudodifferentialOperator.principalSymbol_eq_iff A B Q (Rq.quantize q)).mp hp
  let Qres : AtlasPseudodifferentialOperator A B 0 :=
    ⟨Q.toLinearMap - (Rq.quantize q).toLinearMap, horder⟩
  intro pieces
  have hR : ∃ R : Li.SobolevSpace 0 →L[ℂ] Lo.SobolevSpace (0 - 0),
      ∀ u : A.smoothSections, R (Li.smoothToSobolev 0 u) =
        Lo.smoothToSobolev (0 - 0) ((Q.toLinearMap - ∑ j, (pieces j).toLinearMap) u) :=
    (Qres.existsUnique_sobolevExtension Li Lo 0).exists
  exact Eq.mp (congrArg (fun t : ℝ ↦
    ∃ R : Li.SobolevSpace 0 →L[ℂ] Lo.SobolevSpace t,
      ∀ u : A.smoothSections, R (Li.smoothToSobolev 0 u) =
        Lo.smoothToSobolev t ((Q.toLinearMap - ∑ j, (pieces j).toLinearMap) u))
    (sub_self (0 : ℝ))) hR

/-- The original vertical operator on each pair of chosen atlas Sobolev domains. -/
def HasAssociatedSphereTensorVerticalSobolevExtension : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (q : atlasGlobalSymbolSpace A A' 1)
      (_hq : Q.principalSymbol = atlasGlobalPrincipalSymbolClass A A' 1 q)
      (_Rq : AtlasQuantizationPresentation A A'),
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI : TopologicalSpace (TotalSpace Unit T) :=
        tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
      letI : TopologicalSpace (TotalSpace Unit T') :=
        tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI (x : B) : FiniteDimensional ℂ (E x) :=
        VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      let V := associatedSphereTensorVerticalOperator (a := a)
        S E A σ hA A' σ' hA' Q hQ
      HasAtlasVerticalSobolevExtension AT AT' V

include k k' in
/-- The whole original vertical operator extends on the two specified atlas Sobolev domains. -/
theorem exists_associatedSphereTensorVertical_sobolevExtension
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    HasAssociatedSphereTensorVerticalSobolevExtension (a := a) S E F F' σ σ' hσ hσ' := by
  delta HasAssociatedSphereTensorVerticalSobolevExtension
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ q hq Rq
  let pieces := fun j ↦ (Rq.patch j).toPiece q
  have residualData := exists_quantizationResidual_sobolevZero A A'
    L.toAtlasBundlePresentation L'.toAtlasBundlePresentation Q q hq Rq
  let Rres := residualData.choose
  have hRres := residualData.choose_spec
  have hboundBase := exists_associatedSphereTensorFiberwise_global_l2_bound (a := a)
    S E F F' σ σ' hσ hσ' k k' ν L L' J b hJ
      (fun _ ↦ Q.toLinearMap - ∑ j, (pieces j).toLinearMap)
  have hactual := hboundBase (fun _ ↦ Rres) (fun _ ↦ hRres)
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' V
  delta HasAtlasVerticalSobolevExtension
  intro Li Lo
  have hreg := exists_associatedSphereTensorVerticalGlobalFamily_regularization
    (a := a) S E A σ A' σ' hA hA' Q hQ Rq.size pieces J b hJ Li Lo
  have localData := hreg.choose_spec.2.2.2
  refine HasVerticalGlobalFamilyRealization.sobolevExtension (m := n + r) (M := Z)
    (Outer := Fin J.size) (Inner := Fin Rq.size) (Source := T) (Target := T')
    (A := AT) (B := AT') Li Lo localData ?_
  intro W hWzero hWreturn l hl l' hl'
  exact hactual W hWzero hWreturn Li Lo l hl l' hl'

end AtiyahSinger
