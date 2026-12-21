/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalExtension
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalCutoffOperator
public import LeanPool.AtiyahSinger.Analysis.AtlasIsometricProductApproximation
public import LeanPool.AtiyahSinger.Analysis.CompactLocalSymbolCalculus

/-!
# Controlled regularization of a complete vertical piece

Public module ID: M0210.

Choose a base plateau and a sphere output plateau in the prescribed frames
before the regularization parameter. Fixed localization and extension maps
realize the full unregularized action, its product support, and its normalized
principal-chart return. For positive parameters they give order-one PDO
cutoffs with a controlled approximation in the supplied geometric H¹-to-H⁰
operator norm.

Source: SG III.13.5--13.6. A representation of a full sphere operator also
retains its smoothing remainder.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

/-- The cutoff PDOs approximate the specified vertical realization in operator norm. -/
def HasVerticalPDOCutoff {m a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (I : A.smoothSections →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a)))
    (O : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) →ₗ[ℂ] B.smoothSections)
    (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (symbol : SymbolFunction m a b) (error : ℝ) : Prop :=
  ∃ (Q : AtlasPseudodifferentialOperator A B 1)
    (U : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a)) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)))
    (Rε : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0),
    Q.toLinearMap = O.comp (U.toLinearMap.comp I) ∧
    (∀ v z, U v z = quantize symbol v z) ∧
    (∀ w : A.smoothSections, Rε (Li.smoothToSobolev 1 w) =
      Lo.smoothToSobolev 0 (Q.toLinearMap w)) ∧ ‖Rε - R‖ ≤ error

private theorem hasVerticalPDOCutoff_of_quantization {m a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (I : A.smoothSections →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a)))
    (O : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) →ₗ[ℂ] B.smoothSections)
    (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (symbol : SymbolFunction m a b) (error : ℝ) :
    let Cutoff := 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a)) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b))
    (∃ (Q : AtlasPseudodifferentialOperator A B 1) (U : Cutoff),
      Q.toLinearMap = O.comp (U.toLinearMap.comp I) ∧ (∀ v z, U v z = quantize symbol v z)) →
    (∀ U : Cutoff, (∀ v z, quantize symbol v z = U v z) →
      ∃ Rε : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0,
        (∀ w : A.smoothSections, Rε (Li.smoothToSobolev 1 w) =
          Lo.smoothToSobolev 0 (O (U (I w)))) ∧ ‖Rε - R‖ ≤ error) →
    HasVerticalPDOCutoff Li Lo I O R symbol error := by
  intro _ ⟨Q, U, hQ, hU⟩ approximate
  obtain ⟨Rε, hRε, herror⟩ := approximate U (fun v z ↦ (hU v z).symm)
  refine ⟨Q, U, Rε, hQ, hU, ?_, herror⟩
  intro w
  have hvalue : Q.toLinearMap w = O (U (I w)) := congrArg (fun f ↦ f w) hQ
  exact (hRε w).trans (congrArg (Lo.smoothToSobolev 0) hvalue.symm)

/-- Uniform operator-norm approximation by the original positive cutoff symbols. -/
def HasVerticalPDOApproximation {m a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := m) E) (B : SmoothComplexBundleAtlas (n := m) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (I : A.smoothSections →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a)))
    (O : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) →ₗ[ℂ] B.smoothSections)
    (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (symbol : ℝ → SymbolFunction m a b) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    HasVerticalPDOCutoff Li Lo I O R (symbol ε) (K * ε)

/-- The auxiliary chart output has the prescribed support, limit and native return. -/
def HasSupportedQuantizedLimit {Source Coordinate Target : Type*} [TopologicalSpace Coordinate]
    [Zero Target] {Output : Type*} [FunLike Output Coordinate Target]
    (quantized : Source → Coordinate → Target) (support : Set Coordinate)
    (agreesWithLimit nativeReturn : Source → Output → Prop) : Prop :=
  ∀ w, ∃ v : Output, (∀ z, quantized w z = v z) ∧
    tsupport (fun z ↦ v z) ⊆ support ∧ agreesWithLimit w v ∧ nativeReturn w v

private theorem hasSupportedQuantizedLimit_of_exact_return
    {Source Coordinate Target Output : Type*} [TopologicalSpace Coordinate] [Zero Target]
    [FunLike Output Coordinate Target]
    (quantized : Source → Coordinate → Target) (support : Set Coordinate)
    (agreesWithLimit nativeReturn : Source → Output → Prop)
    (realization : ∀ w, ∃ v : Output, (∀ z, quantized w z = v z) ∧ agreesWithLimit w v)
    (reconstruction : ∀ w, ∃ v : Output, (∀ z, quantized w z = v z) ∧
      tsupport (fun z ↦ v z) ⊆ support ∧ nativeReturn w v) :
    HasSupportedQuantizedLimit quantized support agreesWithLimit nativeReturn := by
  intro w
  obtain ⟨g, hg, hRg⟩ := realization w
  obtain ⟨v, hv, hsupport, hreturn⟩ := reconstruction w
  have heq : g = v := DFunLike.ext _ _ (fun z ↦ (hg z).symm.trans (hv z))
  exact ⟨v, hv, hsupport, heq ▸ hRg, hreturn⟩

/-- The fixed-chart maps realize the supported limit and its positive cutoff PDOs. -/
def HasVerticalPieceRealization {m a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := m) E) (B : SmoothComplexBundleAtlas (n := m) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (localize : A.smoothSections → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℂ (Fin a))
    (extend : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) → ∀ z, F z)
    (original : SymbolFunction m a b) (regularization : ℝ → SymbolFunction m a b)
    (support : Set (EuclideanSpace ℝ (Fin m)))
    (nativeReturn : A.smoothSections → B.smoothSections → Prop) : Prop :=
  ∃ (I : A.smoothSections →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a)))
    (O : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) →ₗ[ℂ] B.smoothSections),
    (∀ w z, I w z = localize w z) ∧ (∀ v z, (O v).val z = extend v z) ∧
    ∃ R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0,
      HasSupportedQuantizedLimit (fun w z ↦ quantize original (I w) z) support
        (fun w v ↦ R (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (O v))
        (fun w v ↦ nativeReturn w (O v)) ∧
      HasVerticalPDOApproximation A B Li Lo I O R regularization

private structure VerticalChartMaps {m a b : ℕ} {M Source Target : Type*} {F : M → Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (localize : Source → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℂ (Fin a))
    (extend : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) → ∀ z, F z)
    (values : Target → ∀ z, F z) where
  localization : Source →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin a))
  extension : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b)) →ₗ[ℂ] Target
  localization_apply : ∀ u z, localization u z = localize u z
  extension_apply : ∀ v z, values (extension v) z = extend v z

private def fixedVerticalChartMaps {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (Din : AtlasChartCutoff A c) (Dout : AtlasChartCutoff B c) :
    VerticalChartMaps Din.localizedFunction Dout.extendedFunction
      (fun u : B.smoothSections ↦ u.val) := by
  let localization := Din.exists_localize_sobolev_of_mem_maximalAtlas hc Li 1
  let extension := Dout.exists_extend_sobolev_of_mem_maximalAtlas hc Lo 0
  exact ⟨localization.choose, extension.choose, localization.choose_spec.1, extension.choose_spec.1⟩

private theorem exists_verticalPiece_of_chartwise_operators {n m k r q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    [IsManifold (𝓡 k) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := k) E} {B : SmoothComplexBundleAtlas (n := k) F}
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (Din : AtlasChartCutoff A c) (Dout : AtlasChartCutoff B c)
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + m)))
    (i : EuclideanSpace ℂ (Fin (A.rank Din.frameIndex)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r))
    (o : EuclideanSpace ℂ (Fin q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex)))
    (α : SymbolFunction n r q) (hα : IsSymbol Set.univ 1 α) (hαK : HasCompactSupport α)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρK : HasCompactSupport ρ)
    (support : Set (EuclideanSpace ℝ (Fin k)))
    (nativeReturn : A.smoothSections → (∀ z, F z) → Prop) :
    let X := EuclideanSpace ℝ (Fin k)
    let SI := 𝓢(X, EuclideanSpace ℂ (Fin (A.rank Din.frameIndex)))
    let SO := 𝓢(X, EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex)))
    let original := isometricSymbolTransport e i o (liftedProductSymbol α ρ)
    let regularization (ε : ℝ) := isometricSymbolTransport e i o (productCutoffSymbol α ρ ε)
    (∀ (I : A.smoothSections →ₗ[ℂ] SI),
      (∀ u z, I u z = Din.localizedFunction u z) →
      ∀ w, ∃ v : SO, (∀ z, quantize original (I w) z = v z) ∧
        tsupport (fun z ↦ v z) ⊆ support ∧ nativeReturn w (Dout.extendedFunction v)) →
    (∀ (I : A.smoothSections →ₗ[ℂ] SI) (O : SO →ₗ[ℂ] B.smoothSections),
      (∀ u z, I u z = Din.localizedFunction u z) →
      (∀ v z, (O v).val z = Dout.extendedFunction v z) →
      ∀ ε, 0 < ε → ∃ (Q : AtlasPseudodifferentialOperator A B 1) (U : SI →L[ℂ] SO),
        Q.toLinearMap = O.comp (U.toLinearMap.comp I) ∧
          (∀ v z, U v z = quantize (regularization ε) v z)) →
    HasVerticalPieceRealization A B Li Lo Din.localizedFunction Dout.extendedFunction
      original regularization support (fun w u ↦ nativeReturn w u.val) := by
  dsimp only
  intro full cutoff
  let maps := fixedVerticalChartMaps hc Li Lo Din Dout
  let I := maps.localization
  let O := maps.extension
  have hI := maps.localization_apply
  have hO := maps.extension_apply
  obtain ⟨R, hR, K, hK, hbound⟩ := exists_atlas_isometricProductCutoff_sobolev_approximation
    A B c hc Din Dout I O hI hO e i o α hα hαK ρ hρ hρK Li Lo
  refine ⟨I, O, hI, hO, R, ?_, K, hK, ?_⟩
  · refine hasSupportedQuantizedLimit_of_exact_return _ _ _ _ hR ?_
    intro w
    obtain ⟨v, hv, hsupport, hreturn⟩ := full I hI w
    have hvalue := congrArg (nativeReturn w) (funext (hO v))
    exact ⟨v, hv, hsupport, hvalue.mpr hreturn⟩
  · intro ε hε hε1
    exact hasVerticalPDOCutoff_of_quantization Li Lo I O R _ _ (cutoff I O hI hO ε hε)
      (hbound ε hε hε1)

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


local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)] [∀ y, Module ℂ (F' y)]
  [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]


/-- The vertical piece has a controlled realization for the specified two plateaus. -/
def HasVerticalPieceWithFixedCutoffs
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X)
    (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (L : AtlasPseudodifferentialPiece A A' 1)
    (γ : X → ℝ) (hγ : ContDiff ℝ ∞ γ) (hcγ : HasCompactSupport γ)
    (hsγ : tsupport γ ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet)
    (hbγ : c.symm '' tsupport γ ⊆ (S.trivialization b).baseSet)
    (κ : Y → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hsκ : tsupport κ ⊆ L.chart.target ∩ L.chart.symm ⁻¹'
      (A'.chart L.output.frameIndex).baseSet) :
    letI := modelTopology V₀ E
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
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    AtlasBundlePresentation AT → AtlasBundlePresentation AT' → Prop := by
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace ef.symm Z
  let := isManifold_linearModelChartedSpace ef.symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
  dsimp only
  intro Li Lo
  change AtlasBundlePresentation AT at Li
  change AtlasBundlePresentation AT' at Lo
  exact
      let Co : BundleChartCutoff E c :=
        { C with
          cutoff := γ
          smooth_cutoff := hγ
          compact_support := hcγ
          support_subset := hsγ }
      let Ko : AtlasChartCutoff A' L.chart :=
        { L.output with
          cutoff := κ
          smooth_cutoff := hκ
          compact_support := hcκ
          support_subset := hsκ }
      let Din := associatedSphereTensorChartCutoff S E A σ hσ b c C hC L.chart L.input
      let Dout := associatedSphereTensorChartCutoff S E A' σ' hσ' b c Co hbγ L.chart Ko
      let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
      let β : SymbolFunction r (A.rank L.input.frameIndex * a)
          (A'.rank L.output.frameIndex * a) :=
        fun y η ↦ tensorIdentitySymbolMap (A.rank L.input.frameIndex)
          (A'.rank L.output.frameIndex) a (α y η)
      let p := isometricSymbolTransport (productCoordinateSwap n r)
        (tensorCoordinateSwap a (A.rank L.input.frameIndex))
        (tensorCoordinateSwap a (A'.rank L.output.frameIndex)).symm (liftedProductSymbol β γ)
      HasVerticalPieceRealization AT AT' Li Lo Din.localizedFunction Dout.extendedFunction p
        (rightProductCutoffSymbol β γ)
        (EuclideanSpace.finAddEquivProd.symm '' (tsupport C.cutoff ×ˢ tsupport L.output.cutoff))
        (fun w u ↦ ∀ x : B, x ∈ c.source → x ∈ (S.trivialization b).baseSet →
          x ∈ C.frame.baseSet → ∀ y : OrthogonalSphere r,
            let q := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
            u.val (associatedBundleMk G P (OrthogonalSphere r) q y) =
              (C.cutoff (c x) : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
                ((tensorSectionOperator (E (projection q)) A.smoothSections
                  A'.smoothSections L.toLinearMap
                  (associatedSphereTensorFiberRestriction (a := a)
                    S E A σ hσ q w)).val y))

private theorem hasVerticalPieceWithFixedCutoffs
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X) (hc : c ∈ atlas X B)
    (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (L : AtlasPseudodifferentialPiece A A' 1)
    (γ : X → ℝ) (hγ : ContDiff ℝ ∞ γ) (hcγ : HasCompactSupport γ)
    (hsγ : tsupport γ ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet)
    (hbγ : c.symm '' tsupport γ ⊆ (S.trivialization b).baseSet)
    (κ : Y → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hsκ : tsupport κ ⊆ L.chart.target ∩ L.chart.symm ⁻¹'
      (A'.chart L.output.frameIndex).baseSet)
    (hγone' : ∀ x ∈ tsupport C.cutoff, γ x = 1)
    (hκone' : ∀ y ∈ tsupport L.output.cutoff, κ y = 1)
    (hκInput : tsupport κ ⊆ L.chart.symm ⁻¹' (A.chart L.input.frameIndex).baseSet) :
    let := modelTopology V₀ E
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    let := associatedSphereChartedSpace S
    let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    let := linearModelChartedSpace ef.symm Z
    let := isManifold_linearModelChartedSpace ef.symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      HasVerticalPieceWithFixedCutoffs S E A σ A' σ' hσ hσ' b c C hC L
        γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ Li Lo := by
  unfold HasVerticalPieceWithFixedCutoffs
  classical
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace ef.symm Z
  let := isManifold_linearModelChartedSpace ef.symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  let AT : SmoothComplexBundleAtlas (n := n + r) T :=
    associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
    associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
  dsimp only
  intro Li Lo
  change AtlasBundlePresentation AT at Li
  change AtlasBundlePresentation AT' at Lo
  let Co : BundleChartCutoff E c :=
    { C with
      cutoff := γ
      smooth_cutoff := hγ
      compact_support := hcγ
      support_subset := hsγ }
  let Ko : AtlasChartCutoff A' L.chart :=
    { L.output with
      cutoff := κ
      smooth_cutoff := hκ
      compact_support := hcκ
      support_subset := hsκ }
  let CP : OpenPartialHomeomorph Z XY := associatedSphereProductChart S b c L.chart
  have hCP : CP ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S b c hc L.chart L.chart_mem_atlas
  let Din : AtlasChartCutoff AT CP :=
    associatedSphereTensorChartCutoff S E A σ hσ b c C hC L.chart L.input
  let Dout : AtlasChartCutoff AT' CP :=
    associatedSphereTensorChartCutoff S E A' σ' hσ' b c Co hbγ L.chart Ko
  let α : SymbolFunction r (A.rank L.input.frameIndex) (A'.rank L.output.frameIndex) :=
    zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
  have hα : IsSymbol Set.univ 1 α := isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1
    L.output.cutoff L.output.smooth_cutoff L.output.compact_support (Set.subset_univ _)
    L.symbol L.isSymbol
  let β : SymbolFunction r (A.rank L.input.frameIndex * a)
      (A'.rank L.output.frameIndex * a) :=
    fun y η ↦ tensorIdentitySymbolMap (A.rank L.input.frameIndex)
      (A'.rank L.output.frameIndex) a (α y η)
  have hβ : IsSymbol Set.univ 1 β := isSymbol_continuousLinearMap 1 α hα
    ((tensorIdentitySymbolMap (A.rank L.input.frameIndex)
      (A'.rank L.output.frameIndex) a).restrictScalars ℝ)
  have hαK : HasCompactSupport α :=
    hasCompactSupport_zeroExtendedSymbol Set.univ L.output.cutoff L.symbol L.output.compact_support
  have hβK : HasCompactSupport β :=
    hasCompactSupport_tensorIdentitySymbolMap a α hαK
  let support : Set XY :=
    EuclideanSpace.finAddEquivProd.symm '' (tsupport C.cutoff ×ˢ tsupport L.output.cutoff)
  let nativeReturn (w : AT.smoothSections) (u : ∀ z, T' z) : Prop :=
    ∀ x : B, x ∈ c.source → x ∈ (S.trivialization b).baseSet →
      x ∈ C.frame.baseSet → ∀ y : OrthogonalSphere r,
      let q := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
      u (associatedBundleMk G P (OrthogonalSphere r) q y) =
        (C.cutoff (c x) : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
          ((tensorSectionOperator (E (projection q)) A.smoothSections
            A'.smoothSections L.toLinearMap
            (associatedSphereTensorFiberRestriction (a := a) S E A σ hσ q w)).val y)
  simp only [id]
  refine exists_verticalPiece_of_chartwise_operators hCP Li Lo Din Dout
    (productCoordinateSwap n r) (tensorCoordinateSwap a (A.rank L.input.frameIndex))
    (tensorCoordinateSwap a (A'.rank L.output.frameIndex)).symm
    β hβ hβK γ hγ hcγ support nativeReturn ?_ ?_
  · intro I hI
    exact exists_associatedSphereTensorVerticalCutoff_extension (a := a)
      S E A σ A' σ' hσ hσ' b c C hC L
      γ hγ hcγ hsγ hbγ hγone' κ hκ hcκ hsκ hκone' γ hγ hcγ hγone' I hI
  · intro I O hI hO ε hε
    -- Opposite-frame cutoffs prove the real cross-support conditions of the same PDO.
    let Ki' : AtlasChartCutoff A' L.chart :=
      { frameIndex := L.output.frameIndex
        cutoff := L.input.cutoff
        smooth_cutoff := L.input.smooth_cutoff
        compact_support := L.input.compact_support
        support_subset := fun y hy ↦
          ⟨(L.input.support_subset hy).1, L.input_support_in_output_frame hy⟩ }
    let Ko' : AtlasChartCutoff A L.chart :=
      { frameIndex := L.input.frameIndex
        cutoff := κ
        smooth_cutoff := hκ
        compact_support := hcκ
        support_subset := fun y hy ↦ ⟨(hsκ hy).1, hκInput hy⟩ }
    have hcrossIn : tsupport Din.cutoff ⊆ CP.symm ⁻¹'
        (AT'.chart Dout.frameIndex).baseSet := by
      let oppositeCutoff :=
        associatedSphereTensorChartCutoff S E A' σ' hσ' b c C hC L.chart Ki'
      exact fun z hz ↦ (oppositeCutoff.support_subset hz).2
    have hcrossOut : tsupport Dout.cutoff ⊆ CP.symm ⁻¹'
        (AT.chart Din.frameIndex).baseSet := by
      let oppositeCutoff :=
        associatedSphereTensorChartCutoff S E A σ hσ b c Co hbγ L.chart Ko'
      exact fun z hz ↦ (oppositeCutoff.support_subset hz).2
    let cutoff := exists_associatedSphereTensorVerticalCutoffOperator (a := a)
      S E A σ A' σ' hσ hσ' b c hc C Co hC hbγ L.chart L.chart_mem_atlas L.input Ko
      α hα hαK γ hγ hcγ hcrossIn hcrossOut I O hI hO ε hε
    exact cutoff

/-- The original localized vertical piece admits a controlled fixed-cutoff approximation. -/
def HasAssociatedSphereTensorVerticalPieceRegularization
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X)
    (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (L : AtlasPseudodifferentialPiece A A' 1) : Prop :=
    letI := modelTopology V₀ E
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
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      ∃ (γ : X → ℝ) (hγ : ContDiff ℝ ∞ γ) (hcγ : HasCompactSupport γ)
        (hsγ : tsupport γ ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet)
        (hbγ : c.symm '' tsupport γ ⊆ (S.trivialization b).baseSet)
        (κ : Y → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
        (hsκ : tsupport κ ⊆ L.chart.target ∩ L.chart.symm ⁻¹'
          (A'.chart L.output.frameIndex).baseSet),
        (∀ x ∈ tsupport C.cutoff, γ x = 1) ∧
        (∀ y ∈ tsupport L.output.cutoff, κ y = 1) ∧
        (tsupport κ ⊆ L.chart.symm ⁻¹' (A.chart L.input.frameIndex).baseSet) ∧
        HasVerticalPieceWithFixedCutoffs S E A σ A' σ' hσ hσ' b c C hC L
          γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ Li Lo

/-- Fixed cutoffs give order-one PDOs and a controlled full vertical-piece limit. -/
theorem exists_associatedSphereTensorVerticalPiece_regularization
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X) (hc : c ∈ atlas X B)
    (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (L : AtlasPseudodifferentialPiece A A' 1) :
    HasAssociatedSphereTensorVerticalPieceRegularization S E A σ A' σ' hσ hσ' b c C hC L := by
  unfold HasAssociatedSphereTensorVerticalPieceRegularization
  classical
  dsimp only
  intro Li Lo
  -- Both plateaus are chosen inside the original principal and tensor-frame overlaps.
  let V := c.target ∩ c.symm ⁻¹' (C.frame.baseSet ∩ (S.trivialization b).baseSet)
  have hV : IsOpen V := c.isOpen_inter_preimage_symm
    (C.frame.open_baseSet.inter (S.trivialization b).open_baseSet)
  have hCV : tsupport C.cutoff ⊆ V := fun x hx ↦
    ⟨(C.support_subset hx).1, (C.support_subset hx).2, hC ⟨x, hx, rfl⟩⟩
  let baseCutoff := exists_compact_cutoff_one_near (tsupport C.cutoff) V C.compact_support hV hCV
  let γ := baseCutoff.choose
  have hγ := baseCutoff.choose_spec.1
  have hcγ := baseCutoff.choose_spec.2.1
  have hγV := baseCutoff.choose_spec.2.2.1
  have hγone := baseCutoff.choose_spec.2.2.2
  have hsγ : tsupport γ ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet :=
    fun x hx ↦ ⟨(hγV hx).1, (hγV hx).2.1⟩
  have hbγ : c.symm '' tsupport γ ⊆ (S.trivialization b).baseSet := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hγV hx).2.2
  have hγone' (x : X) (hx : x ∈ tsupport C.cutoff) : γ x = 1 :=
    interior_subset (s := {x : X | γ x = 1}) (hγone hx)
  let W := L.chart.target ∩ L.chart.symm ⁻¹'
    ((A'.chart L.output.frameIndex).baseSet ∩ (A.chart L.input.frameIndex).baseSet)
  have hW : IsOpen W := L.chart.isOpen_inter_preimage_symm
    ((A'.chart L.output.frameIndex).open_baseSet.inter
      (A.chart L.input.frameIndex).open_baseSet)
  have hLW : tsupport L.output.cutoff ⊆ W := fun y hy ↦
    ⟨(L.output.support_subset hy).1, (L.output.support_subset hy).2,
      L.output_support_in_input_frame hy⟩
  let fiberCutoff :=
    exists_compact_cutoff_one_near (tsupport L.output.cutoff) W L.output.compact_support hW hLW
  let κ := fiberCutoff.choose
  have hκ := fiberCutoff.choose_spec.1
  have hcκ := fiberCutoff.choose_spec.2.1
  have hκW := fiberCutoff.choose_spec.2.2.1
  have hκone := fiberCutoff.choose_spec.2.2.2
  have hsκ : tsupport κ ⊆ L.chart.target ∩ L.chart.symm ⁻¹'
      (A'.chart L.output.frameIndex).baseSet := fun y hy ↦ ⟨(hκW hy).1, (hκW hy).2.1⟩
  have hκInput : tsupport κ ⊆ L.chart.symm ⁻¹' (A.chart L.input.frameIndex).baseSet :=
    fun y hy ↦ (hκW hy).2.2
  have hκone' (y : Y) (hy : y ∈ tsupport L.output.cutoff) : κ y = 1 :=
    interior_subset (s := {y : Y | κ y = 1}) (hκone hy)
  refine ⟨γ, hγ, hcγ, hsγ, hbγ, κ, hκ, hcκ, hsκ, hγone', hκone', hκInput, ?_⟩
  exact hasVerticalPieceWithFixedCutoffs S E A σ A' σ' hσ hσ' b c hc C hC L
    γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ hγone' hκone' hκInput Li Lo

end AtiyahSinger
