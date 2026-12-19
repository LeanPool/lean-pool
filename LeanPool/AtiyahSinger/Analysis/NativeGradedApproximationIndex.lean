/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasGradedCompactApproximationIndex
public import LeanPool.AtiyahSinger.Analysis.NativeGradedPairedLimit

/-!
# The native graded index from four paired corner approximations

Public module ID: M0809.

The original atlas Sobolev realizations, native sum coordinates and four paired
corner limits are fixed. Their signed residuals and literal residual adjoints
correct the same native forward and reverse families. The completed graded
matrices use those same eight corners and four domain inclusions.

The graph estimates and cross-pairing identities compare these limits with the
specified closed operators. Their graph closures, formal adjunction, closed
ranges and finite kernels are hypotheses. Both native families are eventually
Fredholm, and their eventual index sum is assumed to vanish. Under these
conditions, the forward index eventually equals the difference of the two
specified kernel dimensions, with every native coordinate and sign retained.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Filter
open scoped Manifold ContDiff Topology

/-- The native sum and the product of the original coordinate inclusions agree. -/
def HasNativeSumCoordinates {A B A' B' S T N D W : Type*}
    (left : A → S) (right : B → T) (combine : S × T → N)
    (includeNative : N → D) (nativeCoordinates : D → W)
    (includeLeft : A → A') (includeRight : B → B') (coordinates : A' × B' → W) : Prop :=
  ∀ a b, nativeCoordinates (includeNative (combine (left a, right b))) =
    coordinates (includeLeft a, includeRight b)

/-- The specified graph closures and the resulting index relation. -/
def HasNativeGraphIndexOutcome
    {Even Odd EvenDomain OddDomain EvenSmooth OddSmooth : Type*}
    [NormedAddCommGroup Even] [InnerProductSpace ℂ Even]
    [NormedAddCommGroup Odd] [InnerProductSpace ℂ Odd]
    [NormedAddCommGroup EvenDomain] [NormedSpace ℂ EvenDomain]
    [NormedAddCommGroup OddDomain] [NormedSpace ℂ OddDomain]
    [AddCommGroup EvenSmooth] [Module ℂ EvenSmooth]
    [AddCommGroup OddSmooth] [Module ℂ OddSmooth]
    (T : ℕ → EvenDomain →L[ℂ] Odd) (S : ℕ → OddDomain →L[ℂ] Even)
    (iEven : EvenSmooth →ₗ[ℂ] Even) (iOdd : OddSmooth →ₗ[ℂ] Odd)
    (dSmooth : EvenSmooth →ₗ[ℂ] Odd) (aSmooth : OddSmooth →ₗ[ℂ] Even)
    (finish : (ℕ → Prop) → Prop) : Prop :=
  ∀ (D : Even →ₗ.[ℂ] Odd) (Da : Odd →ₗ.[ℂ] Even),
    D.IsClosed → Da.IsClosed →
    D.graph = (iEven.prod dSmooth).range.topologicalClosure →
    Da.graph = (iOdd.prod aSmooth).range.topologicalClosure →
    D.IsFormalAdjoint Da →
    IsClosed (D.toFun.range : Set Odd) → IsClosed (Da.toFun.range : Set Even) →
    FiniteDimensional ℂ D.ker → FiniteDimensional ℂ Da.ker →
    (∀ᶠ m in atTop, (T m).IsFredholm ∧ (S m).IsFredholm) →
    (∀ᶠ m in atTop, (T m).index + (S m).index = 0) →
    finish fun m ↦ (T m).index = (Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker

/-- The index limit for the specified two families and their original graph closures. -/
def HasNativeGraphIndexLimit
    {Even Odd EvenDomain OddDomain EvenSmooth OddSmooth : Type*}
    [NormedAddCommGroup Even] [InnerProductSpace ℂ Even]
    [NormedAddCommGroup Odd] [InnerProductSpace ℂ Odd]
    [NormedAddCommGroup EvenDomain] [NormedSpace ℂ EvenDomain]
    [NormedAddCommGroup OddDomain] [NormedSpace ℂ OddDomain]
    [AddCommGroup EvenSmooth] [Module ℂ EvenSmooth]
    [AddCommGroup OddSmooth] [Module ℂ OddSmooth]
    (T : ℕ → EvenDomain →L[ℂ] Odd) (S : ℕ → OddDomain →L[ℂ] Even)
    (iEven : EvenSmooth →ₗ[ℂ] Even) (iOdd : OddSmooth →ₗ[ℂ] Odd)
    (dSmooth : EvenSmooth →ₗ[ℂ] Odd) (aSmooth : OddSmooth →ₗ[ℂ] Even) : Prop :=
  HasNativeGraphIndexOutcome T S iEven iOdd dSmooth aSmooth (fun P ↦ ∀ᶠ m in atTop, P m)

/-- The graph index limit in paired Hilbert and Sobolev coordinates. -/
abbrev HasPairedNativeGraphIndexLimit
    {E₀ E₁ O₀ O₁ ED₀ ED₁ OD₀ OD₁ ES₀ ES₁ OS₀ OS₁ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup O₀] [InnerProductSpace ℂ O₀]
    [NormedAddCommGroup O₁] [InnerProductSpace ℂ O₁]
    [NormedAddCommGroup ED₀] [NormedSpace ℂ ED₀]
    [NormedAddCommGroup ED₁] [NormedSpace ℂ ED₁]
    [NormedAddCommGroup OD₀] [NormedSpace ℂ OD₀]
    [NormedAddCommGroup OD₁] [NormedSpace ℂ OD₁]
    [AddCommGroup ES₀] [Module ℂ ES₀] [AddCommGroup ES₁] [Module ℂ ES₁]
    [AddCommGroup OS₀] [Module ℂ OS₀] [AddCommGroup OS₁] [Module ℂ OS₁] :=
  HasNativeGraphIndexLimit (Even := WithLp 2 (E₀ × E₁)) (Odd := WithLp 2 (O₀ × O₁))
    (EvenDomain := WithLp 2 (ED₀ × ED₁)) (OddDomain := WithLp 2 (OD₀ × OD₁))
    (EvenSmooth := ES₀ × ES₁) (OddSmooth := OS₀ × OS₁)
/-- The graph relation in paired Hilbert and Sobolev coordinates. -/
abbrev HasPairedNativeGraphIndexOutcome
    {E₀ E₁ O₀ O₁ ED₀ ED₁ OD₀ OD₁ ES₀ ES₁ OS₀ OS₁ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup O₀] [InnerProductSpace ℂ O₀]
    [NormedAddCommGroup O₁] [InnerProductSpace ℂ O₁]
    [NormedAddCommGroup ED₀] [NormedSpace ℂ ED₀]
    [NormedAddCommGroup ED₁] [NormedSpace ℂ ED₁]
    [NormedAddCommGroup OD₀] [NormedSpace ℂ OD₀]
    [NormedAddCommGroup OD₁] [NormedSpace ℂ OD₁]
    [AddCommGroup ES₀] [Module ℂ ES₀] [AddCommGroup ES₁] [Module ℂ ES₁]
    [AddCommGroup OS₀] [Module ℂ OS₀] [AddCommGroup OS₁] [Module ℂ OS₁] :=
  HasNativeGraphIndexOutcome (Even := WithLp 2 (E₀ × E₁)) (Odd := WithLp 2 (O₀ × O₁))
    (EvenDomain := WithLp 2 (ED₀ × ED₁)) (OddDomain := WithLp 2 (OD₀ × OD₁))
    (EvenSmooth := ES₀ × ES₁) (OddSmooth := OS₀ × OS₁)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {E₀₀ : M → Type*} [∀ x, AddCommGroup (E₀₀ x)] [∀ x, Module ℂ (E₀₀ x)]
  [TopologicalSpace (TotalSpace Unit E₀₀)]
  {X₀₀ : Type*} [NormedAddCommGroup X₀₀] [InnerProductSpace ℂ X₀₀]
  [CompleteSpace X₀₀]
  {E₁₀ : M → Type*} [∀ x, AddCommGroup (E₁₀ x)] [∀ x, Module ℂ (E₁₀ x)]
  [TopologicalSpace (TotalSpace Unit E₁₀)]
  {X₁₀ : Type*} [NormedAddCommGroup X₁₀] [InnerProductSpace ℂ X₁₀]
  [CompleteSpace X₁₀]
  {E₀₁ : M → Type*} [∀ x, AddCommGroup (E₀₁ x)] [∀ x, Module ℂ (E₀₁ x)]
  [TopologicalSpace (TotalSpace Unit E₀₁)]
  {X₀₁ : Type*} [NormedAddCommGroup X₀₁] [InnerProductSpace ℂ X₀₁]
  [CompleteSpace X₀₁]
  {E₁₁ : M → Type*} [∀ x, AddCommGroup (E₁₁ x)] [∀ x, Module ℂ (E₁₁ x)]
  [TopologicalSpace (TotalSpace Unit E₁₁)]
  {X₁₁ : Type*} [NormedAddCommGroup X₁₁] [InnerProductSpace ℂ X₁₁]
  [CompleteSpace X₁₁]

variable {S₀₀ S₁₀ S₀₁ S₁₁ Nplus Nminus : Type*}
  [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
  [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
  [AddCommGroup Nplus] [Module ℂ Nplus] [AddCommGroup Nminus] [Module ℂ Nminus]
  {Dplus Dminus Xplus Xminus : Type*}
  [NormedAddCommGroup Dplus] [NormedSpace ℂ Dplus]
  [NormedAddCommGroup Dminus] [NormedSpace ℂ Dminus]
  [NormedAddCommGroup Xplus] [NormedSpace ℂ Xplus]
  [NormedAddCommGroup Xminus] [NormedSpace ℂ Xminus]

variable
  (A₀₀ : SmoothComplexBundleAtlas (n := n) E₀₀) (L₀₀ : AtlasBundlePresentation A₀₀)
  (i₀₀ : A₀₀.smoothSections →ₗ[ℂ] X₀₀)
  (Φ₀₀ : L₀₀.SobolevSpace 0 ≃L[ℂ] X₀₀)
  (hΦ₀₀ : AtlasL2Comparison L₀₀ Φ₀₀ i₀₀)

variable
  (A₁₀ : SmoothComplexBundleAtlas (n := n) E₁₀) (L₁₀ : AtlasBundlePresentation A₁₀)
  (i₁₀ : A₁₀.smoothSections →ₗ[ℂ] X₁₀)
  (Φ₁₀ : L₁₀.SobolevSpace 0 ≃L[ℂ] X₁₀)
  (hΦ₁₀ : AtlasL2Comparison L₁₀ Φ₁₀ i₁₀)

variable
  (A₀₁ : SmoothComplexBundleAtlas (n := n) E₀₁) (L₀₁ : AtlasBundlePresentation A₀₁)
  (i₀₁ : A₀₁.smoothSections →ₗ[ℂ] X₀₁)
  (Φ₀₁ : L₀₁.SobolevSpace 0 ≃L[ℂ] X₀₁)
  (hΦ₀₁ : AtlasL2Comparison L₀₁ Φ₀₁ i₀₁)

variable
  (A₁₁ : SmoothComplexBundleAtlas (n := n) E₁₁) (L₁₁ : AtlasBundlePresentation A₁₁)
  (i₁₁ : A₁₁.smoothSections →ₗ[ℂ] X₁₁)
  (Φ₁₁ : L₁₁.SobolevSpace 0 ≃L[ℂ] X₁₁)
  (hΦ₁₁ : AtlasL2Comparison L₁₁ Φ₁₁ i₁₁)

variable
  (H₀ : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
  (H₀s : AtlasFirstOrderBlock L₀₀ L₁₀)
  (hH₀s : AtlasFirstOrderBlock.extends H₀s H₀)

variable
  (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
  (V₀s : AtlasFirstOrderBlock L₀₀ L₀₁)
  (hV₀s : AtlasFirstOrderBlock.extends V₀s V₀)

variable
  (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
  (V₁as : AtlasFirstOrderBlock L₁₁ L₁₀)
  (hV₁as : AtlasFirstOrderBlock.extends V₁as V₁a)

variable
  (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
  (H₁as : AtlasFirstOrderBlock L₁₁ L₀₁)
  (hH₁as : AtlasFirstOrderBlock.extends H₁as H₁a)

variable
  (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
  (H₀as : AtlasFirstOrderBlock L₁₀ L₀₀)
  (hH₀as : AtlasFirstOrderBlock.extends H₀as H₀a)

variable
  (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
  (V₁s : AtlasFirstOrderBlock L₁₀ L₁₁)
  (hV₁s : AtlasFirstOrderBlock.extends V₁s V₁)

variable
  (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
  (V₀as : AtlasFirstOrderBlock L₀₁ L₀₀)
  (hV₀as : AtlasFirstOrderBlock.extends V₀as V₀a)

variable
  (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
  (H₁s : AtlasFirstOrderBlock L₀₁ L₁₁)
  (hH₁s : AtlasFirstOrderBlock.extends H₁s H₁)

variable
  (C₀₀ : ℝ) (hC₀₀ : 0 ≤ C₀₀)
  (hbound₀₀ : HasAtlasSobolevBound L₀₀ C₀₀ (fun u ↦ (‖i₀₀ u‖ + ‖i₁₀ (H₀ u)‖ + ‖i₀₁ (V₀ u)‖)))

variable
  (C₁₁ : ℝ) (hC₁₁ : 0 ≤ C₁₁)
  (hbound₁₁ : HasAtlasSobolevBound L₁₁ C₁₁ (fun u ↦ (‖i₁₁ u‖ + ‖i₁₀ (V₁a u)‖ + ‖i₀₁ (H₁a u)‖)))

variable
  (C₁₀ : ℝ) (hC₁₀ : 0 ≤ C₁₀)
  (hbound₁₀ : HasAtlasSobolevBound L₁₀ C₁₀ (fun u ↦ (‖i₁₀ u‖ + ‖i₀₀ (H₀a u)‖ + ‖i₁₁ (V₁ u)‖)))

variable
  (C₀₁ : ℝ) (hC₀₁ : 0 ≤ C₀₁)
  (hbound₀₁ : HasAtlasSobolevBound L₀₁ C₀₁ (fun u ↦ (‖i₀₁ u‖ + ‖i₀₀ (V₀a u)‖ + ‖i₁₁ (H₁ u)‖)))

variable
  (hcross : ∀ s t, inner ℂ (i₁₀ (H₀ s)) (i₁₀ (V₁a t)) =
    inner ℂ (i₀₁ (V₀ s)) (i₀₁ (H₁a t)))
  (hcrossa : ∀ s t, inner ℂ (i₀₀ (H₀a s)) (i₀₀ (V₀a t)) =
    inner ℂ (i₁₁ (V₁ s)) (i₁₁ (H₁ t)))

variable (s₀₀ : A₀₀.smoothSections ≃ₗ[ℂ] S₀₀) (s₁₀ : A₁₀.smoothSections ≃ₗ[ℂ] S₁₀)
  (s₀₁ : A₀₁.smoothSections ≃ₗ[ℂ] S₀₁) (s₁₁ : A₁₁.smoothSections ≃ₗ[ℂ] S₁₁)
  (out₀₀ : S₀₀ →ₗ[ℂ] X₀₀) (out₁₀ : S₁₀ →ₗ[ℂ] X₁₀)
  (out₀₁ : S₀₁ →ₗ[ℂ] X₀₁) (out₁₁ : S₁₁ →ₗ[ℂ] X₁₁)

variable (sumPlus : (S₀₀ × S₁₁) →ₗ[ℂ] Nplus) (sumMinus : (S₁₀ × S₀₁) →ₗ[ℂ] Nminus)
  (nativePlusOne : Nplus →ₗ[ℂ] Dplus) (nativeMinusOne : Nminus →ₗ[ℂ] Dminus)
  (nativePlusZero : Nplus →ₗ[ℂ] Xplus) (nativeMinusZero : Nminus →ₗ[ℂ] Xminus)

variable (phiPlus : Dplus ≃L[ℂ] WithLp 2 (L₀₀.SobolevSpace 1 × L₁₁.SobolevSpace 1))
  (phiMinus : Dminus ≃L[ℂ] WithLp 2 (L₁₀.SobolevSpace 1 × L₀₁.SobolevSpace 1))
  (psiPlus : Xplus ≃L[ℂ] WithLp 2 (X₀₀ × X₁₁))
  (psiMinus : Xminus ≃L[ℂ] WithLp 2 (X₁₀ × X₀₁))

variable (K : ℕ → Nplus →ₗ[ℂ] Nminus) (Ka : ℕ → Nminus →ₗ[ℂ] Nplus)
  (R : ℕ → Dplus →L[ℂ] Xminus) (Ra : ℕ → Dminus →L[ℂ] Xplus)

/-- The forward approximation in the specified graded coordinates. -/
def nativeForwardCoordinates (m : ℕ) :
    WithLp 2 (L₀₀.SobolevSpace 1 × L₁₁.SobolevSpace 1) →L[ℂ] WithLp 2 (X₁₀ × X₀₁) :=
  psiMinus.toContinuousLinearMap.comp ((R m).comp phiPlus.symm.toContinuousLinearMap)

/-- The reverse approximation in the specified graded coordinates. -/
def nativeReverseCoordinates (m : ℕ) :
    WithLp 2 (L₁₀.SobolevSpace 1 × L₀₁.SobolevSpace 1) →L[ℂ] WithLp 2 (X₀₀ × X₁₁) :=
  psiPlus.toContinuousLinearMap.comp ((Ra m).comp phiMinus.symm.toContinuousLinearMap)

variable (qH₀ : ℕ → S₀₀ →ₗ[ℂ] S₁₀) (qH₀a : ℕ → S₁₀ →ₗ[ℂ] S₀₀)
  (qH₁ : ℕ → S₀₁ →ₗ[ℂ] S₁₁) (qH₁a : ℕ → S₁₁ →ₗ[ℂ] S₀₁)
  (qV₀ : ℕ → S₀₀ →ₗ[ℂ] S₀₁) (qV₀a : ℕ → S₀₁ →ₗ[ℂ] S₀₀)
  (qV₁ : ℕ → S₁₀ →ₗ[ℂ] S₁₁) (qV₁a : ℕ → S₁₁ →ₗ[ℂ] S₁₀)

variable (W₀ : X₀₀ →L[ℂ] X₀₁) (W₁ : X₁₀ →L[ℂ] X₁₁)

variable (hH₀ : HasNativeCornerLimit (L₀₀.smoothToSobolev 1) (L₁₀.smoothToSobolev 1)
    s₀₀ s₁₀ out₀₀ out₁₀ qH₀ qH₀a (0 : X₀₀ →L[ℂ] X₁₀)
    (atlasFirstOrderInclusion L₀₀ Φ₀₀) (atlasFirstOrderInclusion L₁₀ Φ₁₀)
    (H₀s.toHilbert Φ₁₀) (H₀as.toHilbert Φ₀₀))

variable (hH₁ : HasNativeCornerLimit (L₀₁.smoothToSobolev 1) (L₁₁.smoothToSobolev 1)
    s₀₁ s₁₁ out₀₁ out₁₁ qH₁ qH₁a (0 : X₀₁ →L[ℂ] X₁₁)
    (atlasFirstOrderInclusion L₀₁ Φ₀₁) (atlasFirstOrderInclusion L₁₁ Φ₁₁)
    (H₁s.toHilbert Φ₁₁) (H₁as.toHilbert Φ₀₁))

variable (hV₀ : HasNativeCornerLimit (L₀₀.smoothToSobolev 1) (L₀₁.smoothToSobolev 1)
    s₀₀ s₀₁ out₀₀ out₀₁ qV₀ qV₀a W₀
    (atlasFirstOrderInclusion L₀₀ Φ₀₀) (atlasFirstOrderInclusion L₀₁ Φ₀₁)
    (V₀s.toHilbert Φ₀₁) (V₀as.toHilbert Φ₀₀))

variable (hV₁ : HasNativeCornerLimit (L₁₀.smoothToSobolev 1) (L₁₁.smoothToSobolev 1)
    s₁₀ s₁₁ out₁₀ out₁₁ qV₁ qV₁a W₁
    (atlasFirstOrderInclusion L₁₀ Φ₁₀) (atlasFirstOrderInclusion L₁₁ Φ₁₁)
    (V₁s.toHilbert Φ₁₁) (V₁as.toHilbert Φ₁₀))

variable
  (hPhiPlus : ∀ (u : A₀₀.smoothSections) (v : A₁₁.smoothSections),
    phiPlus (nativePlusOne (sumPlus (s₀₀ u, s₁₁ v))) =
      WithLp.toLp 2 (L₀₀.smoothToSobolev 1 u, L₁₁.smoothToSobolev 1 v))

variable
  (hPhiMinus : ∀ (u : A₁₀.smoothSections) (v : A₀₁.smoothSections),
    phiMinus (nativeMinusOne (sumMinus (s₁₀ u, s₀₁ v))) =
      WithLp.toLp 2 (L₁₀.smoothToSobolev 1 u, L₀₁.smoothToSobolev 1 v))

variable
  (hPsiPlus : HasNativeSumCoordinates s₀₀ s₁₁ sumPlus nativePlusZero psiPlus
    (fun u ↦ out₀₀ (s₀₀ u)) (fun v ↦ out₁₁ (s₁₁ v))
    (WithLp.prodContinuousLinearEquiv 2 ℂ X₀₀ X₁₁).symm)

variable
  (hPsiMinus : HasNativeSumCoordinates s₁₀ s₀₁ sumMinus nativeMinusZero psiMinus
    (fun u ↦ out₁₀ (s₁₀ u)) (fun v ↦ out₀₁ (s₀₁ v))
    (WithLp.prodContinuousLinearEquiv 2 ℂ X₁₀ X₀₁).symm)

omit [CompactSpace M] in
/-- The specified coordinate comparison, graph closures and resulting index relation. -/
def NativeGradedApproximationIndexOutcome (finish : (ℕ → Prop) → Prop) : Prop :=
  let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ X₀₀ X₁₁
  let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ X₁₀ X₀₁
  let graphLimit := @HasPairedNativeGraphIndexOutcome X₀₀ X₁₁ X₁₀ X₀₁
    (L₀₀.SobolevSpace 1) (L₁₁.SobolevSpace 1) (L₁₀.SobolevSpace 1) (L₀₁.SobolevSpace 1)
    A₀₀.smoothSections A₁₁.smoothSections A₁₀.smoothSections A₀₁.smoothSections
    _ _ _ _ _ _ _ _
    (L₀₀.sobolevNormedAddCommGroup 1) (L₀₀.sobolevNormedSpace 1)
    (L₁₁.sobolevNormedAddCommGroup 1) (L₁₁.sobolevNormedSpace 1)
    (L₁₀.sobolevNormedAddCommGroup 1) (L₁₀.sobolevNormedSpace 1)
    (L₀₁.sobolevNormedAddCommGroup 1) (L₀₁.sobolevNormedSpace 1)
    _ _ _ _ _ _ _ _
  (∀ m s, R m (nativePlusOne s) = nativeMinusZero (K m s)) →
  (∀ m s, Ra m (nativeMinusOne s) = nativePlusZero (Ka m s)) →
  (∀ m a b, K m (sumPlus (a, b)) =
    sumMinus (qH₀ m a - qV₁a m b, qV₀ m a + qH₁a m b)) →
  (∀ m a b, Ka m (sumMinus (a, b)) =
    sumPlus (qH₀a m a + qV₀a m b, -qV₁ m a + qH₁ m b)) →
  let iEven := cEven.symm.toLinearMap.comp (i₀₀.prodMap i₁₁)
  let iOdd := cOdd.symm.toLinearMap.comp (i₁₀.prodMap i₀₁)
  let dSmooth := cOdd.symm.toLinearMap.comp
    (((i₁₀.comp H₀).coprod (-(i₁₀.comp V₁a))).prod
      ((i₀₁.comp V₀).coprod (i₀₁.comp H₁a)))
  let aSmooth := cEven.symm.toLinearMap.comp
    (((i₀₀.comp H₀a).coprod (i₀₀.comp V₀a)).prod
      ((-(i₁₁.comp V₁)).coprod (i₁₁.comp H₁)))
  let T := nativeForwardCoordinates (A₀₀ := A₀₀) (L₀₀ := L₀₀) (A₁₁ := A₁₁) (L₁₁ := L₁₁)
    (phiPlus := phiPlus) (psiMinus := psiMinus) (R := R)
  let S := nativeReverseCoordinates (A₁₀ := A₁₀) (L₁₀ := L₁₀) (A₀₁ := A₀₁) (L₀₁ := L₀₁)
    (phiMinus := phiMinus) (psiPlus := psiPlus) (Ra := Ra)
  graphLimit T S iEven iOdd dSmooth aSmooth finish

omit [CompactSpace M] in
/-- The specified coordinate comparison, graph closures and index limit. -/
def NativeGradedApproximationIndexConclusion : Prop :=
  NativeGradedApproximationIndexOutcome
    (A₀₀ := A₀₀) (A₁₀ := A₁₀) (A₀₁ := A₀₁) (A₁₁ := A₁₁)
    (L₀₀ := L₀₀) (L₁₀ := L₁₀) (L₀₁ := L₀₁) (L₁₁ := L₁₁)
    (i₀₀ := i₀₀) (i₁₀ := i₁₀) (i₀₁ := i₀₁) (i₁₁ := i₁₁)
    H₀ V₀ V₁a H₁a H₀a V₁ V₀a H₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
    phiPlus phiMinus psiPlus psiMinus K Ka R Ra
    qH₀ qH₀a qH₁ qH₁a qV₀ qV₀a qV₁ qV₁a
    (fun P ↦ ∀ᶠ m in atTop, P m)

omit [CompactSpace M] in
/-- The specified coordinate comparison and graph closures admit a chosen index parameter. -/
def NativeGradedApproximationIndexExistsConclusion : Prop :=
  NativeGradedApproximationIndexOutcome
    (A₀₀ := A₀₀) (A₁₀ := A₁₀) (A₀₁ := A₀₁) (A₁₁ := A₁₁)
    (L₀₀ := L₀₀) (L₁₀ := L₁₀) (L₀₁ := L₀₁) (L₁₁ := L₁₁)
    (i₀₀ := i₀₀) (i₁₀ := i₁₀) (i₀₁ := i₀₁) (i₁₁ := i₁₁)
    H₀ V₀ V₁a H₁a H₀a V₁ V₀a H₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
    phiPlus phiMinus psiPlus psiMinus K Ka R Ra
    qH₀ qH₀a qH₁ qH₁a qV₀ qV₀a qV₁ qV₁a
    (fun P ↦ ∀ (Admissible : ℕ → Prop), (∀ᶠ m in atTop, Admissible m) →
      ∃ m, Admissible m ∧ P m)

omit [CompactSpace M] in
private def nativePairedCornerLimits :=
  let hpaired := tendsto_conjugate_pair_of_native_corner_limits
    (C₀₀ := A₀₀.smoothSections) (C₁₀ := A₁₀.smoothSections)
    (C₀₁ := A₀₁.smoothSections) (C₁₁ := A₁₁.smoothSections)
    (D₀₀ := L₀₀.SobolevSpace 1) (D₁₀ := L₁₀.SobolevSpace 1)
    (D₀₁ := L₀₁.SobolevSpace 1) (D₁₁ := L₁₁.SobolevSpace 1)
    (normD₀₀ := L₀₀.sobolevNormedAddCommGroup 1) (spaceD₀₀ := L₀₀.sobolevNormedSpace 1)
    (normD₁₀ := L₁₀.sobolevNormedAddCommGroup 1) (spaceD₁₀ := L₁₀.sobolevNormedSpace 1)
    (normD₀₁ := L₀₁.sobolevNormedAddCommGroup 1) (spaceD₀₁ := L₀₁.sobolevNormedSpace 1)
    (normD₁₁ := L₁₁.sobolevNormedAddCommGroup 1) (spaceD₁₁ := L₁₁.sobolevNormedSpace 1)
    (L₀₀.smoothToSobolev 1) (L₁₀.smoothToSobolev 1)
    (L₀₁.smoothToSobolev 1) (L₁₁.smoothToSobolev 1)
    s₀₀ s₁₀ s₀₁ s₁₁ out₀₀ out₁₀ out₀₁ out₁₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
    phiPlus phiMinus psiPlus psiMinus K Ka R Ra
    qH₀ qH₀a qH₁ qH₁a qV₀ qV₀a qV₁ qV₁a
    (H₀s.toHilbert Φ₁₀) (H₀as.toHilbert Φ₀₀) (H₁s.toHilbert Φ₁₁) (H₁as.toHilbert Φ₀₁)
    (V₀s.toHilbert Φ₀₁) (V₀as.toHilbert Φ₀₀) (V₁s.toHilbert Φ₁₁) (V₁as.toHilbert Φ₁₀)
    (atlasFirstOrderInclusion L₀₀ Φ₀₀) (atlasFirstOrderInclusion L₁₀ Φ₁₀)
    (atlasFirstOrderInclusion L₀₁ Φ₀₁) (atlasFirstOrderInclusion L₁₁ Φ₁₁) W₀ W₁
    (L₀₀.denseRange_smoothToSobolev 1) (L₁₀.denseRange_smoothToSobolev 1)
    (L₀₁.denseRange_smoothToSobolev 1) (L₁₁.denseRange_smoothToSobolev 1)
  PLift.up hpaired


include hΦ₀₀ hΦ₁₀ hΦ₀₁ hΦ₁₁ hH₀s hV₀s hV₁as hH₁as hH₀as hV₁s hV₀as hH₁s
  hC₀₀ hbound₀₀ hC₁₁ hbound₁₁ hC₁₀ hbound₁₀ hC₀₁ hbound₀₁ hcross hcrossa hH₀ hH₁ hV₀ hV₁
  hPhiPlus hPhiMinus hPsiPlus hPsiMinus in
omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] in
/-- Under the stated graph and Fredholm hypotheses, the native forward index stabilizes. -/
theorem eventually_index_eq_of_native_corner_approximation :
    NativeGradedApproximationIndexConclusion
      (A₀₀ := A₀₀) (A₁₀ := A₁₀) (A₀₁ := A₀₁) (A₁₁ := A₁₁)
      (L₀₀ := L₀₀) (L₁₀ := L₁₀) (L₀₁ := L₀₁) (L₁₁ := L₁₁)
      (i₀₀ := i₀₀) (i₁₀ := i₁₀) (i₀₁ := i₀₁) (i₁₁ := i₁₁)
      H₀ V₀ V₁a H₁a H₀a V₁ V₀a H₁ sumPlus sumMinus
      nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
      phiPlus phiMinus psiPlus psiMinus K Ka R Ra
      qH₀ qH₀a qH₁ qH₁a qV₀ qV₀a qV₁ qV₁a := by
  unfold NativeGradedApproximationIndexConclusion NativeGradedApproximationIndexOutcome
  intro cEven cOdd graphLimit hR hRa hK hKa iEven iOdd dSmooth aSmooth T S
  dsimp only [graphLimit]
  unfold HasPairedNativeGraphIndexOutcome HasNativeGraphIndexOutcome
  intro D Da hD hDa hgraph hgrapha hformal hDrange hDarange hDker hDaker hFredholm hindex
  let pairedLimits := nativePairedCornerLimits
    (A₀₀ := A₀₀) (A₁₀ := A₁₀) (A₀₁ := A₀₁) (A₁₁ := A₁₁)
    (L₀₀ := L₀₀) (L₁₀ := L₁₀) (L₀₁ := L₀₁) (L₁₁ := L₁₁)
    (Φ₀₀ := Φ₀₀) (Φ₁₀ := Φ₁₀) (Φ₀₁ := Φ₀₁) (Φ₁₁ := Φ₁₁)
    (H₀s := H₀s) (V₀s := V₀s) (V₁as := V₁as) (H₁as := H₁as)
    (H₀as := H₀as) (V₁s := V₁s) (V₀as := V₀as) (H₁s := H₁s)
    (s₀₀ := s₀₀) (s₁₀ := s₁₀) (s₀₁ := s₀₁) (s₁₁ := s₁₁)
    (out₀₀ := out₀₀) (out₁₀ := out₁₀) (out₀₁ := out₀₁) (out₁₁ := out₁₁)
    (sumPlus := sumPlus) (sumMinus := sumMinus)
    (nativePlusOne := nativePlusOne) (nativeMinusOne := nativeMinusOne)
    (nativePlusZero := nativePlusZero) (nativeMinusZero := nativeMinusZero)
    (phiPlus := phiPlus) (phiMinus := phiMinus) (psiPlus := psiPlus) (psiMinus := psiMinus)
    (K := K) (Ka := Ka) (R := R) (Ra := Ra)
    (qH₀ := qH₀) (qH₀a := qH₀a) (qH₁ := qH₁) (qH₁a := qH₁a)
    (qV₀ := qV₀) (qV₀a := qV₀a) (qV₁ := qV₁) (qV₁a := qV₁a) (W₀ := W₀) (W₁ := W₁)
  have hlimits := pairedLimits.down hH₀ hH₁ hV₀ hV₁
    hPhiPlus hPhiMinus hPsiPlus hPsiMinus hR hRa hK hKa
  -- The existing compact comparison keeps the supplied graph and cutoff witnesses.
  have hcomparison := exists_graded_index_eq_of_compact_approximation
    A₀₀ L₀₀ i₀₀ Φ₀₀ hΦ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ hΦ₁₀
    A₀₁ L₀₁ i₀₁ Φ₀₁ hΦ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ hΦ₁₁
    H₀ H₀s hH₀s V₀ V₀s hV₀s V₁a V₁as hV₁as H₁a H₁as hH₁as
    H₀a H₀as hH₀as V₁ V₁s hV₁s V₀a V₀as hV₀as H₁ H₁s hH₁s
    C₀₀ hC₀₀ hbound₀₀ C₁₁ hC₁₁ hbound₁₁ C₁₀ hC₁₀ hbound₁₀
    C₀₁ hC₀₁ hbound₀₁ hcross hcrossa
    D Da hD hDa hgraph hgrapha hformal hDrange hDarange hDker hDaker W₀ W₁
    atTop T S hlimits.1 hlimits.2 hFredholm hindex
  exact hcomparison.2.mono fun _ hm ↦ hm.1


include hΦ₀₀ hΦ₁₀ hΦ₀₁ hΦ₁₁ hH₀s hV₀s hV₁as hH₁as hH₀as hV₁s hV₀as hH₁s
  hC₀₀ hbound₀₀ hC₁₁ hbound₁₁ hC₁₀ hbound₁₀ hC₀₁ hbound₀₁ hcross hcrossa hH₀ hH₁ hV₀ hV₁
  hPhiPlus hPhiMinus hPsiPlus hPsiMinus in
omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] in
/-- Choose an admissible member whose coordinate index equals the specified kernel difference. -/
theorem exists_parameter_index_eq_of_native_corner_approximation :
    NativeGradedApproximationIndexExistsConclusion
      (A₀₀ := A₀₀) (A₁₀ := A₁₀) (A₀₁ := A₀₁) (A₁₁ := A₁₁)
      (L₀₀ := L₀₀) (L₁₀ := L₁₀) (L₀₁ := L₀₁) (L₁₁ := L₁₁)
      (i₀₀ := i₀₀) (i₁₀ := i₁₀) (i₀₁ := i₀₁) (i₁₁ := i₁₁)
      H₀ V₀ V₁a H₁a H₀a V₁ V₀a H₁ sumPlus sumMinus
      nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
      phiPlus phiMinus psiPlus psiMinus K Ka R Ra
      qH₀ qH₀a qH₁ qH₁a qV₀ qV₀a qV₁ qV₁a := by
  unfold NativeGradedApproximationIndexExistsConclusion NativeGradedApproximationIndexOutcome
  intro cEven cOdd graphLimit hR hRa hK hKa iEven iOdd dSmooth aSmooth T S
  dsimp only [graphLimit]
  unfold HasPairedNativeGraphIndexOutcome HasNativeGraphIndexOutcome
  intro D Da hD hDa hgraph hgrapha hformal hDrange hDarange hDker hDaker
    hFredholm hindex Admissible hAdmissible
  have hIndices := eventually_index_eq_of_native_corner_approximation
    A₀₀ L₀₀ i₀₀ Φ₀₀ hΦ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ hΦ₁₀
    A₀₁ L₀₁ i₀₁ Φ₀₁ hΦ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ hΦ₁₁
    H₀ H₀s hH₀s V₀ V₀s hV₀s V₁a V₁as hV₁as H₁a H₁as hH₁as
    H₀a H₀as hH₀as V₁ V₁s hV₁s V₀a V₀as hV₀as H₁ H₁s hH₁s
    C₀₀ hC₀₀ hbound₀₀ C₁₁ hC₁₁ hbound₁₁
    C₁₀ hC₁₀ hbound₁₀ C₀₁ hC₀₁ hbound₀₁ hcross hcrossa
    s₀₀ s₁₀ s₀₁ s₁₁ out₀₀ out₁₀ out₀₁ out₁₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
    phiPlus phiMinus psiPlus psiMinus K Ka R Ra
    qH₀ qH₀a qH₁ qH₁a qV₀ qV₀a qV₁ qV₁a W₀ W₁ hH₀ hH₁ hV₀ hV₁
    hPhiPlus hPhiMinus hPsiPlus hPsiMinus hR hRa hK hKa
    D Da hD hDa hgraph hgrapha hformal hDrange hDarange hDker hDaker
    hFredholm hindex
  exact (hAdmissible.and hIndices).exists

end AtiyahSinger
