/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.NativeGradedApproximationIndexLimit

import all LeanPool.AtiyahSinger.Analysis.NativeGradedApproximationIndexLimit

/-!
# Choosing a native graded index parameter

Choose an admissible parameter using the eventual index equality for the original cutoff.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Filter
open scoped Manifold ContDiff Topology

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
