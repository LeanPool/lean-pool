/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.NativeGradedApproximationIndex

/-!
# Carrier specialization of the native graded index comparison

Fix the atlas, Hilbert, smooth and Sobolev spaces before providing the corner
realizations and quantitative approximation bounds.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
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

section FixedCoordinates

variable
  (phiPlus : Dplus ≃L[ℂ] WithLp 2 (L₀₀.SobolevSpace 1 × L₁₁.SobolevSpace 1))
  (phiMinus : Dminus ≃L[ℂ] WithLp 2 (L₁₀.SobolevSpace 1 × L₀₁.SobolevSpace 1))
  (psiPlus : Xplus ≃L[ℂ] WithLp 2 (X₀₀ × X₁₁))
  (psiMinus : Xminus ≃L[ℂ] WithLp 2 (X₁₀ × X₀₁))

/-- With the four coordinates fixed, supply the original corner maps and estimates. -/
def NativeGradedApproximationIndexAfterCoordinates : Prop :=
  ∀ (H₀ : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
  (H₀s : AtlasFirstOrderBlock L₀₀ L₁₀)
  (hH₀s : AtlasFirstOrderBlock.extends H₀s H₀)
  (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
  (V₀s : AtlasFirstOrderBlock L₀₀ L₀₁)
  (hV₀s : AtlasFirstOrderBlock.extends V₀s V₀)
  (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
  (V₁as : AtlasFirstOrderBlock L₁₁ L₁₀)
  (hV₁as : AtlasFirstOrderBlock.extends V₁as V₁a)
  (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
  (H₁as : AtlasFirstOrderBlock L₁₁ L₀₁)
  (hH₁as : AtlasFirstOrderBlock.extends H₁as H₁a)
  (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
  (H₀as : AtlasFirstOrderBlock L₁₀ L₀₀)
  (hH₀as : AtlasFirstOrderBlock.extends H₀as H₀a)
  (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
  (V₁s : AtlasFirstOrderBlock L₁₀ L₁₁)
  (hV₁s : AtlasFirstOrderBlock.extends V₁s V₁)
  (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
  (V₀as : AtlasFirstOrderBlock L₀₁ L₀₀)
  (hV₀as : AtlasFirstOrderBlock.extends V₀as V₀a)
  (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
  (H₁s : AtlasFirstOrderBlock L₀₁ L₁₁)
  (hH₁s : AtlasFirstOrderBlock.extends H₁s H₁)
  (C₀₀ : ℝ) (hC₀₀ : 0 ≤ C₀₀)
  (hbound₀₀ : HasAtlasSobolevBound L₀₀ C₀₀
    (fun u ↦ (‖i₀₀ u‖ + ‖i₁₀ (H₀ u)‖ + ‖i₀₁ (V₀ u)‖)))
  (C₁₁ : ℝ) (hC₁₁ : 0 ≤ C₁₁)
  (hbound₁₁ : HasAtlasSobolevBound L₁₁ C₁₁
    (fun u ↦ (‖i₁₁ u‖ + ‖i₁₀ (V₁a u)‖ + ‖i₀₁ (H₁a u)‖)))
  (C₁₀ : ℝ) (hC₁₀ : 0 ≤ C₁₀)
  (hbound₁₀ : HasAtlasSobolevBound L₁₀ C₁₀
    (fun u ↦ (‖i₁₀ u‖ + ‖i₀₀ (H₀a u)‖ + ‖i₁₁ (V₁ u)‖)))
  (C₀₁ : ℝ) (hC₀₁ : 0 ≤ C₀₁)
  (hbound₀₁ : HasAtlasSobolevBound L₀₁ C₀₁
    (fun u ↦ (‖i₀₁ u‖ + ‖i₀₀ (V₀a u)‖ + ‖i₁₁ (H₁ u)‖)))
  (hcross : ∀ s t, inner ℂ (i₁₀ (H₀ s)) (i₁₀ (V₁a t)) =
    inner ℂ (i₀₁ (V₀ s)) (i₀₁ (H₁a t)))
  (hcrossa : ∀ s t, inner ℂ (i₀₀ (H₀a s)) (i₀₀ (V₀a t)) =
    inner ℂ (i₁₁ (V₁ s)) (i₁₁ (H₁ t)))
  (s₀₀ : A₀₀.smoothSections ≃ₗ[ℂ] S₀₀) (s₁₀ : A₁₀.smoothSections ≃ₗ[ℂ] S₁₀)
  (s₀₁ : A₀₁.smoothSections ≃ₗ[ℂ] S₀₁) (s₁₁ : A₁₁.smoothSections ≃ₗ[ℂ] S₁₁)
  (out₀₀ : S₀₀ →ₗ[ℂ] X₀₀) (out₁₀ : S₁₀ →ₗ[ℂ] X₁₀)
  (out₀₁ : S₀₁ →ₗ[ℂ] X₀₁) (out₁₁ : S₁₁ →ₗ[ℂ] X₁₁)
  (sumPlus : (S₀₀ × S₁₁) →ₗ[ℂ] Nplus) (sumMinus : (S₁₀ × S₀₁) →ₗ[ℂ] Nminus)
  (nativePlusOne : Nplus →ₗ[ℂ] Dplus) (nativeMinusOne : Nminus →ₗ[ℂ] Dminus)
  (nativePlusZero : Nplus →ₗ[ℂ] Xplus) (nativeMinusZero : Nminus →ₗ[ℂ] Xminus),
  type_of% (exists_parameter_index_eq_of_native_corner_approximation
    (n := n) (M := M) (E₀₀ := E₀₀) (E₁₀ := E₁₀) (E₀₁ := E₀₁) (E₁₁ := E₁₁)
    (X₀₀ := X₀₀) (X₁₀ := X₁₀) (X₀₁ := X₀₁) (X₁₁ := X₁₁)
    (S₀₀ := S₀₀) (S₁₀ := S₁₀) (S₀₁ := S₀₁) (S₁₁ := S₁₁)
    (Nplus := Nplus) (Nminus := Nminus) (Dplus := Dplus) (Dminus := Dminus)
    (Xplus := Xplus) (Xminus := Xminus)
    A₀₀ L₀₀ i₀₀ Φ₀₀ hΦ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ hΦ₁₀
    A₀₁ L₀₁ i₀₁ Φ₀₁ hΦ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ hΦ₁₁
    H₀ H₀s hH₀s V₀ V₀s hV₀s V₁a V₁as hV₁as H₁a H₁as hH₁as
    H₀a H₀as hH₀as V₁ V₁s hV₁s V₀a V₀as hV₀as H₁ H₁s hH₁s
    C₀₀ hC₀₀ hbound₀₀ C₁₁ hC₁₁ hbound₁₁
    C₁₀ hC₁₀ hbound₁₀ C₀₁ hC₀₁ hbound₀₁ hcross hcrossa
    s₀₀ s₁₀ s₀₁ s₁₁ out₀₀ out₁₀ out₀₁ out₁₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
    phiPlus phiMinus psiPlus psiMinus)

end FixedCoordinates

/-- The native comparison with coordinates supplied before the corner realizations. -/
def NativeGradedApproximationIndexCarrierComparison : Prop :=
  ∀ (phiPlus : Dplus ≃L[ℂ] WithLp 2 (L₀₀.SobolevSpace 1 × L₁₁.SobolevSpace 1))
  (phiMinus : Dminus ≃L[ℂ] WithLp 2 (L₁₀.SobolevSpace 1 × L₀₁.SobolevSpace 1))
  (psiPlus : Xplus ≃L[ℂ] WithLp 2 (X₀₀ × X₁₁))
  (psiMinus : Xminus ≃L[ℂ] WithLp 2 (X₁₀ × X₀₁)),
  NativeGradedApproximationIndexAfterCoordinates
    (n := n) (M := M) (E₀₀ := E₀₀) (E₁₀ := E₁₀) (E₀₁ := E₀₁) (E₁₁ := E₁₁)
    (X₀₀ := X₀₀) (X₁₀ := X₁₀) (X₀₁ := X₀₁) (X₁₁ := X₁₁)
    (S₀₀ := S₀₀) (S₁₀ := S₁₀) (S₀₁ := S₀₁) (S₁₁ := S₁₁)
    (Nplus := Nplus) (Nminus := Nminus) (Dplus := Dplus) (Dminus := Dminus)
    (Xplus := Xplus) (Xminus := Xminus)
    A₀₀ L₀₀ i₀₀ Φ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ A₀₁ L₀₁ i₀₁ Φ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁
    phiPlus phiMinus psiPlus psiMinus

include hΦ₀₀ hΦ₁₀ hΦ₀₁ hΦ₁₁ in
/-- The original native index comparison with its coordinate arguments fixed first. -/
theorem nativeGradedApproximationIndexCarrierComparison :
    NativeGradedApproximationIndexCarrierComparison
    (n := n) (M := M) (E₀₀ := E₀₀) (E₁₀ := E₁₀) (E₀₁ := E₀₁) (E₁₁ := E₁₁)
    (X₀₀ := X₀₀) (X₁₀ := X₁₀) (X₀₁ := X₀₁) (X₁₁ := X₁₁)
    (S₀₀ := S₀₀) (S₁₀ := S₁₀) (S₀₁ := S₀₁) (S₁₁ := S₁₁)
    (Nplus := Nplus) (Nminus := Nminus) (Dplus := Dplus) (Dminus := Dminus)
    (Xplus := Xplus) (Xminus := Xminus)
    A₀₀ L₀₀ i₀₀ Φ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ A₀₁ L₀₁ i₀₁ Φ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ := by
  intro phiPlus phiMinus psiPlus psiMinus
  delta NativeGradedApproximationIndexAfterCoordinates
  intro H₀ H₀s hH₀s V₀ V₀s hV₀s V₁a V₁as hV₁as H₁a H₁as hH₁as
    H₀a H₀as hH₀as V₁ V₁s hV₁s V₀a V₀as hV₀as H₁ H₁s hH₁s
    C₀₀ hC₀₀ hbound₀₀ C₁₁ hC₁₁ hbound₁₁ C₁₀ hC₁₀ hbound₁₀
    C₀₁ hC₀₁ hbound₀₁ hcross hcrossa
    s₀₀ s₁₀ s₀₁ s₁₁ out₀₀ out₁₀ out₀₁ out₁₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
  exact exists_parameter_index_eq_of_native_corner_approximation
    (n := n) (M := M) (E₀₀ := E₀₀) (E₁₀ := E₁₀) (E₀₁ := E₀₁) (E₁₁ := E₁₁)
    (X₀₀ := X₀₀) (X₁₀ := X₁₀) (X₀₁ := X₀₁) (X₁₁ := X₁₁)
    (S₀₀ := S₀₀) (S₁₀ := S₁₀) (S₀₁ := S₀₁) (S₁₁ := S₁₁)
    (Nplus := Nplus) (Nminus := Nminus) (Dplus := Dplus) (Dminus := Dminus)
    (Xplus := Xplus) (Xminus := Xminus)
    A₀₀ L₀₀ i₀₀ Φ₀₀ hΦ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ hΦ₁₀
    A₀₁ L₀₁ i₀₁ Φ₀₁ hΦ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ hΦ₁₁
    H₀ H₀s hH₀s V₀ V₀s hV₀s V₁a V₁as hV₁as H₁a H₁as hH₁as
    H₀a H₀as hH₀as V₁ V₁s hV₁s V₀a V₀as hV₀as H₁ H₁s hH₁s
    C₀₀ hC₀₀ hbound₀₀ C₁₁ hC₁₁ hbound₁₁
    C₁₀ hC₁₀ hbound₁₀ C₀₁ hC₀₁ hbound₀₁ hcross hcrossa
    s₀₀ s₁₀ s₀₁ s₁₁ out₀₀ out₁₀ out₀₁ out₁₁ sumPlus sumMinus
    nativePlusOne nativeMinusOne nativePlusZero nativeMinusZero
    phiPlus phiMinus psiPlus psiMinus

end AtiyahSinger
