/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Equivalence
public import LeanPool.AtiyahSinger.Analysis.GradedCoreDomainComparison
public import LeanPool.AtiyahSinger.Analysis.FredholmPairApproximation

/-!
# The same atlas graph index through its actual compact vertical residuals

Public module ID: M0246.

The original four atlas presentations, metric inclusions and eight exact block
extensions give the two original closed graph domains. Their graph values
transport the original closed ranges, finite kernels and formal pairing to
these same bounded H1 realizations. Paired norm convergence then invokes the
existing Fredholm comparison, retaining the actual inclusion-induced quotient
maps. The same graph equivalences also make the original domain inclusions
into equivalences of the exact two kernels, giving the closed-kernel index
formula. The two original bounded L2 residuals and their literal adjoints produce compact
perturbations through the same four Rellich inclusions. The cutoff PDO family
is never altered: compact perturbation is used only in the bounded comparison,
and the final eventual index equality returns to the original cutoff family.
The original Green consequences and paired cutoff errors remain explicit inputs.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open Filter
open scoped Manifold ContDiff Topology

section

/-- Compose one compact residual with its domain projection and target embeddings. -/
def residualBlock {A B C D X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j : A →L[ℂ] B) (p : X →L[ℂ] A) (a : B →L[ℂ] C)
    (i : C →L[ℂ] D) (e : D →L[ℂ] Y) : X →L[ℂ] Y :=
  e.comp (i.comp (a.comp (j.comp p)))

private theorem isCompactOperator_residualBlock {A B C D X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j : A →L[ℂ] B) (p : X →L[ℂ] A) (a : B →L[ℂ] C)
    (i : C →L[ℂ] D) (e : D →L[ℂ] Y) (hj : IsCompactOperator j) :
    IsCompactOperator (residualBlock j p a i e) :=
  (((hj.comp_clm p).clm_comp a).clm_comp i).clm_comp e

/-- Combine two residual blocks with one product-domain comparison and one target comparison. -/
def gradedResidual {A₀ A₁ B₀ B₁ C₀ C₁ D X Y : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℂ A₀] [NormedAddCommGroup A₁] [NormedSpace ℂ A₁]
    [NormedAddCommGroup B₀] [NormedSpace ℂ B₀] [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    [NormedAddCommGroup C₀] [NormedSpace ℂ C₀] [NormedAddCommGroup C₁] [NormedSpace ℂ C₁]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j₀ : A₀ →L[ℂ] B₀) (j₁ : A₁ →L[ℂ] B₁)
    (w₀ : B₀ →L[ℂ] C₀) (w₁ : B₁ →L[ℂ] C₁) (i₀ : C₀ →L[ℂ] D) (i₁ : C₁ →L[ℂ] D)
    (c : X ≃L[ℂ] A₀ × A₁) (e : D ≃L[ℂ] Y) (reverse : Bool) : X →L[ℂ] Y :=
  let p₀ := (ContinuousLinearMap.fst ℂ A₀ A₁).comp c.toContinuousLinearMap
  let p₁ := (ContinuousLinearMap.snd ℂ A₀ A₁).comp c.toContinuousLinearMap
  let b₀ := residualBlock j₀ p₀ w₀ i₀ e.toContinuousLinearMap
  let b₁ := residualBlock j₁ p₁ w₁ i₁ e.toContinuousLinearMap
  if reverse then b₁ + b₀ else b₀ + b₁

private theorem isCompactOperator_gradedResidual {A₀ A₁ B₀ B₁ C₀ C₁ D X Y : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℂ A₀] [NormedAddCommGroup A₁] [NormedSpace ℂ A₁]
    [NormedAddCommGroup B₀] [NormedSpace ℂ B₀] [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    [NormedAddCommGroup C₀] [NormedSpace ℂ C₀] [NormedAddCommGroup C₁] [NormedSpace ℂ C₁]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j₀ : A₀ →L[ℂ] B₀) (j₁ : A₁ →L[ℂ] B₁)
    (w₀ : B₀ →L[ℂ] C₀) (w₁ : B₁ →L[ℂ] C₁) (i₀ : C₀ →L[ℂ] D) (i₁ : C₁ →L[ℂ] D)
    (c : X ≃L[ℂ] A₀ × A₁) (e : D ≃L[ℂ] Y) (reverse : Bool)
    (h₀ : IsCompactOperator j₀) (h₁ : IsCompactOperator j₁) :
    IsCompactOperator (gradedResidual j₀ j₁ w₀ w₁ i₀ i₁ c e reverse) := by
  cases reverse
  · exact (isCompactOperator_residualBlock _ _ _ _ _ h₀).add
      (isCompactOperator_residualBlock _ _ _ _ _ h₁)
  · exact (isCompactOperator_residualBlock _ _ _ _ _ h₁).add
      (isCompactOperator_residualBlock _ _ _ _ _ h₀)

/-- Convergence after adding a fixed bounded residual to each approximating operator. -/
def tendsToWithResidual
    {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ι → X →L[ℂ] Y) (r : X →L[ℂ] Y) (l : Filter ι) (T : X →L[ℂ] Y) : Prop :=
  Tendsto (fun a ↦ f a + r) l (𝓝 T)

/-- The residuals on the original even and odd first-order product spaces. -/
def gradedResidualPair {A₀₀ A₁₁ A₁₀ A₀₁ X₀₀ X₁₁ X₁₀ X₀₁ : Type*}
    [NormedAddCommGroup A₀₀] [NormedSpace ℂ A₀₀]
    [NormedAddCommGroup A₁₁] [NormedSpace ℂ A₁₁]
    [NormedAddCommGroup A₁₀] [NormedSpace ℂ A₁₀]
    [NormedAddCommGroup A₀₁] [NormedSpace ℂ A₀₁]
    [NormedAddCommGroup X₀₀] [InnerProductSpace ℂ X₀₀] [CompleteSpace X₀₀]
    [NormedAddCommGroup X₁₁] [InnerProductSpace ℂ X₁₁] [CompleteSpace X₁₁]
    [NormedAddCommGroup X₁₀] [InnerProductSpace ℂ X₁₀] [CompleteSpace X₁₀]
    [NormedAddCommGroup X₀₁] [InnerProductSpace ℂ X₀₁] [CompleteSpace X₀₁]
    (j₀₀ : A₀₀ →L[ℂ] X₀₀) (j₁₁ : A₁₁ →L[ℂ] X₁₁)
    (j₁₀ : A₁₀ →L[ℂ] X₁₀) (j₀₁ : A₀₁ →L[ℂ] X₀₁)
    (W₀ : X₀₀ →L[ℂ] X₀₁) (W₁ : X₁₀ →L[ℂ] X₁₁) :
    ((WithLp 2 (A₀₀ × A₁₁)) →L[ℂ] (WithLp 2 (X₁₀ × X₀₁))) ×
    ((WithLp 2 (A₁₀ × A₀₁)) →L[ℂ] (WithLp 2 (X₀₀ × X₁₁))) :=
  (gradedResidual j₀₀ j₁₁ W₀ (-W₁.adjoint)
      (ContinuousLinearMap.inr ℂ X₁₀ X₀₁) (ContinuousLinearMap.inl ℂ X₁₀ X₀₁)
      (WithLp.prodContinuousLinearEquiv 2 ℂ A₀₀ A₁₁)
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₁₀ X₀₁).symm false,
    gradedResidual j₁₀ j₀₁ (-W₁) W₀.adjoint
      (ContinuousLinearMap.inr ℂ X₀₀ X₁₁) (ContinuousLinearMap.inl ℂ X₀₀ X₁₁)
      (WithLp.prodContinuousLinearEquiv 2 ℂ A₁₀ A₀₁)
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₀₀ X₁₁).symm true)

private theorem gradedResidualPair_isCompact
    {A₀₀ A₁₁ A₁₀ A₀₁ X₀₀ X₁₁ X₁₀ X₀₁ : Type*}
    [NormedAddCommGroup A₀₀] [NormedSpace ℂ A₀₀]
    [NormedAddCommGroup A₁₁] [NormedSpace ℂ A₁₁]
    [NormedAddCommGroup A₁₀] [NormedSpace ℂ A₁₀]
    [NormedAddCommGroup A₀₁] [NormedSpace ℂ A₀₁]
    [NormedAddCommGroup X₀₀] [InnerProductSpace ℂ X₀₀] [CompleteSpace X₀₀]
    [NormedAddCommGroup X₁₁] [InnerProductSpace ℂ X₁₁] [CompleteSpace X₁₁]
    [NormedAddCommGroup X₁₀] [InnerProductSpace ℂ X₁₀] [CompleteSpace X₁₀]
    [NormedAddCommGroup X₀₁] [InnerProductSpace ℂ X₀₁] [CompleteSpace X₀₁]
    (j₀₀ : A₀₀ →L[ℂ] X₀₀) (j₁₁ : A₁₁ →L[ℂ] X₁₁)
    (j₁₀ : A₁₀ →L[ℂ] X₁₀) (j₀₁ : A₀₁ →L[ℂ] X₀₁)
    (W₀ : X₀₀ →L[ℂ] X₀₁) (W₁ : X₁₀ →L[ℂ] X₁₁)
    (h₀₀ : IsCompactOperator j₀₀) (h₁₁ : IsCompactOperator j₁₁)
    (h₁₀ : IsCompactOperator j₁₀) (h₀₁ : IsCompactOperator j₀₁) :
    IsCompactOperator (gradedResidualPair j₀₀ j₁₁ j₁₀ j₀₁ W₀ W₁).1 ∧
      IsCompactOperator (gradedResidualPair j₀₀ j₁₁ j₁₀ j₀₁ W₀ W₁).2 := by
  exact ⟨isCompactOperator_gradedResidual j₀₀ j₁₁ _ _ _ _ _ _ false h₀₀ h₁₁,
    isCompactOperator_gradedResidual j₁₀ j₀₁ _ _ _ _ _ _ true h₁₀ h₀₁⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {E F : M → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace Unit E)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [TopologicalSpace (TotalSpace Unit F)]
  {A : SmoothComplexBundleAtlas (n := n) E} {B : SmoothComplexBundleAtlas (n := n) F}

/-- A bounded block from the first source Sobolev space to the order-zero target space. -/
abbrev AtlasFirstOrderBlock (L : AtlasBundlePresentation A)
    (K : AtlasBundlePresentation B) : Type :=
  L.SobolevSpace 1 →L[ℂ] K.SobolevSpace 0

/-- Agreement of a first-order Sobolev block with its map on original smooth sections. -/
def AtlasFirstOrderBlock.extends {L : AtlasBundlePresentation A}
    {K : AtlasBundlePresentation B} (T : AtlasFirstOrderBlock L K)
    (P : A.smoothSections →ₗ[ℂ] B.smoothSections) : Prop :=
  ∀ u, T (L.smoothToSobolev 1 u) = K.smoothToSobolev 0 (P u)

/-- Agreement of an order-zero Sobolev comparison with the original section inclusion. -/
def AtlasL2Comparison {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : AtlasBundlePresentation A) (Φ : L.SobolevSpace 0 ≃L[ℂ] X)
    (i : A.smoothSections →ₗ[ℂ] X) : Prop :=
  ∀ u, Φ (L.smoothToSobolev 0 u) = i u

/-- The first-order Sobolev inclusion followed by the given Hilbert space identification. -/
def atlasFirstOrderInclusion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : AtlasBundlePresentation A) (Φ : L.SobolevSpace 0 ≃L[ℂ] X) :
    L.SobolevSpace 1 →L[ℂ] X :=
  Φ.toContinuousLinearMap.comp (L.sobolevInclusion 1 0 (by norm_num))

private theorem atlasFirstOrderInclusion_smooth {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : AtlasBundlePresentation A) (Φ : L.SobolevSpace 0 ≃L[ℂ] X)
    (i : A.smoothSections →ₗ[ℂ] X) (hΦ : AtlasL2Comparison L Φ i)
    (u : A.smoothSections) : atlasFirstOrderInclusion L Φ (L.smoothToSobolev 1 u) = i u :=
  (congrArg Φ (L.sobolevInclusion_smoothToSobolev 1 0 (by norm_num) u)).trans (hΦ u)

private theorem atlasFirstOrderInclusion_injective {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : AtlasBundlePresentation A) (Φ : L.SobolevSpace 0 ≃L[ℂ] X) :
    Function.Injective (atlasFirstOrderInclusion L Φ) :=
  Φ.injective.comp (L.sobolevInclusion_injective 1 0 (by norm_num))

private theorem atlasFirstOrderInclusion_compact {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : AtlasBundlePresentation A) (Φ : L.SobolevSpace 0 ≃L[ℂ] X) :
    IsCompactOperator (atlasFirstOrderInclusion L Φ) :=
  (L.isCompactOperator_sobolevInclusion 1 0 (by norm_num)).clm_comp Φ.toContinuousLinearMap

/-- Transport the first-order block to the given Hilbert space at order zero. -/
def AtlasFirstOrderBlock.toHilbert {L : AtlasBundlePresentation A}
    {K : AtlasBundlePresentation B} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : AtlasFirstOrderBlock L K) (Φ : K.SobolevSpace 0 ≃L[ℂ] X) :
    L.SobolevSpace 1 →L[ℂ] X :=
  Φ.toContinuousLinearMap.comp T

private theorem AtlasFirstOrderBlock.toHilbert_smooth {L : AtlasBundlePresentation A}
    {K : AtlasBundlePresentation B} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : AtlasFirstOrderBlock L K) (Φ : K.SobolevSpace 0 ≃L[ℂ] X)
    (P : A.smoothSections →ₗ[ℂ] B.smoothSections) (i : B.smoothSections →ₗ[ℂ] X)
    (hT : T.extends P) (hΦ : AtlasL2Comparison K Φ i) (u : A.smoothSections) :
    T.toHilbert Φ (L.smoothToSobolev 1 u) = i (P u) :=
  (congrArg Φ (hT u)).trans (hΦ (P u))

/-- The standard Hilbert product comparison for two first-order atlas completions. -/
def atlasSobolevPairEquiv (L : AtlasBundlePresentation A)
    (K : AtlasBundlePresentation B) :
    WithLp 2 (L.SobolevSpace 1 × K.SobolevSpace 1) ≃L[ℂ]
      (L.SobolevSpace 1 × K.SobolevSpace 1) :=
  WithLp.prodContinuousLinearEquiv 2 ℂ (L.SobolevSpace 1) (K.SobolevSpace 1)

/-- The negative bounded block after transport to the prescribed target Hilbert space. -/
def AtlasFirstOrderBlock.negTarget {L : AtlasBundlePresentation A}
    {K : AtlasBundlePresentation B} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : AtlasFirstOrderBlock L K) (Φ : K.SobolevSpace 0 ≃L[ℂ] X) :
    L.SobolevSpace 1 →L[ℂ] X :=
  -(Φ.toContinuousLinearMap.comp T)

end

/-- Transport the two bounded inclusions along the chosen graded coordinates. -/
abbrev atlasGradedInclusion {S T A B C D : Type*}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (source : S ≃L[ℂ] (A × B)) (target : (C × D) ≃L[ℂ] T)
    (left : A →L[ℂ] C) (right : B →L[ℂ] D) : S →L[ℂ] T :=
  target.toContinuousLinearMap.comp ((left.prodMap right).comp source.toContinuousLinearMap)

/-- The paired inclusion on the Hilbert direct sums of the two original spaces. -/
def withLpGradedInclusion {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (left : A →L[ℂ] C) (right : B →L[ℂ] D) : WithLp 2 (A × B) →L[ℂ] WithLp 2 (C × D) :=
  atlasGradedInclusion (WithLp.prodContinuousLinearEquiv 2 ℂ A B)
    (WithLp.prodContinuousLinearEquiv 2 ℂ C D).symm left right

private theorem withLpGradedInclusion_injective {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (left : A →L[ℂ] C) (right : B →L[ℂ] D)
    (hl : Function.Injective left) (hr : Function.Injective right) :
    Function.Injective (withLpGradedInclusion left right) := by
  intro x y h
  apply WithLp.ofLp_injective
  exact Prod.ext (hl (congrArg (fun z : WithLp 2 (C × D) ↦ z.ofLp.1) h))
    (hr (congrArg (fun z : WithLp 2 (C × D) ↦ z.ofLp.2) h))

private theorem exists_gradedGraphEquiv_of_output_eq
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (D : Y →ₗ.[ℂ] Z) (J : X →L[ℂ] Y) {T U : X →L[ℂ] Z}
    (h : T = U)
    (e : ∃ Ψ : X ≃L[ℂ] (D.graph.comap (WithLp.linearEquiv 2 ℂ (Y × Z)).toLinearMap),
      ∀ x, (Ψ x).val = WithLp.toLp 2 (J x, T x)) :
    ∃ Ψ : X ≃L[ℂ] (D.graph.comap (WithLp.linearEquiv 2 ℂ (Y × Z)).toLinearMap),
      ∀ x, (Ψ x).val = WithLp.toLp 2 (J x, U x) := h ▸ e

/-- The two smooth-section inclusions on the graded Hilbert sum. -/
def atlasGradedSmoothInclusion {A B X Y : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (x : A →ₗ[ℂ] X) (y : B →ₗ[ℂ] Y) : A × B →ₗ[ℂ] WithLp 2 (X × Y) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm.toLinearMap).comp (x.prodMap y)

/-- Assemble the four smooth-section blocks on the graded Hilbert sum. -/
def atlasGradedSmoothOperator {A B X Y : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (a : A →ₗ[ℂ] X) (b : B →ₗ[ℂ] X) (c : A →ₗ[ℂ] Y) (d : B →ₗ[ℂ] Y) :
    A × B →ₗ[ℂ] WithLp 2 (X × Y) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm.toLinearMap).comp
    ((a.coprod b).prod (c.coprod d))

/-- A first-order estimate for the original section inclusion. -/
def HasAtlasSobolevBound {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] {A : SmoothComplexBundleAtlas (n := n) E}
    (L : AtlasBundlePresentation A) (C : ℝ) (N : A.smoothSections → ℝ) : Prop :=
  ∀ u, ‖L.smoothToSobolev 1 u‖ ≤ C * N u

/-- Assemble the four original bounded blocks on the chosen product coordinates. -/
abbrev atlasGradedOperator {D₁ D₂ C₁ C₂ X Y : Type*}
    [NormedAddCommGroup D₁] [NormedSpace ℂ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℂ D₂]
    [NormedAddCommGroup C₁] [NormedSpace ℂ C₁]
    [NormedAddCommGroup C₂] [NormedSpace ℂ C₂]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (inCoords : X ≃L[ℂ] (D₁ × D₂)) (outCoords : (C₁ × C₂) ≃L[ℂ] Y)
    (a : D₁ →L[ℂ] C₁) (b : D₂ →L[ℂ] C₁) (c : D₁ →L[ℂ] C₂) (d : D₂ →L[ℂ] C₂) :
    X →L[ℂ] Y :=
  outCoords.toContinuousLinearMap.comp
    (((a.coprod b).prod (c.coprod d)).comp inCoords.toContinuousLinearMap)

/-- Assemble the four blocks using the canonical coordinates of their first-order domain. -/
def atlasGradedSobolevOperator {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    {E F : M → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := n) E} {B : SmoothComplexBundleAtlas (n := n) F}
    (L : AtlasBundlePresentation A) (K : AtlasBundlePresentation B)
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (out : (X × Y) ≃L[ℂ] Z)
    (a : L.SobolevSpace 1 →L[ℂ] X) (b : K.SobolevSpace 1 →L[ℂ] X)
    (c : L.SobolevSpace 1 →L[ℂ] Y) (d : K.SobolevSpace 1 →L[ℂ] Y) :
    WithLp 2 (L.SobolevSpace 1 × K.SobolevSpace 1) →L[ℂ] Z :=
  atlasGradedOperator (atlasSobolevPairEquiv L K) out a b c d

private theorem gradedGraph_core_eq
    {S T A B C D X Y : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (u : S →ₗ[ℂ] A) (v : T →ₗ[ℂ] B) (J₁ : A →L[ℂ] C) (J₂ : B →L[ℂ] D)
    (i₁ : S →ₗ[ℂ] C) (i₂ : T →ₗ[ℂ] D)
    (a : A →L[ℂ] X) (b : B →L[ℂ] X) (c : A →L[ℂ] Y) (d : B →L[ℂ] Y)
    (a₀ : S →ₗ[ℂ] X) (b₀ : T →ₗ[ℂ] X) (c₀ : S →ₗ[ℂ] Y) (d₀ : T →ₗ[ℂ] Y)
    (hJ₁ : ∀ s, J₁ (u s) = i₁ s) (hJ₂ : ∀ t, J₂ (v t) = i₂ t)
    (ha : ∀ s, a (u s) = a₀ s) (hb : ∀ t, b (v t) = b₀ t)
    (hc : ∀ s, c (u s) = c₀ s) (hd : ∀ t, d (v t) = d₀ t) :
    let source := WithLp.prodContinuousLinearEquiv 2 ℂ A B
    let target := (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm
    let J := withLpGradedInclusion J₁ J₂
    let R := atlasGradedOperator source target a b c d
    let core := source.symm.toLinearMap.comp (u.prodMap v)
    ((J.prod R).toLinearMap.comp core) =
      (atlasGradedSmoothInclusion i₁ i₂).prod (atlasGradedSmoothOperator a₀ b₀ c₀ d₀) := by
  intro _ _ _ _ _
  apply LinearMap.ext
  rintro ⟨s, t⟩
  apply Prod.ext <;> apply WithLp.ofLp_injective
  · exact Prod.ext (hJ₁ s) (hJ₂ t)
  · exact Prod.ext (congrArg₂ (· + ·) (ha s) (hb t)) (congrArg₂ (· + ·) (hc s) (hd t))

private def HasGradedGraphEquiv {A B C D X Y : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (J₁ : A →L[ℂ] C) (J₂ : B →L[ℂ] D)
    (a : A →L[ℂ] X) (b : B →L[ℂ] X) (c : A →L[ℂ] Y) (d : B →L[ℂ] Y)
    (P : WithLp 2 (C × D) →ₗ.[ℂ] WithLp 2 (X × Y)) : Prop :=
  let Γ := P.graph.comap
    (WithLp.linearEquiv 2 ℂ (WithLp 2 (C × D) × WithLp 2 (X × Y))).toLinearMap
  let J := withLpGradedInclusion J₁ J₂
  let R := atlasGradedOperator (WithLp.prodContinuousLinearEquiv 2 ℂ A B)
    (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm a b c d
  ∃ Φ : WithLp 2 (A × B) ≃L[ℂ] Γ, ∀ x, (Φ x).val = WithLp.toLp 2 (J x, R x)

private theorem gradedGraph_equiv_of_smooth_bounds
    {S T A B C D X Y : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (u : S →ₗ[ℂ] A) (v : T →ₗ[ℂ] B) (hu : DenseRange u) (hv : DenseRange v)
    (J₁ : A →L[ℂ] C) (J₂ : B →L[ℂ] D)
    (hJ₁ : Function.Injective J₁) (hJ₂ : Function.Injective J₂)
    (i₁ : S →ₗ[ℂ] C) (i₂ : T →ₗ[ℂ] D)
    (a : A →L[ℂ] X) (b : B →L[ℂ] X) (c : A →L[ℂ] Y) (d : B →L[ℂ] Y)
    (a₀ : S →ₗ[ℂ] X) (b₀ : T →ₗ[ℂ] X) (c₀ : S →ₗ[ℂ] Y) (d₀ : T →ₗ[ℂ] Y)
    (hi₁ : ∀ s, J₁ (u s) = i₁ s) (hi₂ : ∀ t, J₂ (v t) = i₂ t)
    (ha : ∀ s, a (u s) = a₀ s) (hb : ∀ t, b (v t) = b₀ t)
    (hc : ∀ s, c (u s) = c₀ s) (hd : ∀ t, d (v t) = d₀ t)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hbound₁ : ∀ s, ‖u s‖ ≤ C₁ * (‖i₁ s‖ + ‖a₀ s‖ + ‖c₀ s‖))
    (hbound₂ : ∀ t, ‖v t‖ ≤ C₂ * (‖i₂ t‖ + ‖b₀ t‖ + ‖d₀ t‖))
    (hcross : ∀ s t, inner ℂ (a₀ s) (b₀ t) = inner ℂ (c₀ s) (d₀ t))
    (P : WithLp 2 (C × D) →ₗ.[ℂ] WithLp 2 (X × Y)) (hP : P.IsClosed)
    (hgraph : P.graph = ((atlasGradedSmoothInclusion i₁ i₂).prod
      (atlasGradedSmoothOperator a₀ (-b₀) c₀ d₀)).range.topologicalClosure) :
    HasGradedGraphEquiv J₁ J₂ a (-b) c d P := by
  have hcore := gradedGraph_core_eq u v J₁ J₂ i₁ i₂ a (-b) c d a₀ (-b₀) c₀ d₀
    hi₁ hi₂ ha (fun t ↦ congrArg Neg.neg (hb t)) hc hd
  exact LinearPMap.exists_graded_graphDomainEquiv_of_joint_core_bounds
    J₁ J₂ hJ₁ hJ₂ a c b d u v hu hv C₁ C₂ hC₁ hC₂
    (fun s ↦ by simpa only [hi₁, ha, hc] using hbound₁ s)
    (fun t ↦ by simpa only [hi₂, hb, hd] using hbound₂ t)
    (fun s t ↦ by simpa only [ha, hb, hc, hd] using hcross s t)
    P hP (hgraph.trans (congrArg (fun f ↦ f.range.topologicalClosure) hcore.symm))

private theorem gradedGraph_equiv_of_adjoint_smooth_bounds
    {S T A B C D X Y : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (u : S →ₗ[ℂ] A) (v : T →ₗ[ℂ] B) (hu : DenseRange u) (hv : DenseRange v)
    (J₁ : A →L[ℂ] C) (J₂ : B →L[ℂ] D)
    (hJ₁ : Function.Injective J₁) (hJ₂ : Function.Injective J₂)
    (i₁ : S →ₗ[ℂ] C) (i₂ : T →ₗ[ℂ] D)
    (a : A →L[ℂ] X) (b : B →L[ℂ] X) (c : A →L[ℂ] Y) (d : B →L[ℂ] Y)
    (a₀ : S →ₗ[ℂ] X) (b₀ : T →ₗ[ℂ] X) (c₀ : S →ₗ[ℂ] Y) (d₀ : T →ₗ[ℂ] Y)
    (hi₁ : ∀ s, J₁ (u s) = i₁ s) (hi₂ : ∀ t, J₂ (v t) = i₂ t)
    (ha : ∀ s, a (u s) = a₀ s) (hb : ∀ t, b (v t) = b₀ t)
    (hc : ∀ s, c (u s) = c₀ s) (hd : ∀ t, d (v t) = d₀ t)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hbound₁ : ∀ s, ‖u s‖ ≤ C₁ * (‖i₁ s‖ + ‖a₀ s‖ + ‖c₀ s‖))
    (hbound₂ : ∀ t, ‖v t‖ ≤ C₂ * (‖i₂ t‖ + ‖b₀ t‖ + ‖d₀ t‖))
    (hcross : ∀ s t, inner ℂ (a₀ s) (b₀ t) = inner ℂ (c₀ s) (d₀ t))
    (P : WithLp 2 (C × D) →ₗ.[ℂ] WithLp 2 (X × Y)) (hP : P.IsClosed)
    (hgraph : P.graph = ((atlasGradedSmoothInclusion i₁ i₂).prod
      (atlasGradedSmoothOperator a₀ b₀ (-c₀) d₀)).range.topologicalClosure) :
    HasGradedGraphEquiv J₁ J₂ a b (-c) d P := by
  let source := WithLp.prodContinuousLinearEquiv 2 ℂ A B
  let target := (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm
  have hgraph' : P.graph = ((atlasGradedSmoothInclusion i₁ i₂).prod
      (atlasGradedSmoothOperator a₀ (-(-b₀)) (-c₀) d₀)).range.topologicalClosure :=
    hgraph.trans (congrArg (fun right ↦ ((atlasGradedSmoothInclusion i₁ i₂).prod
      (atlasGradedSmoothOperator a₀ right (-c₀) d₀)).range.topologicalClosure) (neg_neg b₀).symm)
  let equivalent := gradedGraph_equiv_of_smooth_bounds u v hu hv J₁ J₂ hJ₁ hJ₂ i₁ i₂
    a (-b) (-c) d a₀ (-b₀) (-c₀) d₀
    hi₁ hi₂ ha (fun t ↦ congrArg Neg.neg (hb t)) (fun s ↦ congrArg Neg.neg (hc s)) hd
    C₁ C₂ hC₁ hC₂
    (fun s ↦ by simpa only [LinearMap.neg_apply, norm_neg] using hbound₁ s)
    (fun t ↦ by simpa only [LinearMap.neg_apply, norm_neg] using hbound₂ t)
    (fun s t ↦ by
      simpa only [LinearMap.neg_apply, inner_neg_left, inner_neg_right]
        using congrArg Neg.neg (hcross s t))
    P hP hgraph'
  exact exists_gradedGraphEquiv_of_output_eq P (withLpGradedInclusion J₁ J₂)
    (congrArg (fun right ↦ atlasGradedOperator source target a right (-c) d) (neg_neg b))
    equivalent

/-- Fredholm kernel and cokernel comparisons for the original graded graph pair. -/
def IsGradedFredholmComparison {XE XO Even Odd : Type*}
    [NormedAddCommGroup XE] [NormedSpace ℂ XE] [NormedAddCommGroup XO] [NormedSpace ℂ XO]
    [NormedAddCommGroup Even] [NormedSpace ℂ Even] [NormedAddCommGroup Odd] [NormedSpace ℂ Odd]
    (JE : XE →L[ℂ] Even) (JO : XO →L[ℂ] Odd)
    (D : Even →ₗ.[ℂ] Odd) (Da : Odd →ₗ.[ℂ] Even)
    (Tmap : XE →L[ℂ] Odd) (Smap : XO →L[ℂ] Even) : Prop :=
  letI : AddCommGroup (Even ⧸ Smap.range) := Submodule.Quotient.addCommGroup _
  letI : Module ℂ (Even ⧸ Smap.range) := Submodule.Quotient.module _
  letI : AddCommGroup (Odd ⧸ Tmap.range) := Submodule.Quotient.addCommGroup _
  letI : Module ℂ (Odd ⧸ Tmap.range) := Submodule.Quotient.module _
  Tmap.IsFredholm ∧ Smap.IsFredholm ∧ Tmap.index + Smap.index = 0 ∧
    ∃ e : ↥Tmap.ker ≃ₗ[ℂ] (Even ⧸ Smap.range),
      e.toLinearMap = Smap.range.mkQ.comp (JE.toLinearMap.comp Tmap.ker.subtype) ∧
      ∃ f : ↥Smap.ker ≃ₗ[ℂ] (Odd ⧸ Tmap.range),
        f.toLinearMap = Tmap.range.mkQ.comp (JO.toLinearMap.comp Smap.ker.subtype) ∧
        ∃ κE : ↥Tmap.ker ≃ₗ[ℂ] ↥D.ker,
          D.ker.subtype.comp κE.toLinearMap =
            JE.toLinearMap.comp Tmap.ker.subtype ∧
          ∃ κO : ↥Smap.ker ≃ₗ[ℂ] ↥Da.ker,
            Da.ker.subtype.comp κO.toLinearMap =
              JO.toLinearMap.comp Smap.ker.subtype ∧
            Tmap.index = (Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker

/-- The graded comparison for closed realizations of the given smooth graphs. -/
def GradedIndexLimitOfGraphs {XE XO Even Odd SE SO W₀ W₁ : Type*}
    [NormedAddCommGroup XE] [NormedSpace ℂ XE] [NormedAddCommGroup XO] [NormedSpace ℂ XO]
    [NormedAddCommGroup Even] [InnerProductSpace ℂ Even]
    [NormedAddCommGroup Odd] [InnerProductSpace ℂ Odd]
    [AddCommGroup SE] [Module ℂ SE] [AddCommGroup SO] [Module ℂ SO]
    (JE : XE →L[ℂ] Even) (JO : XO →L[ℂ] Odd)
    (iEven : SE →ₗ[ℂ] Even) (dSmooth : SE →ₗ[ℂ] Odd)
    (iOdd : SO →ₗ[ℂ] Odd) (aSmooth : SO →ₗ[ℂ] Even)
    (TE : XE →L[ℂ] Odd) (TO : XO →L[ℂ] Even)
    (evenResidual : W₀ → W₁ → XE →L[ℂ] Odd) (oddResidual : W₀ → W₁ → XO →L[ℂ] Even) : Prop :=
  ∀ (D : Even →ₗ.[ℂ] Odd) (Da : Odd →ₗ.[ℂ] Even),
    D.IsClosed → Da.IsClosed →
    D.graph = (iEven.prod dSmooth).range.topologicalClosure →
    Da.graph = (iOdd.prod aSmooth).range.topologicalClosure →
    D.IsFormalAdjoint Da →
    IsClosed (D.toFun.range : Set Odd) → IsClosed (Da.toFun.range : Set Even) →
    FiniteDimensional ℂ D.ker → FiniteDimensional ℂ Da.ker →
    ∀ (w₀ : W₀) (w₁ : W₁),
    let WE := evenResidual w₀ w₁
    let WO := oddResidual w₀ w₁
    ∀ {ι : Type*} (l : Filter ι) [l.NeBot]
      (Ts : ι → XE →L[ℂ] Odd) (Ss : ι → XO →L[ℂ] Even),
      tendsToWithResidual Ts WE l TE →
      tendsToWithResidual Ss WO l TO →
      (∀ᶠ a in l, (Ts a).IsFredholm ∧ (Ss a).IsFredholm) →
      (∀ᶠ a in l, (Ts a).index + (Ss a).index = 0) →
      IsGradedFredholmComparison JE JO D Da TE TO ∧ ∀ᶠ a in l,
        (Ts a).index = (Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker ∧
        (Ss a).index = -((Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker)

universe approximationIndex

/-- Assemble the graded graph comparison from the individual smooth and bounded blocks. -/
def gradedIndexLimitOfBlocks
    {D₀₀ D₁₀ D₀₁ D₁₁ S₀₀ S₁₀ S₀₁ S₁₁ X₀₀ X₁₀ X₀₁ X₁₁ : Type*}
    [NormedAddCommGroup D₀₀] [NormedSpace ℂ D₀₀]
    [NormedAddCommGroup D₁₀] [NormedSpace ℂ D₁₀]
    [NormedAddCommGroup D₀₁] [NormedSpace ℂ D₀₁]
    [NormedAddCommGroup D₁₁] [NormedSpace ℂ D₁₁]
    [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
    [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
    [NormedAddCommGroup X₀₀] [InnerProductSpace ℂ X₀₀] [CompleteSpace X₀₀]
    [NormedAddCommGroup X₁₀] [InnerProductSpace ℂ X₁₀] [CompleteSpace X₁₀]
    [NormedAddCommGroup X₀₁] [InnerProductSpace ℂ X₀₁] [CompleteSpace X₀₁]
    [NormedAddCommGroup X₁₁] [InnerProductSpace ℂ X₁₁] [CompleteSpace X₁₁]
    (i₀₀ : S₀₀ →ₗ[ℂ] X₀₀) (i₁₀ : S₁₀ →ₗ[ℂ] X₁₀)
    (i₀₁ : S₀₁ →ₗ[ℂ] X₀₁) (i₁₁ : S₁₁ →ₗ[ℂ] X₁₁)
    (d₁ : S₀₀ →ₗ[ℂ] X₁₀) (d₂ : S₁₁ →ₗ[ℂ] X₁₀)
    (d₃ : S₀₀ →ₗ[ℂ] X₀₁) (d₄ : S₁₁ →ₗ[ℂ] X₀₁)
    (a₁ : S₁₀ →ₗ[ℂ] X₀₀) (a₂ : S₀₁ →ₗ[ℂ] X₀₀)
    (a₃ : S₁₀ →ₗ[ℂ] X₁₁) (a₄ : S₀₁ →ₗ[ℂ] X₁₁)
    (J₀₀ : D₀₀ →L[ℂ] X₀₀) (J₁₀ : D₁₀ →L[ℂ] X₁₀)
    (J₀₁ : D₀₁ →L[ℂ] X₀₁) (J₁₁ : D₁₁ →L[ℂ] X₁₁)
    (BH₀ : D₀₀ →L[ℂ] X₁₀) (BV₀ : D₀₀ →L[ℂ] X₀₁)
    (BV₁a : D₁₁ →L[ℂ] X₁₀) (BH₁a : D₁₁ →L[ℂ] X₀₁)
    (BH₀a : D₁₀ →L[ℂ] X₀₀) (BV₁ : D₁₀ →L[ℂ] X₁₁)
    (BV₀a : D₀₁ →L[ℂ] X₀₀) (BH₁ : D₀₁ →L[ℂ] X₁₁) : Prop :=
  let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ X₀₀ X₁₁
  let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ X₁₀ X₀₁
  let cXE := WithLp.prodContinuousLinearEquiv 2 ℂ D₀₀ D₁₁
  let cXO := WithLp.prodContinuousLinearEquiv 2 ℂ D₁₀ D₀₁
  let iEven := atlasGradedSmoothInclusion i₀₀ i₁₁
  let iOdd := atlasGradedSmoothInclusion i₁₀ i₀₁
  let dSmooth := atlasGradedSmoothOperator d₁ d₂ d₃ d₄
  let aSmooth := atlasGradedSmoothOperator a₁ a₂ a₃ a₄
  let residuals := gradedResidualPair J₀₀ J₁₁ J₁₀ J₀₁
  let evenResidual := fun W₀ W₁ ↦ (residuals W₀ W₁).1
  let oddResidual := fun W₀ W₁ ↦ (residuals W₀ W₁).2
  let JE := atlasGradedInclusion cXE cEven.symm J₀₀ J₁₁
  let JO := atlasGradedInclusion cXO cOdd.symm J₁₀ J₀₁
  let TE := atlasGradedOperator cXE cOdd.symm BH₀ (-BV₁a) BV₀ BH₁a
  let TO := atlasGradedOperator cXO cEven.symm BH₀a BV₀a (-BV₁) BH₁
  GradedIndexLimitOfGraphs.{_, _, _, _, _, _, _, _, approximationIndex}
    JE JO iEven dSmooth iOdd aSmooth TE TO evenResidual oddResidual

private theorem graphEquiv_range_and_kernel
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (D : Y →ₗ.[ℂ] Z) (J : X →L[ℂ] Y) (T : X →L[ℂ] Z) (hJ : Function.Injective J)
    (Ψ : X ≃L[ℂ] (D.graph.comap (WithLp.linearEquiv 2 ℂ (Y × Z)).toLinearMap))
    (hΨ : ∀ x, (Ψ x).val = WithLp.toLp 2 (J x, T x)) :
    T.range = D.toFun.range ∧
      ∃ κ : T.ker ≃ₗ[ℂ] D.ker, D.ker.subtype.comp κ.toLinearMap =
        J.toLinearMap.comp T.ker.subtype := by
  have hg (x : X) : (J x, T x) ∈ D.graph := by
    have hx := (Ψ x).property
    change WithLp.ofLp (Ψ x).val ∈ D.graph at hx
    rw [hΨ] at hx
    exact hx
  have preimage {y : Y} {z : Z} (hz : (y, z) ∈ D.graph) :
      ∃ x, J x = y ∧ T x = z := by
    let w : D.graph.comap (WithLp.linearEquiv 2 ℂ (Y × Z)).toLinearMap :=
      ⟨WithLp.toLp 2 (y, z), hz⟩
    let x := Ψ.symm w
    have hx : WithLp.toLp 2 (J x, T x) = WithLp.toLp 2 (y, z) :=
      (hΨ x).symm.trans (congrArg Subtype.val (Ψ.apply_symm_apply w))
    exact ⟨x, congrArg (fun t : WithLp 2 (Y × Z) ↦ t.ofLp.1) hx,
      congrArg (fun t : WithLp 2 (Y × Z) ↦ t.ofLp.2) hx⟩
  constructor
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact LinearPMap.mem_range_iff.mpr ⟨J x, hg x⟩
    · intro hz
      obtain ⟨y, hyz⟩ := LinearPMap.mem_range_iff.mp hz
      obtain ⟨x, _, hx⟩ := preimage hyz
      exact ⟨x, hx⟩
  · let f : T.ker →ₗ[ℂ] D.ker :=
      (J.toLinearMap.comp T.ker.subtype).codRestrict D.ker (fun x ↦ by
        obtain ⟨u, hu, hTu⟩ := D.mem_graph_iff.mp (hg x.val)
        exact D.mem_ker_iff.mpr ⟨u, hu.symm, hTu.trans x.property⟩)
    have hinj : Function.Injective f := fun x y hxy ↦ Subtype.ext (hJ (congrArg Subtype.val hxy))
    have hsurj : Function.Surjective f := by
      intro u
      have hzero : (u.val, (0 : Z)) ∈ D.graph := by
        obtain ⟨v, hv, hTv⟩ := D.mem_ker_iff.mp u.property
        rw [hv]
        exact D.mem_graph_iff'.mpr ⟨v, Prod.ext rfl hTv⟩
      obtain ⟨x, hxu, hxzero⟩ := preimage hzero
      exact ⟨⟨x, hxzero⟩, Subtype.ext hxu⟩
    exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, rfl⟩

private theorem gradedIndexComparison_of_graphEquivalences
    {XE XO Even Odd : Type*}
    [NormedAddCommGroup XE] [InnerProductSpace ℂ XE] [CompleteSpace XE]
    [NormedAddCommGroup XO] [InnerProductSpace ℂ XO] [CompleteSpace XO]
    [NormedAddCommGroup Even] [InnerProductSpace ℂ Even] [CompleteSpace Even]
    [NormedAddCommGroup Odd] [InnerProductSpace ℂ Odd] [CompleteSpace Odd]
    (D : Even →ₗ.[ℂ] Odd) (Da : Odd →ₗ.[ℂ] Even) (hformal : D.IsFormalAdjoint Da)
    (hDrange : IsClosed (D.toFun.range : Set Odd))
    (hDarange : IsClosed (Da.toFun.range : Set Even))
    (hDker : FiniteDimensional ℂ D.ker) (hDaker : FiniteDimensional ℂ Da.ker)
    (JE : XE →L[ℂ] Even) (JO : XO →L[ℂ] Odd)
    (TE : XE →L[ℂ] Odd) (TO : XO →L[ℂ] Even)
    (hJE : Function.Injective JE) (hJO : Function.Injective JO)
    (hEven : ∃ Ψ : XE ≃L[ℂ] (D.graph.comap (WithLp.linearEquiv 2 ℂ (Even × Odd)).toLinearMap),
      ∀ x, (Ψ x).val = WithLp.toLp 2 (JE x, TE x))
    (hOdd : ∃ Ψ : XO ≃L[ℂ] (Da.graph.comap (WithLp.linearEquiv 2 ℂ (Odd × Even)).toLinearMap),
      ∀ y, (Ψ y).val = WithLp.toLp 2 (JO y, TO y))
    (WE : XE →L[ℂ] Odd) (WO : XO →L[ℂ] Even)
    (hWE : IsCompactOperator WE) (hWO : IsCompactOperator WO)
    {ι : Type*} (l : Filter ι) [l.NeBot]
    (Ts : ι → XE →L[ℂ] Odd) (Ss : ι → XO →L[ℂ] Even)
    (hTs : tendsToWithResidual Ts WE l TE) (hSs : tendsToWithResidual Ss WO l TO)
    (hFredholm : ∀ᶠ a in l, (Ts a).IsFredholm ∧ (Ss a).IsFredholm)
    (hindex : ∀ᶠ a in l, (Ts a).index + (Ss a).index = 0) :
    IsGradedFredholmComparison JE JO D Da TE TO ∧ ∀ᶠ a in l,
      (Ts a).index = (Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker ∧
      (Ss a).index = -((Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker) := by
  let ΨE := hEven.choose
  let ΨO := hOdd.choose
  have hΨE := hEven.choose_spec
  have hΨO := hOdd.choose_spec
  unfold tendsToWithResidual at hTs hSs
  have hFredholmW : ∀ᶠ a in l, (Ts a + WE).IsFredholm ∧ (Ss a + WO).IsFredholm :=
    hFredholm.mono fun a ha ↦
      ⟨isFredholm_add_compact (Ts a) WE ha.1 hWE,
        isFredholm_add_compact (Ss a) WO ha.2 hWO⟩
  have hindexW : ∀ᶠ a in l, (Ts a + WE).index + (Ss a + WO).index = 0 := by
    filter_upwards [hFredholm, hindex] with a ha hi
    rw [index_add_compact (Ts a) WE ha.1 hWE, index_add_compact (Ss a) WO ha.2 hWO]
    exact hi
  -- Both bounded realizations retain points of the actual two original closed graphs.
  have hgE (x : XE) : (JE x, TE x) ∈ D.graph := by
    have hx := (ΨE x).property
    change WithLp.ofLp (ΨE x).val ∈ D.graph at hx
    rw [hΨE] at hx
    exact hx
  have hgO (y : XO) : (JO y, TO y) ∈ Da.graph := by
    have hy := (ΨO y).property
    change WithLp.ofLp (ΨO y).val ∈ Da.graph at hy
    rw [hΨO] at hy
    exact hy
  obtain ⟨hTErange, κE, hκE⟩ := graphEquiv_range_and_kernel D JE TE hJE ΨE hΨE
  obtain ⟨hTOrange, κO, hκO⟩ := graphEquiv_range_and_kernel Da JO TO hJO ΨO hΨO
  let := hDker
  let := hDaker
  have hTEker : FiniteDimensional ℂ TE.ker :=
    FiniteDimensional.of_injective κE.toLinearMap κE.injective
  have hTOker : FiniteDimensional ℂ TO.ker :=
    FiniteDimensional.of_injective κO.toLinearMap κO.injective
  have hpair (x : XE) (y : XO) : inner ℂ (TE x) (JO y) = inner ℂ (JE x) (TO y) := by
    obtain ⟨u, hu, hTu⟩ := D.mem_graph_iff.mp (hgE x)
    obtain ⟨v, hv, hTv⟩ := Da.mem_graph_iff.mp (hgO y)
    have h := hformal u v
    rw [hu, hv, hTu, hTv] at h
    exact h
  -- The same parameter filter compares the two original fixed H1 realizations.
  dsimp only [IsGradedFredholmComparison]
  obtain ⟨hTE, hTO, hsum, e, he, f, hf⟩ :=
    exists_ker_coker_equiv_of_formalAdjoint_of_tendsto
      TE TO JE.toLinearMap JO.toLinearMap hJE hJO hpair
      (by rwa [hTErange]) (by rwa [hTOrange]) hTEker hTOker
      l (fun a ↦ Ts a + WE) (fun a ↦ Ss a + WO) hTs hSs hFredholmW hindexW
  -- The actual quotient and graph-kernel maps compute the original limiting index.
  have hkernelIndex : TE.index =
      (Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ Da.ker := by
    rw [LinearMap.index_eq_finrank_sub, κE.finrank_eq, ← f.finrank_eq, κO.finrank_eq]
  have hTindex : ∀ᶠ a in l, (Ts a).index = TE.index := by
    filter_upwards [hTs.eventually hTE.eventually_nhds_index_eq, hFredholm] with a ha hF
    exact (index_add_compact (Ts a) WE hF.1 hWE).symm.trans ha
  have hSindex : ∀ᶠ a in l, (Ss a).index = TO.index := by
    filter_upwards [hSs.eventually hTO.eventually_nhds_index_eq, hFredholm] with a ha hF
    exact (index_add_compact (Ss a) WO hF.2 hWO).symm.trans ha
  refine ⟨?_, ?_⟩
  · refine ⟨hTE, hTO, hsum, e, ?_, f, ?_, κE, ?_, κO, ?_, hkernelIndex⟩
    · apply LinearMap.ext
      exact he
    · apply LinearMap.ext
      exact hf
    · exact hκE
    · exact hκO
  · -- Return to the actual cutoff family, whose index was never changed by the comparison.
    filter_upwards [hTindex, hSindex] with a ha hb
    constructor
    · exact ha.trans hkernelIndex
    · rw [hb]
      omega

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

omit [CompactSpace M] in
/-- The graded graph index comparison for the specified atlas presentations and blocks. -/
def AtlasGradedIndexLimit : Prop :=
  let J₀₀ := atlasFirstOrderInclusion L₀₀ Φ₀₀
  let J₁₀ := atlasFirstOrderInclusion L₁₀ Φ₁₀
  let J₀₁ := atlasFirstOrderInclusion L₀₁ Φ₀₁
  let J₁₁ := atlasFirstOrderInclusion L₁₁ Φ₁₁
  let BH₀ := AtlasFirstOrderBlock.toHilbert H₀s Φ₁₀
  let BV₀ := AtlasFirstOrderBlock.toHilbert V₀s Φ₀₁
  let BV₁a := AtlasFirstOrderBlock.toHilbert V₁as Φ₁₀
  let BH₁a := AtlasFirstOrderBlock.toHilbert H₁as Φ₀₁
  let BH₀a := AtlasFirstOrderBlock.toHilbert H₀as Φ₀₀
  let BV₁ := AtlasFirstOrderBlock.toHilbert V₁s Φ₁₁
  let BV₀a := AtlasFirstOrderBlock.toHilbert V₀as Φ₀₀
  let BH₁ := AtlasFirstOrderBlock.toHilbert H₁s Φ₁₁
  gradedIndexLimitOfBlocks.{approximationIndex}
    i₀₀ i₁₀ i₀₁ i₁₁
    (i₁₀.comp H₀) (-(i₁₀.comp V₁a)) (i₀₁.comp V₀) (i₀₁.comp H₁a)
    (i₀₀.comp H₀a) (i₀₀.comp V₀a) (-(i₁₁.comp V₁)) (i₁₁.comp H₁)
    J₀₀ J₁₀ J₀₁ J₁₁ BH₀ BV₀ BV₁a BH₁a BH₀a BV₁ BV₀a BH₁

include hΦ₀₀ hΦ₁₁ hΦ₁₀ hΦ₀₁ hH₀s hV₁as hV₀s hH₁as
  hC₀₀ hC₁₁ hbound₀₀ hbound₁₁ hcross in
omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] in
private theorem atlasEvenGraphEquiv
    (D : WithLp 2 (X₀₀ × X₁₁) →ₗ.[ℂ] WithLp 2 (X₁₀ × X₀₁)) (hD : D.IsClosed)
    (hgraph : D.graph = ((atlasGradedSmoothInclusion i₀₀ i₁₁).prod
      (atlasGradedSmoothOperator (i₁₀.comp H₀) (-(i₁₀.comp V₁a))
        (i₀₁.comp V₀) (i₀₁.comp H₁a))).range.topologicalClosure) :
    HasGradedGraphEquiv (atlasFirstOrderInclusion L₀₀ Φ₀₀)
      (atlasFirstOrderInclusion L₁₁ Φ₁₁)
      (AtlasFirstOrderBlock.toHilbert H₀s Φ₁₀) (-(AtlasFirstOrderBlock.toHilbert V₁as Φ₁₀))
      (AtlasFirstOrderBlock.toHilbert V₀s Φ₀₁) (AtlasFirstOrderBlock.toHilbert H₁as Φ₀₁) D := by
  unfold HasAtlasSobolevBound at hbound₀₀ hbound₁₁
  let u := L₀₀.smoothToSobolev 1
  let v := L₁₁.smoothToSobolev 1
  let J₁ := atlasFirstOrderInclusion L₀₀ Φ₀₀
  let J₂ := atlasFirstOrderInclusion L₁₁ Φ₁₁
  let forward := AtlasFirstOrderBlock.toHilbert H₀s Φ₁₀
  let forward₀ := i₁₀.comp H₀
  let offDiagonal := AtlasFirstOrderBlock.toHilbert V₁as Φ₁₀
  let offDiagonal₀ := i₁₀.comp V₁a
  let lower := AtlasFirstOrderBlock.toHilbert V₀s Φ₀₁
  let lower₀ := i₀₁.comp V₀
  let second := AtlasFirstOrderBlock.toHilbert H₁as Φ₀₁
  let second₀ := i₀₁.comp H₁a
  have hi₁ (w : A₀₀.smoothSections) : J₁ (u w) = i₀₀ w :=
    atlasFirstOrderInclusion_smooth L₀₀ Φ₀₀ i₀₀ hΦ₀₀ w
  have hi₂ (w : A₁₁.smoothSections) : J₂ (v w) = i₁₁ w :=
    atlasFirstOrderInclusion_smooth L₁₁ Φ₁₁ i₁₁ hΦ₁₁ w
  have h1 (w : A₀₀.smoothSections) : forward (u w) = forward₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth H₀s Φ₁₀ H₀ i₁₀ hH₀s hΦ₁₀ w
  have h2 (w : A₁₁.smoothSections) : offDiagonal (v w) = offDiagonal₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth V₁as Φ₁₀ V₁a i₁₀ hV₁as hΦ₁₀ w
  have h3 (w : A₀₀.smoothSections) : lower (u w) = lower₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth V₀s Φ₀₁ V₀ i₀₁ hV₀s hΦ₀₁ w
  have h4 (w : A₁₁.smoothSections) : second (v w) = second₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth H₁as Φ₀₁ H₁a i₀₁ hH₁as hΦ₀₁ w
  have hJ₁ : Function.Injective J₁ := atlasFirstOrderInclusion_injective L₀₀ Φ₀₀
  have hJ₂ : Function.Injective J₂ := atlasFirstOrderInclusion_injective L₁₁ Φ₁₁
  have hu : DenseRange u := L₀₀.denseRange_smoothToSobolev 1
  have hv : DenseRange v := L₁₁.denseRange_smoothToSobolev 1
  have result := @gradedGraph_equiv_of_smooth_bounds A₀₀.smoothSections A₁₁.smoothSections
    (L₀₀.SobolevSpace 1) (L₁₁.SobolevSpace 1) X₀₀ X₁₁ X₁₀ X₀₁
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    u v hu hv J₁ J₂ hJ₁ hJ₂ i₀₀ i₁₁ forward offDiagonal lower second
    forward₀ offDiagonal₀ lower₀ second₀ hi₁ hi₂ h1 h2 h3 h4
    C₀₀ C₁₁ hC₀₀ hC₁₁ hbound₀₀ hbound₁₁ hcross D hD hgraph
  exact result

include hΦ₁₀ hΦ₀₁ hΦ₀₀ hΦ₁₁ hH₀as hV₀as hV₁s hH₁s
  hC₁₀ hC₀₁ hbound₁₀ hbound₀₁ hcrossa in
omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] in
private theorem atlasOddGraphEquiv
    (D : WithLp 2 (X₁₀ × X₀₁) →ₗ.[ℂ] WithLp 2 (X₀₀ × X₁₁)) (hD : D.IsClosed)
    (hgraph : D.graph = ((atlasGradedSmoothInclusion i₁₀ i₀₁).prod
      (atlasGradedSmoothOperator (i₀₀.comp H₀a) (i₀₀.comp V₀a)
        (-(i₁₁.comp V₁)) (i₁₁.comp H₁))).range.topologicalClosure) :
    HasGradedGraphEquiv (atlasFirstOrderInclusion L₁₀ Φ₁₀)
      (atlasFirstOrderInclusion L₀₁ Φ₀₁)
      (AtlasFirstOrderBlock.toHilbert H₀as Φ₀₀) (AtlasFirstOrderBlock.toHilbert V₀as Φ₀₀)
      (-(AtlasFirstOrderBlock.toHilbert V₁s Φ₁₁)) (AtlasFirstOrderBlock.toHilbert H₁s Φ₁₁) D := by
  unfold HasAtlasSobolevBound at hbound₁₀ hbound₀₁
  let u := L₁₀.smoothToSobolev 1
  let v := L₀₁.smoothToSobolev 1
  let J₁ := atlasFirstOrderInclusion L₁₀ Φ₁₀
  let J₂ := atlasFirstOrderInclusion L₀₁ Φ₀₁
  let forward := AtlasFirstOrderBlock.toHilbert H₀as Φ₀₀
  let forward₀ := i₀₀.comp H₀a
  let offDiagonal := AtlasFirstOrderBlock.toHilbert V₀as Φ₀₀
  let offDiagonal₀ := i₀₀.comp V₀a
  let lower := AtlasFirstOrderBlock.toHilbert V₁s Φ₁₁
  let lower₀ := i₁₁.comp V₁
  let second := AtlasFirstOrderBlock.toHilbert H₁s Φ₁₁
  let second₀ := i₁₁.comp H₁
  have hi₁ (w : A₁₀.smoothSections) : J₁ (u w) = i₁₀ w :=
    atlasFirstOrderInclusion_smooth L₁₀ Φ₁₀ i₁₀ hΦ₁₀ w
  have hi₂ (w : A₀₁.smoothSections) : J₂ (v w) = i₀₁ w :=
    atlasFirstOrderInclusion_smooth L₀₁ Φ₀₁ i₀₁ hΦ₀₁ w
  have h1 (w : A₁₀.smoothSections) : forward (u w) = forward₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth H₀as Φ₀₀ H₀a i₀₀ hH₀as hΦ₀₀ w
  have h2 (w : A₀₁.smoothSections) : offDiagonal (v w) = offDiagonal₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth V₀as Φ₀₀ V₀a i₀₀ hV₀as hΦ₀₀ w
  have h3 (w : A₁₀.smoothSections) : lower (u w) = lower₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth V₁s Φ₁₁ V₁ i₁₁ hV₁s hΦ₁₁ w
  have h4 (w : A₀₁.smoothSections) : second (v w) = second₀ w :=
    AtlasFirstOrderBlock.toHilbert_smooth H₁s Φ₁₁ H₁ i₁₁ hH₁s hΦ₁₁ w
  have hJ₁ : Function.Injective J₁ := atlasFirstOrderInclusion_injective L₁₀ Φ₁₀
  have hJ₂ : Function.Injective J₂ := atlasFirstOrderInclusion_injective L₀₁ Φ₀₁
  have hu : DenseRange u := L₁₀.denseRange_smoothToSobolev 1
  have hv : DenseRange v := L₀₁.denseRange_smoothToSobolev 1
  have result := @gradedGraph_equiv_of_adjoint_smooth_bounds A₁₀.smoothSections A₀₁.smoothSections
    (L₁₀.SobolevSpace 1) (L₀₁.SobolevSpace 1) X₁₀ X₀₁ X₀₀ X₁₁
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    u v hu hv J₁ J₂ hJ₁ hJ₂ i₁₀ i₀₁ forward offDiagonal lower second
    forward₀ offDiagonal₀ lower₀ second₀ hi₁ hi₂ h1 h2 h3 h4
    C₁₀ C₀₁ hC₁₀ hC₀₁ hbound₁₀ hbound₀₁ hcrossa D hD hgraph
  exact result

include hΦ₀₀ hΦ₁₀ hΦ₀₁ hΦ₁₁ hH₀s hV₀s hV₁as hH₁as hH₀as hV₁s hV₀as hH₁s
  hC₀₀ hbound₀₀ hC₁₁ hbound₁₁ hC₁₀ hbound₁₀ hC₀₁ hbound₀₁ hcross hcrossa

omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] in
-- The extended limit accommodates the paired compact approximations and original cutoff indices.
/-- Joint core bounds and paired compact approximation determine the original cutoff indices. -/
theorem exists_graded_index_eq_of_compact_approximation :
    AtlasGradedIndexLimit A₀₀ L₀₀ i₀₀ Φ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀
      A₀₁ L₀₁ i₀₁ Φ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁
      H₀ H₀s V₀ V₀s V₁a V₁as H₁a H₁as H₀a H₀as V₁ V₁s V₀a V₀as H₁ H₁s := by
  delta AtlasGradedIndexLimit
  intro J₀₀ J₁₀ J₀₁ J₁₁ BH₀ BV₀ BV₁a BH₁a BH₀a BV₁ BV₀a BH₁
  delta gradedIndexLimitOfBlocks
  intro _ _ _ _ _ _ _ _ _ _ _ JE JO TE TO
  let Even := WithLp 2 (X₀₀ × X₁₁)
  let Odd := WithLp 2 (X₁₀ × X₀₁)
  let XE := WithLp 2 (L₀₀.SobolevSpace 1 × L₁₁.SobolevSpace 1)
  let XO := WithLp 2 (L₁₀.SobolevSpace 1 × L₀₁.SobolevSpace 1)
  unfold GradedIndexLimitOfGraphs
  intro D Da hD hDa hgraph hgrapha hformal hDrange hDarange hDker hDaker W₀ W₁ WE WO
    ι l hl Ts Ss hTs hSs hFredholm hindex
  -- The same H1-to-L2 inclusions make the actual bounded residual blocks compact.
  have hcompact₀₀ := atlasFirstOrderInclusion_compact L₀₀ Φ₀₀
  have hcompact₁₀ := atlasFirstOrderInclusion_compact L₁₀ Φ₁₀
  have hcompact₀₁ := atlasFirstOrderInclusion_compact L₀₁ Φ₀₁
  have hcompact₁₁ := atlasFirstOrderInclusion_compact L₁₁ Φ₁₁
  have hresidual := gradedResidualPair_isCompact J₀₀ J₁₁ J₁₀ J₀₁ W₀ W₁
    hcompact₀₀ hcompact₁₁ hcompact₁₀ hcompact₀₁
  have hWE : IsCompactOperator WE := hresidual.1
  have hWO : IsCompactOperator WO := hresidual.2
  let ΓE := D.graph.comap (WithLp.linearEquiv 2 ℂ (Even × Odd)).toLinearMap
  let ΓO := Da.graph.comap (WithLp.linearEquiv 2 ℂ (Odd × Even)).toLinearMap
  have hdomainsEven : ∃ Ψ : XE ≃L[ℂ] ΓE, ∀ x, (Ψ x).val = WithLp.toLp 2 (JE x, TE x) :=
    atlasEvenGraphEquiv A₀₀ L₀₀ i₀₀ Φ₀₀ hΦ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ hΦ₁₀
      A₀₁ L₀₁ i₀₁ Φ₀₁ hΦ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ hΦ₁₁
      H₀ H₀s hH₀s V₀ V₀s hV₀s V₁a V₁as hV₁as H₁a H₁as hH₁as
      C₀₀ hC₀₀ hbound₀₀ C₁₁ hC₁₁ hbound₁₁ hcross D hD hgraph
  have hdomainsOdd : ∃ Ψ : XO ≃L[ℂ] ΓO, ∀ y, (Ψ y).val = WithLp.toLp 2 (JO y, TO y) :=
    atlasOddGraphEquiv A₀₀ L₀₀ i₀₀ Φ₀₀ hΦ₀₀ A₁₀ L₁₀ i₁₀ Φ₁₀ hΦ₁₀
      A₀₁ L₀₁ i₀₁ Φ₀₁ hΦ₀₁ A₁₁ L₁₁ i₁₁ Φ₁₁ hΦ₁₁
      H₀a H₀as hH₀as V₁ V₁s hV₁s V₀a V₀as hV₀as H₁ H₁s hH₁s
      C₁₀ hC₁₀ hbound₁₀ C₀₁ hC₀₁ hbound₀₁ hcrossa Da hDa hgrapha
  have hJ₀₀inj := atlasFirstOrderInclusion_injective L₀₀ Φ₀₀
  have hJ₁₀inj := atlasFirstOrderInclusion_injective L₁₀ Φ₁₀
  have hJ₀₁inj := atlasFirstOrderInclusion_injective L₀₁ Φ₀₁
  have hJ₁₁inj := atlasFirstOrderInclusion_injective L₁₁ Φ₁₁
  have hJE : Function.Injective JE :=
    withLpGradedInclusion_injective J₀₀ J₁₁ hJ₀₀inj hJ₁₁inj
  have hJO : Function.Injective JO :=
    withLpGradedInclusion_injective J₁₀ J₀₁ hJ₁₀inj hJ₀₁inj
  exact @gradedIndexComparison_of_graphEquivalences XE XO Even Odd
    _ _ _ _ _ _ _ _ _ _ _ _ D Da hformal hDrange hDarange hDker hDaker
    JE JO TE TO hJE hJO hdomainsEven hdomainsOdd WE WO hWE hWO ι l hl Ts Ss hTs hSs hFredholm hindex

end AtiyahSinger
